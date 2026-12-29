#!/usr/bin/env python3
"""Check attribute-free ALTER ROLE using the immediate session identity."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_create_schema_cli import STATE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import check_initial, paired, reviewed, status
from check_session_guc_cli import value


def observe(conn):
    return {n: v for n, v in conn.execute("""
        SELECT n,current_setting(n)
        FROM unnest('{role,session_authorization,is_superuser,transaction_read_only}'::text[]) AS x(n)""")}


def settings(conn, login):
    """The outer transaction has only local role changes and catalog DDL."""
    entries = []
    for n, display in observe(conn).items():
        flag = n == "is_superuser"
        entries.append(dict(name=n, context="internal" if flag else "user",
                            vartype="bool" if flag or n == "transaction_read_only" else "string", min=0, max=0, unit="", enums=[],
                            listInput=False, listQuote=False, showAll=False, resetAll=False,
                            readRestricted=False, description=None, current=value(display),
                            onCommit=value(login[n]), onRollback=value(login[n]), reset=value(login[n])))
    roles = conn.execute("""
        SELECT json_agg(json_build_object(
            'name',r.rolname,'superuser',r.rolsuper,
            'readAllSettings',pg_has_role(r.oid,'pg_read_all_settings','USAGE'),
            'parameterGrants','[]'::json,'catalogTextSearch','[]'::json,
            'settable',(SELECT json_agg(q.rolname ORDER BY q.rolname) FROM pg_roles q
                        WHERE pg_has_role(r.oid,q.oid,'SET'))) ORDER BY r.rolname)
        FROM pg_roles r""").fetchone()[0]
    return dict(phase="active", snapshotTaken=True, recovery=False,
                authenticated=login["session_authorization"], roles=roles, entries=entries,
                allSettings=False, closedNames=[], reservedPrefixes=[], quoteKeywords=[], timeZones=[])


def native(conn, query):
    import psycopg
    with conn.transaction(force_rollback=True):
        try:
            conn.execute(query, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate
        return "00000"


def compare(args, conn, path, env, sources, expected, canonical=None):
    forms, answers = paired(args.binary, path, env, sources)
    if canonical is not None:
        require(forms == canonical, "role canonical spelling drift")
    for q, form, code, answer in zip(sources, forms, expected, answers, strict=True):
        if args.baseline:
            require(answer["status"] == "unsupported" and answer["diagnostic"]["code"] == "role.catalog",
                    ("baseline role lookup", q))
        else:
            require(status(answer) == code, ("role resolution", q, code, answer.get("diagnostic")))
            if code == "00000":
                require(answer["catalogUnchanged"] and answer["outputCatalog"] == env, ("role image", q))
        for text in (q, form):
            checked_report(args.binary, path, text, answer)
            require(native(conn, text) == code, ("native role result", text, code))


def generated(args, conn, path, login):
    from psycopg import sql
    pairs, reports = reviewed(args.binary, path)
    rows = []
    for (i, q, form), report in zip(pairs, reports, strict=True):
        if i < 16913:
            continue
        match = re.fullmatch(r'ALTER ROLE "([a-z0-9_]+)";', form)
        require(match and status(report) == "pending", ("unexpected generated role", i))
        rows.append((q, form, match[1]))
    require(len(rows) == len({r[2] for r in rows}) == 389, "generated role inventory")
    counts = Counter()
    for start in range(0, len(rows), 20):
        with conn.transaction(force_rollback=True):
            group = rows[start:start+20]
            expected = []
            for index, (_, _, name) in enumerate(group, start):
                privileged = index % 3 == 0
                ddl = "CREATE ROLE {} SUPERUSER" if privileged else "CREATE ROLE {} NOSUPERUSER"
                conn.execute(sql.SQL(ddl).format(sql.Identifier(name)))
                expected.append("42501" if privileged else "00000")
            conn.execute("SET LOCAL ROLE pg_monitor")
            env = dict(tables=[], sessionSettings=settings(conn, login))
            compare(args, conn, path, env, [r[0] for r in group], expected, [r[1] for r in group])
            counts.update(expected)
    require(counts == {"42501": 130, "00000": 259}, counts)


def controls(args, conn, path, login):
    with conn.transaction(force_rollback=True):
        conn.execute("CREATE ROLE observed_peer")
        conn.execute("CREATE ROLE observed_admin SUPERUSER")
        for stmt, ordinary in [(None, False), ("SET LOCAL ROLE observed_peer", True),
                               ("SET LOCAL SESSION AUTHORIZATION observed_peer", True)]:
            with conn.transaction(force_rollback=True):
                if stmt:
                    conn.execute(stmt)
                env = dict(tables=[], sessionSettings=settings(conn, login), schemaState=conn.execute(STATE).fetchone()[0])
                protected = "42501" if ordinary else "00000"
                compare(args, conn, path, env, [
                    "ALTER ROLE SESSION_USER", "ALTER USER CURRENT_USER", "ALTER ROLE CURRENT_ROLE",
                    "ALTER USER observed_peer", "ALTER ROLE observed_admin", "ALTER ROLE missing",
                    "ALTER ROLE pg_monitor"],
                    [protected if stmt == "SET LOCAL ROLE observed_peer" else "00000",
                     "00000", "00000", "00000", protected, "42704", "42939"])
        guards(args, conn, path, login)
    with conn.transaction(force_rollback=True):
        conn.execute("SET TRANSACTION READ ONLY")
        env = dict(tables=[], sessionSettings=settings(conn, login), schemaState=conn.execute(STATE).fetchone()[0])
        compare(args, conn, path, env, ["ALTER ROLE CURRENT_USER", "ALTER USER SESSION_USER",
                                        "ALTER ROLE pg_monitor", "ALTER ROLE missing"], ["25006"] * 4)


def guards(args, conn, path, login):
    env = dict(tables=[], sessionSettings=settings(conn, login), schemaState=conn.execute(STATE).fetchone()[0])
    cases = []
    aborted = {**env, "sessionSettings": {**env["sessionSettings"], "phase": "failed"}}
    for field, bad in [("recovery", True), ("authenticated", "absent")]:
        cases.append({**env, "sessionSettings": {**env["sessionSettings"], field: bad}})
    for field in ("currentUser", "sessionUser"):
        cases.append({**env, "schemaState": {**env["schemaState"], field: "observed_peer"}})
    for image in ("current", "onCommit", "onRollback"):
        bad = deepcopy(env)
        flag = next(e for e in bad["sessionSettings"]["entries"] if e["name"] == "is_superuser")
        flag[image]["display"] = "off"
        cases.append(bad)
    invalid = deepcopy(env)
    next(e for e in invalid["sessionSettings"]["entries"]
         if e["name"] == "transaction_read_only")["current"]["display"] = "unknown"
    cases.append(invalid)
    missing = deepcopy(env)
    missing["schemaState"]["roles"].remove("observed_admin")
    missing["schemaState"]["settableRoles"].remove("observed_admin")
    cases.append(missing)
    cases.extend([{**env, "extra": True}, {**env, "rawModeVariables": ["x"]}])
    partial = deepcopy(env["sessionSettings"])
    partial["roles"] = [r for r in partial["roles"] if r["name"] != "observed_admin"]
    for r in partial["roles"]:
        r["settable"] = [name for name in r["settable"] if name != "observed_admin"]
    cases.append(dict(tables=[], sessionSettings=partial))
    closed = {**env, "sessionSettings": partial}
    if args.baseline:
        cases.extend([aborted, closed])
    else:
        commands = ["ALTER ROLE observed_admin", "ALTER USER observed_admin NOLOGIN"]
        forms, answers = paired(args.binary, path, aborted, commands)
        for q, c, result in zip(commands, forms, answers, strict=True):
            require(status(result) == "25P02" and result["refutation"] == "transaction-aborted", q)
            for text in (q, c):
                checked_report(args.binary, path, text, result)
        forms, answers = paired(args.binary, path, closed, commands)
        require(answers[0]["catalogUnchanged"] and answers[0]["outputCatalog"] == closed and
                answers[1]["roleAction"] == dict(kind="flags", role="observed_admin", flags=[["LOGIN", False]]),
                "target flags unnecessary for superuser")
        for q, c, result in zip(commands, forms, answers, strict=True):
            require(status(result) == "00000", q)
            for text in (q, c):
                checked_report(args.binary, path, text, result)
                require(native(conn, text) == "00000", text)
    for i, case in enumerate(cases):
        _, results = paired(args.binary, path, case, ["ALTER ROLE observed_admin", "ALTER USER observed_admin NOLOGIN"])
        require(all(a["status"] == "unsupported" and "outputCatalog" not in a for a in results),
                ("incomplete role facts", i))
    require(len(cases) == (14 if args.baseline else 12), "guard inventory")


def main():
    import psycopg
    p = argparse.ArgumentParser()
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-session-role-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            check_initial(conn)
            login = observe(conn)
            path = Path(tmp) / "session.json"
            generated(args, conn, path, login)
            controls(args, conn, path, login)
            check_initial(conn)
    print("PASS", "baseline" if args.baseline else "session resolution",
          "389 registered keyword role pairs (259 successes, 130 protected superusers),"
          " 21 identity and 4 read-only controls, 14 scope guards, PostgreSQL 16.15.")


if __name__ == "__main__":
    main()
