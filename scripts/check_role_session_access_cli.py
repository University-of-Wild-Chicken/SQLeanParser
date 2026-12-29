#!/usr/bin/env python3
"""Check partial role flags and an aborted backend on a private PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_create_schema_cli import STATE
from check_initial_database_transitions_cli import local_cluster
from check_owner_actions_cli import apply, observe as native, snapshot
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import PARSE_ONLY, paired, reviewed
from check_session_role_resolution_cli import observe, settings

PIN = "7ba4128efeb79e3a4df1e2450227271bb73d0077b36fcfb7e88c74a6186047cd"
COUNTS = {"00000": 435, "0LP01": 2, "25P02": 444, "42710": 6}
EDITS = [
    "ALTER USER peer NOLOGIN", "ALTER ROLE peer LOGIN", "ALTER ROLE peer INHERIT",
    "ALTER ROLE peer NOINHERIT", "ALTER ROLE peer CREATEDB CREATEROLE",
    "ALTER USER peer REPLICATION BYPASSRLS", "ALTER USER peer NOCREATEDB NOREPLICATION",
    "ALTER ROLE peer CONNECTION LIMIT -1", "ALTER USER peer CONNECTION LIMIT 0",
    "ALTER ROLE peer CONNECTION LIMIT 2147483647", "ALTER ROLE peer PASSWORD NULL",
    "ALTER ROLE peer RESET ALL", "ALTER ROLE peer SET NAMES", "ALTER USER peer SET NAMES",
    "ALTER ROLE peer SET enable_seqscan TO off", "ALTER ROLE peer RESET enable_seqscan",
    "ALTER ROLE peer SET application_name TO 'access probe'", "ALTER ROLE peer RESET application_name",
    "ALTER ROLE peer IN DATABASE postgres SET NAMES", "ALTER ROLE peer IN DATABASE postgres RESET ALL",
    "ALTER USER peer IN DATABASE postgres SET enable_indexscan TO off",
    "ALTER USER peer IN DATABASE postgres RESET enable_indexscan",
    "CREATE GROUP peer", "CREATE ROLE peer", "CREATE USER peer",
    "ALTER GROUP peer ADD USER peer", "ALTER GROUP peer DROP USER peer",
]
SEED = """
ALTER ROLE peer SET client_encoding TO 'UTF8';
ALTER ROLE peer SET application_name TO 'before';
ALTER ROLE peer SET enable_seqscan TO on;
ALTER ROLE peer IN DATABASE postgres SET client_encoding TO 'UTF8';
ALTER ROLE peer IN DATABASE postgres SET enable_indexscan TO on;
"""


def view(db, login):
    state = settings(db, login)
    names = db.execute(STATE).fetchone()[0]
    keep = {state["authenticated"], names["currentUser"], names["sessionUser"]}
    state["roles"] = [r for r in state["roles"] if r["name"] in keep]
    for r in state["roles"]:
        r["settable"] = [n for n in r["settable"] if n in keep]
    return dict(tables=[], schemaState=names, sessionSettings=state)


def replay(args, path, env, queries):
    forms, docs = paired(args.binary, path, env, queries)
    for q, c, doc in zip(queries, forms, docs, strict=True):
        if args.baseline:
            require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "role.catalog",
                    ("baseline already settled", q, doc.get("diagnostic")))
        for spelling in [q, c]:
            checked_report(args.binary, path, spelling, doc)
    return zip(queries, forms, docs, strict=True)


def aborted(args, db, path, login, cases, rows):
    # Continue on the original failed transaction, without a fresh savepoint.
    db.execute("BEGIN")
    try:
        state = view(db, login)["sessionSettings"]
        try:
            db.execute("SELECT 1 / 0")
        except psycopg.errors.DivisionByZero:
            pass
        require(db.info.transaction_status == psycopg.pq.TransactionStatus.INERROR, "expected abort")
        env = dict(tables=[], sessionSettings=dict(state, phase="failed"))
        for q, c, doc in replay(args, path, env, [q for _, q, _ in cases]):
            for text in (q, c):
                try:
                    db.execute(text)
                except psycopg.Error as exc:
                    require(exc.sqlstate == "25P02", (q, text, exc.sqlstate))
                else:
                    raise AssertionError(("aborted statement accepted", q))
            if not args.baseline:
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.25P02"
                        and doc["refutation"] == "transaction-aborted" and "roleAction" not in doc
                        and "outputCatalog" not in doc, (q, doc))
            rows.append(("failed", q, c, "25P02", False))
    finally:
        db.execute("ROLLBACK")


def writable(args, db, path, env, label, queries, rows):
    before = snapshot(db)
    observed = []
    for q, c, doc in replay(args, path, env, queries):
        code, after = native(db, q)
        require((code, after) == native(db, c), ("canonical role action", q))
        changed = after is not None and after != before
        rows.append((label, q, c, code, changed))
        if label == "lookup":
            require(code == "00000" and not changed, ("empty ALTER", q))
        if args.baseline:
            continue
        observed.append((doc["status"], doc.get("roleAction"), doc.get("diagnostic")))
        if code != "00000":
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code
                    and "roleAction" not in doc and "outputCatalog" not in doc, (q, code, doc))
            continue
        require(doc["status"] == "valid" and "roleAction" in doc and doc["externalConditions"],
                (q, code, doc))
        action = doc["roleAction"]
        require(apply(before, action) == after, ("projected role action", q, action))
        if label == "lookup" or action["kind"] == "unchanged":
            require(doc["catalogUnchanged"] and doc["outputCatalog"] == env and
                    action == dict(kind="unchanged"), ("unchanged", q))
        else:
            require("catalogUnchanged" not in doc and "outputCatalog" not in doc, q)
    require(snapshot(db) == before, "role edit escaped rollback")
    return observed


def registered(args, db, path, login, cases, rows):
    targets = []
    for i, q, form in cases:
        if i < 16913:
            continue
        m = re.fullmatch(r'ALTER ROLE "([a-z0-9_]+)";', form)
        require(m, ("keyword target", i, form))
        targets.append((q, m[1]))
    require(len(targets) == len({n for _, n in targets}) == 389, "generated role names")
    for start in range(0, len(targets), 20):
        with db.transaction(force_rollback=True):
            group = targets[start:start+20]
            for i, (_, n) in enumerate(group, start):
                ddl = "CREATE ROLE {} SUPERUSER" if i % 3 == 0 else "CREATE ROLE {} NOSUPERUSER"
                db.execute(sql.SQL(ddl).format(sql.Identifier(n)))
            env = view(db, login)
            flags = {r["name"] for r in env["sessionSettings"]["roles"]}
            require(all(n in env["schemaState"]["roles"] and n not in flags for _, n in group),
                    "role attribute disclosure")
            writable(args, db, path, env, "lookup", [q for q, _ in group], rows)


def edits(args, db, path, login, rows):
    previous = None
    for category in ["NOSUPERUSER", "SUPERUSER"]:
        with db.transaction(force_rollback=True):
            db.execute("CREATE ROLE peer NOLOGIN NOINHERIT CONNECTION LIMIT 4 " + category)
            db.execute(SEED)
            env = dict(view(db, login), currentDatabase="postgres")
            require("peer" not in {r["name"] for r in env["sessionSettings"]["roles"]},
                    "peer flag was observed")
            observed = writable(args, db, path, env, category, EDITS, rows)
            if previous is not None:
                require(previous == (env, observed), "decision depends on the hidden superuser flag")
            previous = env, observed


def controls(args, db, path, login):
    total = 0
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE peer")
        env = view(db, login)
        malformed = deepcopy(env)
        malformed["schemaState"]["currentUser"] = "peer"
        for data, qs in [
            (malformed, ["ALTER ROLE peer"]),
            (dict(tables=[], sessionSettings=env["sessionSettings"]), ["ALTER ROLE peer", "ALTER USER peer LOGIN"]),
            (dict(tables=[], schemaState=env["schemaState"]), ["ALTER ROLE peer", "ALTER USER peer LOGIN"]),
            (env, ["ALTER ROLE peer SUPERUSER", "ALTER ROLE peer NOSUPERUSER", "DROP ROLE peer",
                   "ALTER ROLE peer IN DATABASE postgres SET NAMES"]),
            (dict(env, currentDatabase="postgres"), ["ALTER ROLE peer IN DATABASE elsewhere SET NAMES"]),
        ]:
            for q, _, doc in replay(args, path, data, qs):
                require(doc["status"] == "unsupported" and "roleAction" not in doc, ("missing fact", q, doc))
                total += 1
        db.execute("SET LOCAL ROLE pg_monitor")
        env = view(db, login)
        for q, _, doc in replay(args, path, env, ["ALTER ROLE peer", "ALTER ROLE peer NOLOGIN"]):
            require(doc["status"] == "unsupported" and "roleAction" not in doc,
                    ("hidden target protection", q, doc))
            total += 1
    return total


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "role.json"
        pairs, reports = reviewed(args.binary, path)
        # Preserve the historical session cohort, including conditional CREATE and DROP.
        cases = [row for row, doc in zip(pairs, reports, strict=True)
                 if doc["status"] == "unsupported" or (row[0] in (16191, 16197) and "roleEffect" in doc)]
        require(len(cases) == 444 and not PARSE_ONLY.intersection(i for i, _, _ in cases), "role cohort")
        login = observe(db)
        rows = []
        edits(args, db, path, login, rows)
        guards = controls(args, db, path, login)
        aborted(args, db, path, login, cases, rows)
        registered(args, db, path, login, cases, rows)
    totals = dict(sorted(Counter(r[3] for r in rows).items()))
    changes = sum(r[4] for r in rows)
    print("Role session access", len(rows), totals, "changes", changes, "guards", guards, digest(rows))
    require(digest(rows) == PIN and totals == COUNTS and guards == 12, ("role access drift", totals))


if __name__ == "__main__":
    main()
