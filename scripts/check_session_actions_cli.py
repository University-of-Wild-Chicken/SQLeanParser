#!/usr/bin/env python3
"""Compare PostgreSQL 16.15 role changes without a role catalog."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_create_schema_cli import STATE
from check_initial_database_transitions_cli import local_cluster
from check_initial_roles_cli import check_initial, inventory
from check_owner_actions_cli import apply, snapshot, SEED
from check_owner_roles_cli import projected
from check_partial_privileges_cli import images, issue
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import ownership_pairs, paired, SELF_EDITS, status
from check_session_role_resolution_cli import settings, observe

# The direct owner and session comparisons both reuse the pinned role
# inventory. Never execute the two parse-only literal password cases.
NO_ATTRIBUTES = {517, 519, 521, 523, 16194, 16195, 16196}
NEED_DATABASE = {526, 531, 536, 538}
EXPECTED = {"00000": 347, "0LP01": 2, "22023": 1, "42501": 486, "42704": 28, "42710": 1}


def catalog(db):
    # RESET ROLE only for observation. This allows checking password
    # absence in pg_authid even for commands issued as an ordinary role.
    with db.transaction(force_rollback=True):
        db.execute("RESET ROLE")
        return snapshot(db)


def native(db, query):
    with db.transaction(force_rollback=True):
        try:
            db.execute(query, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        return "00000", catalog(db)


def effect(action, actor):
    if action["kind"] == "ownSettings":
        return dict(kind="settings", role=actor, database=None, change=action["change"])
    if action["kind"] == "clearOwnPassword":
        return dict(kind="clearPassword", role=actor)
    return action


def check(args, db, path, image, queries, counts, writes):
    actor, = db.execute("SELECT current_user").fetchone()
    before = catalog(db)
    forms, reports = paired(args.binary, path, image, queries)
    seen = set()
    for q, form, doc in zip(queries, forms, reports, strict=True):
        left = native(db, q)
        require(left == native(db, form), ("role action canonical result", q))
        state, after = left
        counts[state] += 1
        writes["changed"] += int(after is not None and before != after)
        if args.baseline:
            require(issue(doc) == "deferred" and doc["diagnostic"]["code"] == "role.catalog",
                    ("prior result", q, actor, doc.get("diagnostic")))
            continue
        require(issue(doc) == state, ("native role action", q, actor, state, doc.get("diagnostic")))
        if after is not None:
            action = doc["roleAction"]
            require(apply(before, effect(action, actor)) == after, (actor, q, action))
            if action["kind"] == "unchanged":
                require(doc["catalogUnchanged"] and doc["outputCatalog"] == image, q)
            else:
                require("outputCatalog" not in doc and "catalogUnchanged" not in doc, q)
        else:
            require("roleAction" not in doc and "outputCatalog" not in doc, q)
        key = (state, doc.get("roleAction", {}).get("kind"))
        if key not in seen:
            for text in (q, form):
                checked_report(args.binary, path, text, doc)
            seen.add(key)
    require(catalog(db) == before, "role action escaped rollback")


def contexts(args, db, path, login, counts, writes):
    reviewed = {i: q for i, q, _, _ in ownership_pairs(args.binary, path) if i < 16913}
    bare = [reviewed[i] for i in SELF_EDITS]
    selected = [q for i, q in reviewed.items() if i not in NO_ATTRIBUTES | NEED_DATABASE]
    require(len(bare) == 5 and len(selected) == 49, "generated role coverage")
    with db.transaction(force_rollback=True):
        check(args, db, path, dict(tables=[]), bare, counts, writes)
        ctx = dict(tables=[], sessionSettings=settings(db, login), schemaState=db.execute(STATE).fetchone()[0])
        check(args, db, path, ctx, selected, counts, writes)
        _, open_db = paired(args.binary, path, ctx, [reviewed[i] for i in sorted(NEED_DATABASE)])
        require(all(issue(d) == "deferred" for d in open_db), "database names not observed")

    edits = ["SET NAMES", "SET NAMES DEFAULT", "SET enable_seqscan TO DEFAULT",
             "SET enable_indexscan = off", "RESET enable_hashjoin",
             "SET application_name TO 'test name'", "RESET application_name", "PASSWORD NULL"]
    limits = ["CONNECTION LIMIT -1", "CONNECTION LIMIT +1", "CONNECTION LIMIT 11"]
    flags = ["NOLOGIN", "INHERIT", "NOCREATEDB", "NOCREATEROLE", "NOINHERIT LOGIN",
             "NOREPLICATION", "NOBYPASSRLS"]
    forms = ["ROLE CURRENT_ROLE", "USER CURRENT_USER", "USER CURRENT_ROLE", "ROLE CURRENT_USER"]
    own = [f"ALTER {ref} {edit}" for ref in forms for edit in edits]
    administrative = [f"ALTER {ref} {edit}" for ref in forms for edit in flags + limits]
    for actor in ("sqlean_test", "client", "pg_monitor", "creator"):
        with db.transaction(force_rollback=True):
            db.execute(SEED + "CREATE ROLE creator CREATEROLE; ALTER ROLE creator SET enable_seqscan TO on")
            if actor != "sqlean_test":
                db.execute("SET LOCAL ROLE " + actor)
            # Each command sees only the requested projection. The hidden
            # initial catalogs and the role targets differ across actors.
            check(args, db, path, dict(tables=[], rawModeVariables=[]), own, counts, writes)
            session = dict(tables=[], sessionSettings=settings(db, login))
            calls = own + administrative + ["ALTER ROLE ALL SET NAMES", "ALTER ROLE ALL RESET ALL"]
            if actor == "sqlean_test":
                calls += ["ALTER USER client NOLOGIN", "ALTER ROLE CURRENT_ROLE RESET ALL",
                          "ALTER GROUP CURRENT_ROLE DROP USER SESSION_USER",
                          "ALTER GROUP CURRENT_USER ADD USER SESSION_USER",
                          "ALTER ROLE client CONNECTION LIMIT 30", "ALTER ROLE client PASSWORD NULL",
                          "ALTER ROLE client SET NAMES", "DROP ROLE SESSION_USER",
                          "CREATE GROUP client"]
            check(args, db, path, session, calls, counts, writes)
            if actor != "sqlean_test":
                inv = projected(db, [])["objectOwners"]
                for _, ctx in images(inv, direct=True):
                    check(args, db, path, ctx, administrative + [
                        "ALTER ROLE CURRENT_ROLE PASSWORD NULL", "ALTER USER CURRENT_USER PASSWORD NULL"
                    ], counts, writes)


def predefined(args, db, path):
    """Predefined roles still have implicit access to their own settings."""
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL ROLE pg_monitor")
        db.execute("ALTER USER CURRENT_ROLE SET client_encoding TO 'UTF8'")
        with db.transaction(force_rollback=True):
            db.execute("RESET ROLE")
            catalog_state = inventory(db)
        catalog_state["schemaState"] = db.execute(STATE).fetchone()[0]
        admin = dict(db.execute("""
            SELECT rolname,pg_has_role(current_user,oid,'USAGE WITH ADMIN OPTION') FROM pg_roles"""))
        for row in catalog_state["roleCatalog"]["entries"]:
            row["admin"] = admin[row["name"]]
        examples = ["ALTER USER CURRENT_USER SET NAMES DEFAULT", "ALTER ROLE CURRENT_ROLE PASSWORD NULL",
                    "ALTER ROLE pg_monitor SET NAMES", "ALTER ROLE pg_monitor PASSWORD NULL"]
        canonical, reports = paired(args.binary, path, catalog_state, examples)
        for i, (q, form, answer) in enumerate(zip(examples, canonical, reports, strict=True)):
            for text in (q, form):
                expected, after = native(db, text)
                require(expected == ("00000" if i < 2 else "42939") == status(answer),
                        (text, expected, answer.get("diagnostic")))
                checked_report(args.binary, path, text, answer)
                if after is not None:
                    output = answer["outputCatalog"]["roleCatalog"]
                    entry, = [r for r in output["entries"] if r["name"] == "pg_monitor"]
                    require(entry["passwordFree"] == after[0]["pg_monitor"][2], "password flag")
                    rows = {(r["role"], r["database"]): {v["name"]: v["value"] for v in r["values"]}
                            for r in output["settings"]["rows"]}
                    require(rows == after[1] and answer["catalogUnchanged"] is (i == 1), text)


def controls(args, db, path, login):
    with db.transaction(force_rollback=True):
        db.execute("SET TRANSACTION READ ONLY")
        env = dict(tables=[], sessionSettings=settings(db, login))
        qs = ["ALTER ROLE CURRENT_ROLE PASSWORD NULL", "ALTER USER CURRENT_USER SET NAMES",
              "ALTER ROLE CURRENT_USER CREATEROLE", "DROP ROLE IF EXISTS missing"]
        forms, results = paired(args.binary, path, env, qs)
        for q, form, doc in zip(qs, forms, results, strict=True):
            require(doc["refutation"] == "transaction-read-only"
                    and issue(doc) == native(db, q)[0] == native(db, form)[0] == "25006", q)
    with db.transaction(force_rollback=True):
        session = settings(db, login)
        env = dict(tables=[], sessionSettings=session)
        bogus = deepcopy(session)
        bogus["phase"] = "failed"
        unknown = deepcopy(session)
        unknown["roles"] = []
        bad = inventory(db)
        bad["roleCatalog"]["entries"] = []
        for data in [dict(env, sessionSettings=bogus), dict(env, sessionSettings=unknown), bad,
                     dict(tables=[], rawModeVariables=["x"]), dict(tables=[], extra=True)]:
            _, reports = paired(args.binary, path, data, [
                "ALTER ROLE CURRENT_ROLE PASSWORD NULL", "ALTER USER CURRENT_USER SET NAMES"])
            require(all(d["status"] in ("invalid", "unsupported") and "roleAction" not in d
                        for d in reports), "conflicting registration")
        sql = "ALTER USER CURRENT_USER SET NAMES 'UTF8'"
        forms, (current,) = paired(args.binary, path, dict(tables=[]), [sql])
        require(issue(current) == "00000" and current["roleAction"] == {
            "kind": "ownSettings", "change": {"write": {"name": "client_encoding", "value": "UTF8"}}
        }, "client encoding action")
        for text in (sql, forms[0]):
            checked_report(args.binary, path, text, current)
        authority = [
            'ALTER ROLE "current_user" SET NAMES', 'ALTER USER "current_role" PASSWORD NULL',
            "ALTER ROLE SESSION_USER SET NAMES", "ALTER ROLE CURRENT_ROLE RESET ALL",
            "ALTER USER CURRENT_USER IN DATABASE postgres SET NAMES", "ALTER ROLE ALL SET NAMES",
            "ALTER ROLE CURRENT_ROLE SET enable_seqscan FROM CURRENT",
            "ALTER ROLE CURRENT_USER CONNECTION LIMIT 1",
            "ALTER ROLE CURRENT_ROLE SET work_mem FROM CURRENT", "ALTER ROLE CURRENT_USER INHERIT"]
        forms, reports = paired(args.binary, path, dict(tables=[]), authority)
        from check_role_transitions_cli import previous
        from check_role_routine_lookup_cli import restore
        from check_stock_role_settings_cli import observe as stock_effect, stock_controls, stored
        # FROM CURRENT stores the session display in pg_db_role_setting.
        # Check the stock projection before restoring the supplied-table obligations.
        for i, key, display in ((6, "enable_seqscan", "on"), (8, "work_mem", "4MB")):
            expected = stored(key, display)
            require(forms[i] == f'ALTER ROLE CURRENT_ROLE SET "{key}" FROM CURRENT;', ("rendered setting", key))
            for text in (authority[i], forms[i]):
                require(stock_effect(db, text) == expected, ("stored display", key))
                checked_report(args.binary, path, text, reports[i])
        reports[6], reports[8] = stock_controls(
            args.binary, path, [authority[6], authority[8]], [reports[6], reports[8]],
            [stored("enable_seqscan", "on"), stored("work_mem", "4MB")])
        for i in (0, 2, 4, 5):
            reports[i] = restore(reports[i], "42704" if i == 0 else "00000")
        for i in (1, 3, 7, 9):
            row = reports[i]
            effect = row["roleTransition"]
            require(issue(row) == "00000" and "roleAction" not in row and "outputCatalog" not in row and
                    effect["additionalRoles"] == (["current_role"] if i == 1 else []), ("conditional scope", i))
            edits = dict(effect["edits"])
            if i == 7:
                entry, = edits.pop("written")
                require(entry["name"] == "sqlean_test" and entry["connectionLimit"] == 1, entry)
            require(not any(edits.values()), ("unexpected role changes", i, edits))
            reports[i] = previous(row)
        require(all(issue(d) == "deferred" and "roleAction" not in d for d in reports), "missing authority")
        sql = "ALTER ROLE CURRENT_ROLE SET work_mem TO '10MB'"
        forms, (numeric,) = paired(args.binary, path, dict(tables=[]), [sql])
        require(issue(numeric) == "00000" and numeric["roleAction"] == {
            "kind": "ownSettings", "change": {"write": {"name": "work_mem", "value": "10MB"}}
        }, "numeric role action")
        for text in (sql, forms[0]):
            checked_report(args.binary, path, text, numeric)
        _, partial = paired(args.binary, path, env, [
            "DROP ROLE IF EXISTS absent", "CREATE GROUP absent", "ALTER ROLE absent SET NAMES",
            "ALTER ROLE CURRENT_ROLE IN DATABASE postgres SET NAMES"])
        require(all(issue(d) == "deferred" for d in partial), "unobserved catalog name")
        _, reports = paired(args.binary, path, env, [
            "ALTER ROLE pg_monitor SET NAMES", "ALTER ROLE CURRENT_ROLE CONNECTION LIMIT -2",
            "ALTER USER CURRENT_ROLE INHERIT NOINHERIT"])
        require([issue(d) for d in reports] == ["42939", "22023", "42601"], "error priority")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        check_initial(db)
        login = observe(db)
        path = Path(tmp) / "actions.json"
        counts, writes = Counter(), Counter()
        contexts(args, db, path, login, counts, writes)
        check_initial(db)
        if not args.baseline:
            controls(args, db, path, login)
            predefined(args, db, path)
        check_initial(db)
    require(counts == EXPECTED and writes == {"changed": 160}, (counts, writes))
    print("Session role actions", sum(counts.values()), dict(sorted(counts.items())), writes["changed"])


if __name__ == "__main__":
    main()
