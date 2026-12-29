#!/usr/bin/env python3
"""Exercise role defaults on the connected database and on databases with observed owners."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import catalog_row, checked_report, digest, read
from check_assurance_cli import EXE
from check_create_schema_cli import STATE
from check_database_ddl_cli import DATABASES
from check_initial_database_transitions_cli import local_cluster
from check_initial_roles_cli import SNAP
from check_owner_actions_cli import apply
from check_owner_roles_cli import projected
from check_partial_privileges_cli import images, issue
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import ownership_pairs, paired, status
from check_session_actions_cli import NEED_DATABASE, catalog, native
from check_session_role_resolution_cli import settings, observe

REVIEWED = "8a18f6e611d6dc70ab444a5b30939bf84ba30c0256ec91868cb1d0c487f33244"
EXPECTED = {"00000": 414, "3D000": 320, "42501": 452, "changed": 302}
EDITS = ["SET NAMES", "SET NAMES DEFAULT", "SET enable_indexscan = off",
         "RESET enable_indexscan", "SET enable_hashjoin TO 'YeS'",
         "SET enable_seqscan TO DEFAULT", "SET application_name TO 'db=test'",
         "RESET application_name"]
ACTORS = ("sqlean_test", "d_owner", "d_child", "d_grandchild", "d_guest", "pg_monitor")
SEED = """
CREATE ROLE d_owner;
CREATE ROLE d_child;
CREATE ROLE d_grandchild;
CREATE ROLE d_guest CREATEDB;
GRANT d_owner TO d_child WITH INHERIT TRUE, SET FALSE;
GRANT d_child TO d_grandchild WITH INHERIT TRUE;
GRANT d_owner TO d_guest WITH INHERIT FALSE, SET TRUE;
"""
# This cluster is password-free. Check that invariant under the login identity.
FULL = SNAP.replace("(SELECT a.rolpassword IS NULL FROM pg_authid a WHERE a.oid=r.oid)", "true")


def full(db):
    ctx = db.execute(FULL).fetchone()[0]
    ctx["roleCatalog"]["settings"]["databaseInfo"] = db.execute(DATABASES).fetchone()[0]
    return ctx


def owners(db):
    ctx = projected(db, [])["objectOwners"]
    query = catalog_row("pg_database", "datname", "datdba", "datname IN ('witness_1','postgres')")
    ctx["objects"] = read(db, "SELECT json_agg(obj) FROM (" + query + ") q")
    ctx["closedNames"] = [["pg_database", n] for n in ("witness_1", "postgres", "missing_db")]
    return ctx


def check(args, db, path, records, counts, key, env, queries):
    actor, = db.execute("SELECT current_user").fetchone()
    before = catalog(db)
    forms, docs = paired(args.binary, path, env, queries)
    seen = set()
    for q, form, doc in zip(queries, forms, docs, strict=True):
        code, after = native(db, q)
        require((code, after) == native(db, form), ("roundtrip", q))
        changed = after is not None and after != before
        records.append((key, actor, q, form, code, changed))
        counts[key][code] += 1
        counts[key]["changed"] += changed
        if args.baseline:
            diagnostic = "role.database_owner" if key == "full" else "role.catalog"
            require(issue(doc) == "deferred" and doc["diagnostic"]["code"] == diagnostic,
                    (key, actor, q, doc.get("diagnostic")))
            continue
        require((status(doc) if key == "full" else issue(doc)) == code, (key, actor, q, code, doc.get("diagnostic")))
        if after is None:
            require("outputCatalog" not in doc and "roleAction" not in doc, q)
        elif key == "full":
            output = doc["outputCatalog"]
            expected = deepcopy(env)
            rows = output["roleCatalog"]["settings"]["rows"]
            actual = {(r["role"], r["database"]): {v["name"]: v["value"] for v in r["values"]} for r in rows}
            expected["roleCatalog"]["settings"]["rows"] = rows
            require(after == (before[0], actual, before[2]) and output == expected and
                    doc["catalogUnchanged"] is (not changed), (key, actor, q))
        else:
            action = doc["roleAction"]
            if key == "implicit":
                require(action["kind"] == "ownSettings", action)
                action = dict(action, kind="settings", role=actor)
            require(action["kind"] == "settings" and apply(before, action) == after
                    and "outputCatalog" not in doc and "catalogUnchanged" not in doc, (key, actor, q, action))
        if code not in seen:
            for text in (q, form):
                checked_report(args.binary, path, text, doc)
            seen.add(code)
    require(before == catalog(db), "settings leaked past rollback")


def controls(args, db, path, login):
    personal = "ALTER ROLE CURRENT_USER IN DATABASE witness_1 SET NAMES"
    everyone = "ALTER ROLE ALL IN DATABASE witness_1 SET NAMES"

    def unresolved(env, query):
        _, (answer,) = paired(args.binary, path, env, [query])
        require(issue(answer) == "deferred" and "roleAction" not in answer, (query, answer.get("diagnostic")))

    compact = dict(tables=[], currentDatabase="witness_1")
    for other in ("postgres", "Witness_1", "", None, 123):
        unresolved(dict(compact, currentDatabase=other), personal)
    unresolved(compact, everyone)
    # Adding the connected name preserves independent decisions.
    env = dict(compact, sessionSettings=settings(db, login), schemaState=db.execute(STATE).fetchone()[0])
    checks = ["ALTER USER absent IN DATABASE witness_1 SET NAMES", "ALTER ROLE CURRENT_ROLE SET NAMES"]
    forms, docs = paired(args.binary, path, env, checks)
    for q, form, doc, code in zip(checks, forms, docs, ("42704", "00000"), strict=True):
        require(issue(doc) == native(db, q)[0] == native(db, form)[0] == code, q)
    unresolved(compact, "ALTER USER SESSION_USER IN DATABASE witness_1 SET NAMES")
    unresolved(compact, "ALTER USER CURRENT_ROLE IN DATABASE witness_1 RESET ALL")
    unresolved(dict(compact, rawModeVariables=["x"]), personal)
    unresolved(dict(compact, objectOwners=owners(db)), personal)
    with db.transaction(force_rollback=True):
        db.execute("SET TRANSACTION READ ONLY")
        env = dict(compact, sessionSettings=settings(db, login))
        forms, docs = paired(args.binary, path, env, [personal, everyone])
        for q, form, answer in zip([personal, everyone], forms, docs, strict=True):
            require(answer["refutation"] == "transaction-read-only" and
                    issue(answer) == native(db, q)[0] == native(db, form)[0] == "25006", q)
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL ROLE d_child")
        unresolved(dict(compact, sessionSettings=settings(db, login)), everyone)
        without_graph = full(db)
        del without_graph["roleCatalog"]["memberships"]
        unresolved(without_graph, everyone)
        missing_owner = full(db)
        del missing_owner["roleCatalog"]["settings"]["databaseInfo"]
        unresolved(missing_owner, everyone)
        mixed = full(db)
        for row in mixed["roleCatalog"]["settings"]["databaseInfo"]["entries"]:
            if row["name"] == "witness_1":
                row["owner"] = "d_guest"
        unresolved(mixed, everyone)
        unresolved(projected(db, ["witness_1"]), everyone)
        conflict = owners(db)
        conflict["closedNames"] = []
        row, = [row for row in conflict["objects"] if row["name"] == "witness_1"]
        conflict["objects"].append(dict(row, oid=row["oid"] + 100, owner="d_guest"))
        unresolved(dict(tables=[], objectOwners=conflict), everyone)
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL ROLE d_owner")
        direct = full(db)
        del direct["roleCatalog"]["memberships"]
        (form,), (doc,) = paired(args.binary, path, direct, [everyone])
        require(status(doc) == native(db, everyone)[0] == native(db, form)[0] == "00000", everyone)


def run(args, db, path, records, counts):
    selected = [q for i, q, _, _ in ownership_pairs(args.binary, path) if i in NEED_DATABASE]
    require(len(selected) == 4, selected)
    login = observe(db)
    if not args.baseline:
        controls(args, db, path, login)
    compact = dict(tables=[], currentDatabase="witness_1")
    personal = [f"ALTER {ref} IN DATABASE witness_1 {edit}" for ref in
                ("ROLE CURRENT_USER", "USER CURRENT_ROLE") for edit in EDITS]
    everyone = [f"ALTER {alias} ALL IN DATABASE {name} {edit}"
                for alias in ("ROLE", "USER") for name in ("witness_1", "postgres", "missing_db")
                for edit in EDITS]
    for actor in ACTORS:
        with db.transaction(force_rollback=True):
            if actor != "sqlean_test":
                db.execute("SET LOCAL ROLE " + actor)
            session = dict(compact, sessionSettings=settings(db, login), schemaState=db.execute(STATE).fetchone()[0])

            def compare(key, env, queries):
                check(args, db, path, records, counts, key, env, queries)

            compare("implicit", compact, personal)
            if actor == "sqlean_test":
                compare("generated", session, selected)
                compare("session", session, [f"ALTER USER {ref} IN DATABASE witness_1 {edit}"
                                             for ref in ("d_child", "d_guest", "ALL", "SESSION_USER")
                                             for edit in EDITS + ["RESET ALL"]])
            else:
                compare("session", session, personal)
                for key, env in images(owners(db), direct=True):
                    compare(key, env, everyone)
                compare("full", full(db), everyone + [
                    "ALTER ROLE ALL IN DATABASE witness_1 RESET ALL",
                    "ALTER USER ALL IN DATABASE witness_1 SET enable_hashjoin FROM CURRENT"])



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    records = []
    counts = {key: Counter() for key in ("generated", "implicit", "session", "objectOwners", "catalogObjects",
                                          "renameState", "full")}
    with local_cluster(args.local_bin) as admin, TemporaryDirectory() as tmp:
        admin.execute(SEED)
        admin.execute("CREATE DATABASE witness_1 OWNER d_owner")
        require(admin.execute("SELECT bool_and(rolpassword IS NULL) FROM pg_authid").fetchone()[0],
                "unexpected password")
        # Keep pg_monitor's row absent and seed every other target.
        for target in ("CURRENT_ROLE", "d_owner", "d_child", "d_grandchild", "d_guest", "ALL"):
            admin.execute(f"ALTER ROLE {target} IN DATABASE witness_1 SET client_encoding TO 'UTF8'")
            admin.execute(f"ALTER ROLE {target} IN DATABASE witness_1 SET enable_seqscan TO on")
        with psycopg.connect(host=admin.info.host, port=admin.info.port, user=admin.info.user, dbname="witness_1",
                             autocommit=True, prepare_threshold=None) as db:
            db.execute("SET statement_timeout='8s'")
            run(args, db, Path(tmp) / "actions.json", records, counts)
    totals = sum(counts.values(), Counter())
    require(totals == EXPECTED and len(records) == 1186 and digest(records) == REVIEWED,
            (totals, digest(records), counts))
    print("Database role actions", len(records), dict(sorted(totals.items())), digest(records))


if __name__ == "__main__":
    main()
