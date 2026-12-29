#!/usr/bin/env python3
"""Check symbolic role changes on three PostgreSQL 16.15 ownership inventories."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

import check_address_production_pairs_cli as objects
import check_owner_roles_cli as owners
import check_partial_privileges_cli as partial
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_role_ddl_cli import FLAG_SQL
from check_role_prerequisites_cli import paired


REVIEWED = "cdb14cdf42171ef7e1d5f58b3ec0a2229d36ed310fe32d7550e7616f5a97528d"
EXPECTED = {"00000": 360, "42501": 27, "3D000": 15, "0LP01": 9, "42704": 6, "42710": 6, "55006": 6}
WRITES = {"seeded": 150, "ordinary": 48, "original": 9}
DIRECT = [40, 249, 250, 251, 491, 493, 496, 500, 501, 525, 528, 529, 530, 532,
          534, 535, 537, 539, 549, 550, 16191, 16197]
DATABASE = [526, 531, 536, 538]
SEED = """
CREATE ROLE client NOINHERIT NOLOGIN CONNECTION LIMIT 3;
CREATE ROLE colleague;
GRANT colleague TO client WITH INHERIT FALSE;
ALTER ROLE client SET client_encoding TO 'UTF8';
ALTER ROLE client SET enable_seqscan TO off;
ALTER ROLE client SET application_name TO 'unchanged';
ALTER ROLE client IN DATABASE postgres SET enable_hashjoin TO off;
ALTER ROLE ALL IN DATABASE postgres SET client_encoding TO 'UTF8';
ALTER ROLE ALL SET application_name TO 'untouched';
ALTER ROLE ALL SET client_encoding TO 'UTF8';
ALTER ROLE CURRENT_ROLE SET client_encoding TO 'UTF8';
"""


def groups():
    sql = probes() + probes(True)
    originals = [sql[i]["sql"] for i in DIRECT]
    missing = [sql[i]["sql"] for i in DATABASE]
    edits = ["SET NAMES", "SET NAMES DEFAULT", "SET enable_seqscan TO 'on'",
             "SET enable_seqscan TO DEFAULT", "RESET enable_indexscan",
             "SET enable_hashjoin TO off", "SET application_name TO 'role_test'",
             "RESET application_name"]
    targets = ["ROLE client", "USER CURRENT_ROLE", "ROLE ALL",
               "ROLE client IN DATABASE postgres", "USER ALL IN DATABASE template1"]
    yield "original", "", originals
    yield "absent-database", "", missing
    yield "seeded", SEED, originals + [
        "ALTER GROUP client ADD USER client", "ALTER GROUP client DROP USER client",
        "ALTER ROLE client LOGIN INHERIT",
        "ALTER USER client CREATEDB NOINHERIT",
        "ALTER USER client PASSWORD NULL", "ALTER ROLE client CONNECTION LIMIT -1",
        "ALTER ROLE client CONNECTION LIMIT 2147483647", "ALTER ROLE client CONNECTION LIMIT 0",
        "CREATE GROUP client", "CREATE USER client", "CREATE USER fresh",
        "CREATE ROLE fresh", "CREATE GROUP fresh", "DROP USER IF EXISTS fresh",
        "DROP ROLE sqlean_test", "DROP ROLE IF EXISTS sqlean_test",
    ] + [f"ALTER {target} {edit}" for target in targets for edit in edits + ["RESET ALL"]]
    yield "ordinary", SEED + "SET LOCAL ROLE client", [
        f"ALTER {target} {edit}" for target in ["ROLE client", "USER CURRENT_USER",
        "USER CURRENT_ROLE IN DATABASE postgres", "ROLE ALL"] for edit in edits
    ] + ["ALTER ROLE ALL RESET ALL", "ALTER ROLE CURRENT_ROLE IN DATABASE missing SET NAMES"]


def inventory(db, label):
    data = owners.projected(db, ["witness_1", "fresh"])["objectOwners"]
    if label == "absent-database":
        data["closedNames"].append(["pg_database", "witness_1"])
    if label in ("seeded", "ordinary"):
        data["closedNames"].append(["pg_database", "missing"])
        query = objects.catalog_row("pg_database", "datname", "datdba", "datname='template1'")
        data["objects"] = objects.read(db, "SELECT json_agg(obj) FROM (" + query + ") q")
    return data


def snapshot(db):
    superuser, = db.execute("SELECT rolsuper FROM pg_roles WHERE rolname=current_user").fetchone()
    source = "pg_authid" if superuser else "pg_roles"
    free = "rolpassword IS NULL" if superuser else "NULL"
    entries = {n: (set(flags), limit, password_free) for n, flags, limit, password_free in
               db.execute(f"SELECT rolname,{FLAG_SQL},rolconnlimit,{free} FROM {source}")}
    rows = {}
    for role, database, config in db.execute("""
        SELECT r.rolname,d.datname,s.setconfig FROM pg_db_role_setting s
        LEFT JOIN pg_roles r ON r.oid=s.setrole LEFT JOIN pg_database d ON d.oid=s.setdatabase"""):
        rows[role, database] = dict(item.split("=", 1) for item in config)
    graph = sorted(db.execute("SELECT roleid,member,grantor,admin_option,inherit_option,set_option FROM pg_auth_members"))
    return entries, rows, graph


def observe(db, text):
    try:
        with db.transaction(force_rollback=True):
            db.execute(text, prepare=True)
            return "00000", snapshot(db)
    except psycopg.Error as exc:
        return exc.sqlstate, None


def apply(before, action):
    entries, rows, graph = deepcopy(before)
    kind = action["kind"]
    target = action.get("role")
    if kind == "settings":
        key = (target, action["database"])
        change = action["change"]
        row = rows.setdefault(key, {})
        if change == "clearAll":
            row.clear()
        elif change == "clearEncoding":
            row.pop("client_encoding", None)
        else:
            setting = change["write"]
            if setting["value"] is None:
                row.pop(setting["name"], None)
            else:
                row[setting["name"]] = setting["value"]
        if not row:
            rows.pop(key)
    elif kind == "create":
        require(target not in entries, action)
        entries[target] = set(action["flags"]), -1, True
    elif kind != "unchanged":
        flags, limit, free = entries[target]
        if kind == "flags":
            for name, enabled in action["flags"]:
                (flags.add if enabled else flags.discard)(name)
        elif kind == "connectionLimit":
            limit = action["limit"]
        else:
            require(kind == "clearPassword", action)
            free = True
        entries[target] = flags, limit, free
    return entries, rows, graph


def replay(args, db, path, label, calls, counts, changes, records):
    owner = inventory(db, label)
    before = snapshot(db)
    forms, _ = paired(args.binary, path, {"tables": []}, calls)
    observations = [observe(db, text) for text in calls]
    require(observations == [observe(db, text) for text in forms], (label, "native roundtrip"))
    records.append([label, list(zip(calls, forms, [s for s, _ in observations], strict=True))])
    for key, ctx in partial.images(owner, direct=True):
        canonical, docs = paired(args.binary, path, ctx, calls)
        require(canonical == forms, (label, key, "rendering"))
        checked = set()
        for q, form, doc, (state, after) in zip(calls, forms, docs, observations, strict=True):
            result = partial.issue(doc)
            counts[state] += 1
            if after is not None and after != before:
                changes[label] += 1
            if args.baseline:
                require(result == "deferred", (label, key, q, result))
                continue
            require(result == state, (label, key, q, result, state, doc.get("diagnostic")))
            if state == "00000":
                effect = doc["roleAction"]
                require(apply(before, effect) == after, (label, key, q, effect))
                if effect["kind"] == "unchanged":
                    require(doc["catalogUnchanged"] and doc["outputCatalog"] == ctx, (key, q))
                else:
                    require("outputCatalog" not in doc and "catalogUnchanged" not in doc, (key, q))
            else:
                require(doc["refutation"] == "role-action", (label, key, q))
            bucket = (state, doc.get("roleAction", {}).get("kind"))
            if bucket not in checked:
                for text in (q, form):
                    objects.checked_report(args.binary, path, text, doc)
                checked.add(bucket)


def controls(args, db, path):
    data = inventory(db, "original")
    for _, ctx in partial.images(data, direct=True):
        _, docs = paired(args.binary, path, ctx, [
            "ALTER ROLE CURRENT_ROLE IN DATABASE witness_1 SET NAMES",
            "ALTER ROLE CURRENT_ROLE SET application_name FROM CURRENT",
            "ALTER GROUP CURRENT_ROLE ADD USER unregistered",
            "ALTER ROLE unregistered RESET ALL", "DROP ROLE unregistered",
            "CREATE ROLE unregistered", "ALTER ROLE CURRENT_ROLE NOSUPERUSER"])
        require(all(partial.issue(doc) == "deferred" for doc in docs), "open role facts")
    with db.transaction(force_rollback=True):
        db.execute(SEED + "SET LOCAL ROLE client")
        data = inventory(db, "ordinary")
        for _, ctx in partial.images(data, direct=True):
            forms, docs = paired(args.binary, path, ctx, [
                "ALTER ROLE CURRENT_USER RESET ALL", "ALTER ROLE colleague SET NAMES",
                "ALTER ROLE ALL IN DATABASE postgres SET NAMES", "ALTER ROLE client INHERIT",
                "ALTER GROUP client DROP USER client", "DROP ROLE colleague", "CREATE GROUP fresh"])
            require([partial.issue(doc) for doc in docs] == ["deferred"] * 3 + ["42501"] + ["deferred"] * 3,
                    "only the non-superuser self-edit is denied without additional ADMIN evidence")
            for text in ("ALTER ROLE client INHERIT", forms[3]):
                objects.checked_report(args.binary, path, text, docs[3])
                require(observe(db, text) == ("42501", None), "self-admin check")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    records, counts, changes = [], Counter(), Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.info.server_version == 160015, "expected PG16.15")
        path = Path(tmp) / "inventory.json"
        for label, setup, calls in groups():
            with db.transaction(force_rollback=True):
                if setup:
                    db.execute(setup)
                replay(args, db, path, label, calls, counts, changes, records)
        controls(args, db, path)
    require(objects.digest(records) == REVIEWED, "unreviewed role action pairs")
    require(counts == EXPECTED and changes == WRITES, (counts, changes))
    print("Owner role actions", sum(counts.values()), dict(sorted(counts.items())), sum(changes.values()))


if __name__ == "__main__":
    main()
