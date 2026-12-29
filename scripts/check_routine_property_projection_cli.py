#!/usr/bin/env python3
"""Test ALTER routine identity checks and attribute updates without a prior pg_proc row."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_postgresql_grammar_cli import require
from check_routine_property_pairs_cli import (
    EXE, IDS, PIN, SCENARIOS, checked_report, digest, inventory, local_cluster, observe, probes, typed,
)


def projection(state):
    return {"tables": [], "alterObjectState": state["alterObjectState"]}


def replay(rows, patch):
    result = deepcopy(rows)
    row, = [r for r in result if r["oid"] == patch["oid"]]
    for write in patch["writes"]:
        (key, value), = write.items()
        if key == "resetAll":
            require(value is True, write)
            row["config"].clear()
        elif key == "config":
            name, setting = value["name"], value["value"]
            config = row["config"]
            index = next((i for i, (k, _) in enumerate(config) if k == name), len(config))
            config[index:index+1] = [] if setting is None else [[name, setting]]
        else:
            require(key in ("volatility", "strict", "cost", "securityDefiner", "leakproof", "parallelSafety"), write)
            row[key] = value
    return result


def pairs(binary, path):
    corpus = probes() + probes(True)
    sql = [corpus[i]["sql"] for i in IDS]
    items = typed(binary, path, sql, {"tables": []})
    rows = [(i, q, doc["canonical"]) for i, q, doc in zip(IDS, sql, items, strict=True)]
    require(digest(rows) == PIN, "changed routine property inputs")
    return rows


def compare(binary, db, path, rows, state, pending):
    data = projection(state)
    forms = [typed(binary, path, [row[j] for row in rows], data) for j in (1, 2)]
    counts = Counter()
    for (i, q, canonical), a, b in zip(rows, *forms, strict=True):
        doc = a["static"]
        require(a["ast"] == b["ast"] and doc == b["static"], (q, canonical, a, b))
        for sql in (q, canonical):
            checked_report(binary, path, sql, doc)
        seen = observe(db, q)
        require(seen == observe(db, canonical), (q, seen))
        code, attrs = seen
        require("catalogUnchanged" not in doc and "outputRoutinePropertyState" not in doc, (q, doc))
        if i in pending:
            require(doc["status"] == "unsupported" and "routinePropertyUpdate" not in doc, (q, seen, doc))
            counts["conditional"] += 1
        elif code != "00000":
            require(doc["status"] == "invalid" and "routinePropertyUpdate" not in doc and
                    doc["diagnostic"]["code"] == "postgresql." + code, (q, seen, doc))
            counts["invalid"] += 1
        else:
            require(doc["status"] == "valid" and doc.get("routinePropertyUpdate"), (q, doc))
            actual = replay(state["routinePropertyState"]["attributes"], doc["routinePropertyUpdate"])
            require(actual == attrs, (q, doc, actual, attrs))
            counts["valid"] += 1
    return counts


def controls(binary, db, path):
    db.execute("ALTER FUNCTION public.witness_1() SET work_mem TO '4MB' SET enable_seqscan TO off")
    state = inventory(db)
    commands = [
        "ALTER FUNCTION public.witness_1() SET work_mem TO '8MB' SET enable_hashjoin TO on",
        "ALTER FUNCTION witness_1 RESET enable_seqscan SET enable_seqscan TO on RESET work_mem",
        "ALTER FUNCTION witness_1 RESET ALL SET work_mem TO '9MB'",
        "ALTER ROUTINE witness_1() IMMUTABLE CALLED ON NULL INPUT SECURITY DEFINER COST 0.1 PARALLEL SAFE",
        "ALTER FUNCTION witness_1 STRICT COST 1e-46 ROWS 3",
        "ALTER FUNCTION witness_1 SET work_mem TO '16kB'",
        "ALTER PROCEDURE witness_1() SECURITY DEFINER",
        "ALTER ROUTINE witness_1(int) STABLE",
        "ALTER FUNCTION noschema.witness_1() STRICT",
        "ALTER FUNCTION witness_1 SET enable_seqscan FROM CURRENT",
        "ALTER FUNCTION witness_1 SET work_mem TO '1MB' ROWS 2",
        "ALTER FUNCTION witness_1 SET TIME ZONE 'UTC'",
        "ALTER FUNCTION witness_1 SET TIME ZONE 'Europe/London'",
        "ALTER FUNCTION witness_1 SET TIME ZONE 'ABC_3'",
    ]
    items = typed(binary, path, commands, projection(state))
    rows = [(i, q, item["canonical"]) for i, (q, item) in enumerate(zip(commands, items, strict=True))]
    compare(binary, db, path, rows, state, {9, 10})
    # The TimeZone check hook runs during ALTER, before invocation.
    unknown = "ALTER FUNCTION witness_1 SET TIME ZONE 'neverzone'"
    for supplied in (state, projection(state)):
        item, = typed(binary, path, [unknown], supplied)
        for q in (unknown, item["canonical"]):
            require(observe(db, q)[0] == "22023", q)
            row, = typed(binary, path, [q], supplied)
            doc = row["static"]
            require(doc["status"] == "unsupported" and "routinePropertyUpdate" not in doc and
                    "outputRoutinePropertyState" not in doc, doc)
            checked_report(binary, path, q, doc)
    broken = deepcopy(projection(state))
    objects = broken["alterObjectState"]["objects"]
    objects.append(objects[0])
    for supplied, status in [(broken, "invalid"), (dict(projection(state), unrelated=[]), "unsupported"),
                             (dict(projection(state), routinePropertyState=None), "invalid")]:
        item, = typed(binary, path, [commands[0]], supplied)
        doc = item["static"]
        require(doc["status"] == status and "routinePropertyUpdate" not in doc, doc)


def shadowing(binary, db, path):
    with db.transaction(force_rollback=True):
        for name in ("text", "uuid"):
            db.execute(f"CREATE FUNCTION public.witness_1(pg_catalog.{name}) RETURNS int RETURN 1")
            db.execute(f"CREATE TYPE public.{name} AS ENUM ('local')")
        state = inventory(db)
        db.execute("SET LOCAL search_path=public,pg_catalog")
        state["alterObjectState"]["searchPath"] = ["public", "pg_catalog"]
        for supplied in (state, projection(state)):
            for name in ("text", "uuid"):
                sql = f"ALTER FUNCTION witness_1({name}) STRICT"
                item, = typed(binary, path, [sql], supplied)
                for q in (sql, item["canonical"]):
                    require(observe(db, q)[0] == "42883", q)
                    row, = typed(binary, path, [q], supplied)
                    doc = row["static"]
                    require(doc["status"] == "unsupported" and
                            doc["diagnostic"]["code"] == "routine_property.signature" and
                            "routinePropertyUpdate" not in doc and "outputRoutinePropertyState" not in doc, doc)
                    checked_report(binary, path, q, doc)


def ownership(binary, db, path):
    db.execute("CREATE ROLE property_editor")
    db.execute("ALTER FUNCTION public.witness_1() OWNER TO property_editor")
    state = inventory(db)
    state["alterObjectState"].update(actor="property_editor", ownedRoles=["property_editor"],
                                    superuser=False, writable=[])
    db.execute("SET LOCAL ROLE property_editor")
    commands = [
        "ALTER FUNCTION witness_1() SECURITY DEFINER STRICT PARALLEL RESTRICTED",
        "ALTER FUNCTION witness_1() NOT LEAKPROOF",
        "ALTER FUNCTION witness_1() LEAKPROOF",
        "ALTER FUNCTION witness_1() LEAKPROOF ROWS 2",
        "ALTER FUNCTION AUTHORIZATION STRICT",
        "ALTER FUNCTION AUTHORIZATION STRICT STRICT",
        "ALTER FUNCTION witness_1() SET enable_seqscan TO on",
    ]
    items = typed(binary, path, commands, projection(state))
    rows = [(i, q, item["canonical"]) for i, (q, item) in enumerate(zip(commands, items, strict=True))]
    counts = compare(binary, db, path, rows, state, set())
    require(counts == {"valid": 3, "invalid": 4}, counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    total = Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.execute("SHOW server_version_num").fetchone()[0] == "160015", "expected PG16.15")
        path = Path(tmp) / "schema.json"
        rows = pairs(args.binary, path)
        for label, setup in SCENARIOS.items():
            with db.transaction(force_rollback=True):
                db.execute("SET LOCAL search_path=pg_catalog,public")
                if setup:
                    db.execute(setup)
                pending = {3797, 3798, 3800, 3801, 3802, 4071, 4072} if label in ("scalar", "rows") else set()
                total.update(compare(args.binary, db, path, rows, inventory(db), pending))
                if label == "scalar":
                    controls(args.binary, db, path)
                    shadowing(args.binary, db, path)
                    ownership(args.binary, db, path)
    require(total == {"invalid": 237, "valid": 84, "conditional": 14}, total)
    print("Routine property projections", total)


if __name__ == "__main__":
    main()
