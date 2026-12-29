#!/usr/bin/env python3
"""Check PostgreSQL 16.15 CREATE TABLE without a physical storage inventory."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_create_population_cli import normalized
from check_definition_prerequisites_cli import code, digest, direct, paired
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_table_creation_prerequisites_cli import (
    REFUTED, SETUP, START, inventory, observe, review, rows,
)

# Each catalog is observed on a private server. Every row of the replay
# uses the same initial snapshot, regardless of earlier successful CREATEs.
CONTEXTS = {
    "vacant": [],
    "persistent": SETUP["pub"],
    "later": SETUP["simple"],
    "composite": SETUP["type"],
    "partitioned": SETUP["list"],
    "temporary": SETUP["temp"],
    "implicit": SETUP["implicit_temp"],
    "shadow": SETUP["pub"] + SETUP["temp"],
    "denied": SETUP["temp"] + SETUP["deny"],
    "temporary-only": SETUP["pub"] + ["CREATE ROLE reader NOLOGIN", "SET LOCAL ROLE reader"],
    "namespace-only": SETUP["pub"] + SETUP["deny"],
}

CONTROLS = [
    "CREATE TEMP TABLE fresh (i int, t text, b boolean)",
    "CREATE UNLOGGED TABLE fresh (dt date, n bigint)",
    "CREATE TEMP TABLE fresh (i int) WITHOUT OIDS",
    "CREATE TEMP TABLE witness_1 ()",
    "CREATE TEMP TABLE IF NOT EXISTS witness_1 OF missing",
    "CREATE TEMP TABLE witness_1 OF missing",
    "CREATE TEMP TABLE fresh OF missing ON COMMIT DROP",
    "CREATE TEMP TABLE fresh PARTITION OF witness_1 DEFAULT",
    "CREATE UNLOGGED TABLE IF NOT EXISTS witness_1 ()",
]
REVIEWED = "3a6887629639c4d9e0362a349fba3bace0d796a74b0eec6858138550baf3dc16"
INITIAL_OUTCOMES = "fc1951da99f47442efc618a3caacbd1dbd51657220d9436b199483f8ed9285f4"
OUTCOMES = "be3588a291ed3df14f04a04d33e1ac3493213afa5a35bb88ed04e05c28790e9a"


def snapshot(db, label):
    state = inventory(db, False)
    st = state.pop("tableStorage")
    if label != "namespace-only":
        state["viewDefinitions"] = dict(temporarySchema=st["tempSchema"],
                                        canCreateTemporary=st["tempPrivilege"], views=[])
    return state


def sorted_namespace(ns):
    return {key: sorted(value) if key in ("relations", "types") else value for key, value in ns.items()}


def compare(record, before, actual, case):
    state, after, _ = actual
    if record["status"] == "unsupported":
        require(code(record) == "ddl.column_definition" and "outputCatalog" not in record, (case, record))
        return "deferred"
    if record.get("refutation") == "table-registration":
        require(record["status"] == "invalid" and state != "00000" and "outputCatalog" not in record
                and code(record) in {"ddl.declaration", "ddl.occupied", "ddl.permanent_commit", "ddl.repeated_column"},
                (case, state, code(record)))
        return code(record)
    if state != "00000":
        require(record["status"] == "invalid" and code(record) == "postgresql." + state
                and "outputCatalog" not in record, (case, state, code(record)))
        return state if record.get("refutation") == "table-creation-lookup" else "prior"
    require(record["status"] == "valid", (case, code(record)))
    heaps, ns = after
    unchanged = before["tableNamespace"] == ns
    output = record["outputCatalog"]
    require(record["catalogUnchanged"] == unchanged and "tableStorage" not in output
            and sorted_namespace(output["tableNamespace"]) == sorted_namespace(ns), (case, "namespace"))
    expected = {tuple(r["id"]): r for r in heaps}
    tables = {(t["schema"], t["name"]): t for t in output["tables"]}
    require(tables.keys() == expected.keys(), (case, tables.keys(), expected.keys()))
    for key, table in tables.items():
        first = next(n for n in ns["searchPath"] if [n, key[1]] in ns["relations"])
        actual_columns = [[c["name"], normalized(c["type"]), c["nullable"]] for c in table["columns"]]
        require(table["exposeUnqualified"] == (first == key[0])
                and actual_columns == expected[key]["columns"], (case, key, table))
    if unchanged and not record.get("skipped"):
        return "prior"
    require(("viewDefinitions" in output) == ("viewDefinitions" in before)
            and output.get("viewDefinitions") == before.get("viewDefinitions"), (case, "session identity"))
    if unchanged:
        return "skipped"
    added, = expected.keys() - {(t["schema"], t["name"]) for t in before["tables"]}
    require(record["createdSchema"] == added[0] and record["createdPersistence"] == expected[added]["persistence"],
            (case, added))
    return "created"


def guard_inputs(binary, path, state):
    statement = "CREATE TEMP TABLE fresh ()"
    for edit in [
        lambda d: d.pop("viewDefinitions"),
        lambda d: d["viewDefinitions"].update(temporarySchema="pg_temp"),
        lambda d: d["viewDefinitions"].update(temporarySchema="pg_temp_999999"),
        lambda d: d["viewDefinitions"].update(canCreateTemporary=False),
        lambda d: d["viewDefinitions"].update(unrecognized=True),
        lambda d: d["tableNamespace"]["searchPath"].remove("pg_catalog"),
        lambda d: d.update(rawModeVariables=["x"]),
        lambda d: d.update(unknown=True),
    ]:
        altered = deepcopy(state)
        edit(altered)
        _, (r,) = paired(binary, path, altered, [statement])
        require(r["status"] == "unsupported" and "outputCatalog" not in r, ("incomplete placement", r))
    _, reports = paired(binary, path, state, [
        "CREATE TEMP TABLE fresh (x int PRIMARY KEY)",
        "CREATE TEMP TABLE fresh (x int DEFAULT 4)",
        "CREATE TEMP TABLE fresh (x text) TABLESPACE omitted",
        "CREATE TEMP TABLE fresh () USING omitted",
        "CREATE TEMP TABLE fresh () WITH (fillfactor=80)",
        "CREATE TEMP TABLE fresh (x int, x int)",
        "CREATE TEMP TABLE fresh OF missing_schema.foo",
    ])
    for r in reports:
        require(r["status"] == "unsupported" and "outputCatalog" not in r, ("storage facts required", r))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True, type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve()
    outcomes = []
    ids = set()
    counts = Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        all_cases, _ = review(binary, path)
        cases = [c for c in all_cases if c[0] not in REFUTED]
        forms, _ = paired(binary, path, {"tables": []}, CONTROLS)
        controls = list(zip(range(len(CONTROLS)), CONTROLS, forms, strict=True))
        require(len(cases) == 116 and digest(controls) == REVIEWED, ("changed controls", digest(controls)))
        temporary = None
        for label, setup in CONTEXTS.items():
            with db.transaction(force_rollback=True):
                for sql in START + setup:
                    db.execute(sql)
                before = snapshot(db, label)
                reports = rows(binary, path, before, cases)
                for item, record in zip(cases, reports, strict=True):
                    i, sql, form = item
                    actual = observe(db, sql)
                    require(actual == observe(db, form), ("native reparse", label, i))
                    result = compare(record, before, actual, (label, i))
                    outcomes.append([label, i, actual[0], result])
                    counts[result] += 1
                    if result not in ("prior", "deferred"):
                        ids.add(i)
                if label in ("vacant", "temporary", "denied"):
                    results = rows(binary, path, before, controls)
                    direct(binary, path, controls, results)
                    for item, record in zip(controls, results, strict=True):
                        i, sql, form = item
                        actual = observe(db, sql)
                        require(actual == observe(db, form), ("control reparse", label, sql))
                        result = compare(record, before, actual, (label, sql))
                        if label == "temporary" and i == 7:
                            temporary = before
                            require(result == "deferred" and actual[0] == "42P17", (label, sql, result))
                        else:
                            require(result not in ("prior", "deferred"), (label, sql, result))
                if label == "vacant":
                    guard_inputs(binary, path, before)
                require(snapshot(db, label) == before, ("catalog drift", label))
        # Same visible columns, names and privileges. A partitioned
        # temporary parent admits a child where the plain parent failed.
        with db.transaction(force_rollback=True):
            for sql in START + SETUP["tempP"]:
                db.execute(sql)
            require(snapshot(db, "tempP") == temporary, "different partial catalog")
            for sql in controls[7][1:]:
                require(observe(db, sql)[0] == "00000", ("partitioned parent", sql))
    # Registration may only refine a previously deferred cell.
    initial = [[label, i, state, "deferred" if verdict.startswith("ddl.") else verdict]
               for label, i, state, verdict in outcomes]
    require(digest(initial) == INITIAL_OUTCOMES, ("changed earlier decision", digest(initial)))
    require(len(ids) == 116 and digest(outcomes) == OUTCOMES, (len(ids), digest(outcomes), counts))
    print("PostgreSQL 16.15 CREATE TABLE with partial placement facts", len(ids), len(outcomes), counts)


if __name__ == "__main__":
    main()
