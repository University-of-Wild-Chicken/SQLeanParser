#!/usr/bin/env python3
"""Check required ALTER relation names outside ALTER TABLE against PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory


from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_production_pairs_cli import probes
from check_vendored_postgresql_cli import collect


PREFIX = re.compile(r"alter\s+(?:index|foreign\s+table|(?:materialized\s+)?view|sequence)\b", re.I)
GUARD = re.compile(PREFIX.pattern + r"\s+if\s+exists\b", re.I)
SOURCE = "077217238f112d41820a0720c95beedc814cb6813afcff616bd1509c2014aef2"
RENDERED = "04fc5624f0fac12f26faf949bcbb74fc9233c93e658f24a9f45b3668ee97b905"
NATIVE = "08e8b2d10274d6886c723df0dfe94038279a4b8014acf7ff708ea64fcfdfbf2c"
GENERATED = "d28f9723f80f557f9e81ae6324222f53382e998a22d9660e78d8bc8ddcda0856"
# Reviewed single-relation actions and settings. Tablespace-wide moves,
# sequence definitions, object renames and independent failures stay separate.
RANGES = [(1, 53), (58, 58), (67, 72), (93, 97), (113, 119), (121, 130), (135, 172), (174, 174),
          (178, 199), (203, 212), (214, 222), (224, 247), (249, 259), (280, 281), (283, 293), (297, 308)]
PAIR_IDS = [231, 235, 236, 238, 240, 244, 702, 708, 710, 714, 718, 724, 725]
EMPTY = {"tables": []}


def corpus():
    commit, _, sources, _ = collect()
    queries = [s for s in sources if PREFIX.match(s)]
    require(commit == COMMIT and len(queries) == 310, "changed relation corpus")
    require(queries.pop(93) == "ALTER INDEX attmp_idx ALTER COLUMN 0 SET STATISTICS 1000;",
            "changed raw rejection")
    require(digest(queries) == SOURCE, "unreviewed alteration source")
    return [(i, queries[i]) for a, b in RANGES for i in range(a, b + 1)]


def changed():
    return {q: (("valid", None) if GUARD.match(q) else ("invalid", "alter.missing_relation"))
            for _, q in corpus()}


def lookup(row, guarded, name=None):
    proof = row["staticContract"]
    require(proof["resolution"] == "closed-relations" and proof["stage"] == "catalog-check" and
            proof["status"] == row["status"] and not proof["obligations"] and proof["actions"] and
            proof["conditions"] == row["externalConditions"] and proof["conditions"] and
            "missingTable" not in proof and
            not {"outputRelationSettings", "outputRelationAlterState", "outputCatalog"} & row.keys(), row)
    target = proof["missingRelation"]
    require(target and (name is None or target == name), row)
    if proof["kind"] == "relation-alter-prerequisites":
        require(proof["relationKind"] != "table" and proof["target"][-1] == target and
                proof["guarded"] == guarded, row)
    else:
        require(proof["kind"] == "relation-setting-prerequisites" and proof["name"] == target and
                proof["ifExists"] == guarded, row)
    if guarded:
        require(row["status"] == "valid" and row["skipped"] and row["catalogUnchanged"] and
                code(row) is None and "refutation" not in row, row)
    else:
        require(row["status"] == "invalid" and code(row) == "alter.missing_relation" and
                row["refutation"] == "closed-alter-target" and "skipped" not in row, row)


def pending(row):
    require(row["status"] == "unsupported" and code(row) in {"relation_settings.catalog", "relation_alter.catalog"}
            and "skipped" not in row and "refutation" not in row, row)


def observe(db, sql):
    import psycopg
    require(db.autocommit and PREFIX.match(sql) and ";" not in sql.removesuffix(";"), sql)
    try:
        db.execute(sql, prepare=False)
    except psycopg.Error as exc:
        return exc.sqlstate
    return "00000"


def replay(args, db, path, inputs, generated=False):
    queries = [q for _, q in inputs]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    pairs = [(i, q, f) for (i, q), f in zip(inputs, forms, strict=True)]
    if not generated:
        require(len(pairs) == 222 and digest(pairs) == RENDERED, "changed ALTER pairs")
    states = []
    for (i, sql, rendered), row in zip(pairs, rows, strict=True):
        guarded = bool(GUARD.match(sql))
        if args.baseline:
            pending(row)
        else:
            lookup(row, guarded, "witness_1" if generated else None)
        state = observe(db, sql)
        require(state == observe(db, rendered) and (state == "00000") == guarded, (i, sql, state))
        states.append(state)
    if generated:
        require(Counter(states) == {"42P01": 2, "00000": 11}, states)
    else:
        require(digest(states) == NATIVE and Counter(states) ==
                {"42P01": 193, "3F000": 7, "00000": 22}, Counter(states))
    direct(args.binary, path, pairs, rows)
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries) == (forms, rows),
            "empty variable list drift")
    return Counter(states)


def controls(args, db, path):
    forms = ["ALTER INDEX t SET (fillfactor=80)", "ALTER VIEW t RESET (security_barrier)",
             "ALTER FOREIGN TABLE IF EXISTS t ADD COLUMN a int", "ALTER MATERIALIZED VIEW t SET (fillfactor=80)",
             "ALTER SEQUENCE t SET LOGGED"]
    _, rows = paired(args.binary, path, EMPTY, forms)
    for q, row in zip(forms, rows, strict=True):
        guarded = bool(GUARD.match(q))
        if args.baseline:
            pending(row)
        else:
            lookup(row, guarded, "t")
        require(observe(db, q) == ("00000" if guarded else "42P01"), q)
    table = {"name": "t", "columns": [{"name": "k", "type": "int"}]}
    for env in ({"tables": [table]}, dict(EMPTY, unregistered=True),
                {"tables": [dict(table, name="v", primaryKey=["k"], namedKeys={"t": ["k"]})]}):
        _, rows = paired(args.binary, path, env, forms)
        for row in rows:
            pending(row)
    outside = [
        "ALTER INDEX pg_type_oid_index SET (fillfactor=80)",
        "ALTER INDEX pg_catalog.pg_class_oid_index SET (fillfactor=80)",
        "ALTER VIEW IF EXISTS restricted.v RESET (security_barrier)",
        "ALTER FOREIGN TABLE IF EXISTS private.ft ADD COLUMN a int",
        "ALTER MATERIALIZED VIEW ALL IN TABLESPACE ts SET TABLESPACE pg_default"]
    _, rows = paired(args.binary, path, EMPTY, outside)
    if not args.baseline:
        from check_maintenance_lookup_cli import previous
        from check_stock_relation_analysis_cli import stock_controls
        rows[:4] = stock_controls(args.binary, db, outside[:4], rows[:4], [
            ("protected-index", "42501"), ("protected-index", "42501"),
            ("missing-schema", "00000"), ("missing-schema", "00000")])
        require(rows[-1]["status"] == "invalid" and code(rows[-1]) == "postgresql.42704" and
                rows[-1]["maintenanceLookup"]["kind"] == "tablespace", rows[-1])
        rows[-1] = previous(rows[-1])
    for row in rows:
        pending(row)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--baseline", action="store_true")
    ap.add_argument("--local-bin", type=Path, required=True)
    args = ap.parse_args()
    cases = probes() + probes(True)
    generated = [(i, cases[i]["sql"]) for i in PAIR_IDS]
    require(digest(generated) == GENERATED, "changed generated relation inputs")
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "snapshot.json"
        controls(args, db, path)
        small = replay(args, db, path, generated, True)
        source = replay(args, db, path, corpus())
    print("PostgreSQL 16.15 ALTER relation targets", source, "generated", small)


if __name__ == "__main__":
    main()
