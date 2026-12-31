#!/usr/bin/env python3
"""Check required CTAS sources and refresh targets with PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

import check_materialization_transitions_cli as transitions
from check_assurance_cli import EXE
from check_copy_targets_cli import missing as missing_copy, pending as pending_copy
from check_definition_prerequisites_cli import code, direct, paired
from check_destination_prerequisites_cli import REFRESH, probes
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_vendored_postgresql_cli import collect

EMPTY = {"tables": []}
MISSING = "destination.missing_relation"
COHORT = re.compile(
    r"^\s*(?:EXPLAIN\s+\([^;]*?\)\s+)?(?:"
    r"CREATE\s+(?:(?:TEMP(?:ORARY)?|UNLOGGED)\s+)?(?:TABLE|MATERIALIZED\s+VIEW)\b"
    r"(?![^;]*\bGENERATED\b)[^;]*?\bAS\s+\(*\s*(?:SELECT|TABLE|VALUES|WITH)\b|"
    r"REFRESH\s+MATERIALIZED\s+VIEW\b)|^\s*EXPLAIN\s+\([^;]*?\)\s+SELECT\b[^;]*?\bINTO\b", re.I)
# Pinned positions in the sorted source corpus. A separate digest checks
# the reported lookup paths, including explicitly qualified references.
SPAN = [
    (2, 7), (10, 10), (12, 13), (21, 23), (25, 27), (29, 43), (47, 52), (63, 68),
    (78, 78), (83, 83), (86, 86), (91, 92), (95, 98), (107, 108), (111, 112),
    (116, 117), (122, 123), (131, 135), (138, 140), (142, 149), (171, 203),
    (207, 207), (210, 218), (221, 221), (223, 224), (226, 226), (229, 229), (238, 238), (240, 248),
]
NEW = {i for a, b in SPAN for i in range(a, b + 1)}
# The historical printer lowered comma FROM lists to parenthesized CROSS
# JOINs. The current printer preserves the commas at 94, 110, 130, 211, 215.
BASELINE_FORMS = "fb57761d83cda03269eafe9dcef17659cc28ab3ebd408f22f150af8fa48b2143"
UPSTREAM = (
    "b02491b6a138a66d3f4b746956d64cd7527351488879168fe242b29f81bb30ba",
    "c7c3dce134909a83961ae2adb2a60b58010bfc7fa774552b09718f1e9be67b31",
)
GENERATED = (
    "071ca670e8216dd5c689d4c0cd1fe8a11f7f6fb6593e78ee1f9ad250ce046766",
    "fd8efcfd1b05568d8df30b9deaebdeea0bb9e9e0eb2d09d01893b9b7cf17082a",
)


def corpus():
    commit, _, sources, _ = collect()
    texts = sorted(q for q in sources if COHORT.match(q))
    require(commit == COMMIT and len(texts) == 249 and len(NEW) == 133 and
            digest(texts) == "b68b41402edbc84486137cf904c6220e3b199c3e2e88f20a9952c878c15c13f4",
            "unreviewed destination statements")
    return texts


def changed():
    return {q: ("invalid", MISSING) for i, q in enumerate(corpus()) if i in NEW}


def missing(row):
    proof = row["staticContract"]
    require(row["status"] == proof["status"] == "invalid" and row["evidence"] == "none"
            and row["refutation"] == "closed-destination-relation" and code(row) == proof["obstruction"] == MISSING
            and proof["kind"] == "destination-prerequisites" and proof["stage"] == "catalog-check"
            and proof["resolution"] == "closed-relations" and proof["obligations"] == []
            and proof["conditions"] == row["externalConditions"] and proof["conditions"]
            and not any(k.startswith("output") for k in row), row)
    if proof["operation"] == "refresh":
        require(proof["missingRelation"] == proof["target"] and proof["mode"] == "create", row)
    return proof["missingRelation"]


def pending(row):
    proof = row["staticContract"]
    require(row["status"] == proof["status"] == "unsupported" and proof["resolution"] == "registration"
            and proof["kind"] == "destination-prerequisites" and proof["obligations"]
            and "refutation" not in row and "missingRelation" not in proof, row)


def observe(db, text, created_kind=None):
    try:
        with db.transaction(force_rollback=True):
            if text.startswith("COPY "):
                with db.cursor().copy(text) as stream:
                    require(list(stream) == [], text)
            else:
                db.execute(text, prepare=True)
                if created_kind:
                    stored = db.execute("""
                        SELECT c.relkind, c.relpersistence, c.relispopulated, a.attname,
                               upper(format_type(a.atttypid, a.atttypmod)), NOT a.attnotnull, a.attcollation
                        FROM pg_class c JOIN pg_attribute a ON a.attrelid = c.oid
                        WHERE c.oid = 'public.d'::regclass AND a.attnum > 0 AND NOT a.attisdropped
                        ORDER BY a.attnum""").fetchall()
                    require(stored == [(created_kind, "p", True, "i", "INTEGER", True, 0)], (text, stored))
    except psycopg.Error as exc:
        return exc.sqlstate
    return "00000"


def replay(args, path, db, generated=False):
    if generated:
        inputs = probes()
        entries = [(i, inputs[i]["sql"]) for i in REFRESH]
        stamps = GENERATED
    else:
        entries = list(enumerate(corpus()))
        stamps = UPSTREAM
    queries = [q for _, q in entries]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    expected_forms = BASELINE_FORMS if args.baseline and not generated else stamps[0]
    require(digest(forms) == expected_forms, "changed destination rendering")
    if args.baseline:
        require(digest(rows) == stamps[1], "changed destination baseline")
    require((forms, rows) == paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries),
            "adding empty raw variables changed a destination judgment")
    if not args.baseline:
        from check_schema_materialization_cli import restore_subset
        rows = restore_subset(entries, rows, generated, 0 if generated else 24)
    retained, paths, states, pairs, replies = [], [], Counter(), [], []
    decided = {} if generated or args.baseline else transitions.changed()
    for (i, sql), form, row in zip(entries, forms, rows, strict=True):
        if not generated and i not in NEW:
            if sql in decided:
                status, error = decided[sql]
                require(row["status"] == status and code(row) == error, (i, row))
                row = transitions.confirm(row, error.removeprefix("postgresql.") if error else "00000")
            retained.append((i, row))
            continue
        if args.baseline:
            pending(row)
        else:
            lookup = missing(row)
            require(".".join(f'"{n}"' for n in lookup) in form, (i, form, lookup))
            if generated:
                require(lookup == ["witness_1"], (i, row))
            else:
                paths.append((i, lookup))
        pairs.append((i, sql, form))
        replies.append(row)
        expected = "3F000" if not generated and i in (185, 186, 201) else "42P01"
        require(observe(db, sql) == observe(db, form) == expected, (i, form, expected))
        states[expected] += 1
    direct(args.binary, path, pairs, replies)
    if generated:
        require(states == {"42P01": 4}, states)
    else:
        require(states == {"42P01": 130, "3F000": 3} and len(retained) == 116, states)
        require(digest(retained) == "adf9aad213da0d4c8c565369c76fea8f3e5e756621b236168424ec1be0df0fac",
                "other query-destination results changed")
        if not args.baseline:
            require(digest(paths) == "f5a91f8d0a383580200e57c10a512a7e0130fbd65e9513aa8b444bc27df4f063",
                    ("unexpected missing relation", paths))
    return states


DEPENDENT = [
    "CREATE TABLE d AS SELECT * FROM src",
    "CREATE TABLE d USING heap AS SELECT * FROM src WITH NO DATA",
    "CREATE MATERIALIZED VIEW d AS SELECT * FROM public.src",
    "CREATE TABLE IF NOT EXISTS d AS SELECT * FROM src",
    "CREATE MATERIALIZED VIEW IF NOT EXISTS d AS SELECT * FROM src",
    "EXPLAIN CREATE TABLE d AS SELECT * FROM src",
    "EXPLAIN ANALYZE CREATE TABLE d AS SELECT * FROM src",
    "EXPLAIN ANALYZE SELECT i INTO d FROM src",
    "EXPLAIN SELECT i INTO d FROM src",
    "CREATE TABLE d AS SELECT * FROM (SELECT * FROM src) s",
    "CREATE TABLE d AS SELECT * FROM ONLY src",
    "CREATE TABLE d AS SELECT * FROM t JOIN src USING (i)",
    "CREATE TABLE d AS SELECT * FROM t CROSS JOIN LATERAL (SELECT i AS j FROM src) u",
    "CREATE TABLE d AS SELECT src.i FROM src CROSS JOIN generate_series(1, 3) g",
    "CREATE TABLE d AS SELECT x.i FROM t CROSS JOIN (SELECT i FROM src) x",
    "CREATE TABLE d AS SELECT i FROM src *",
    "CREATE TABLE d AS SELECT 1 AS i UNION ALL SELECT i FROM src",
    "REFRESH MATERIALIZED VIEW src",
    "COPY (SELECT u.i FROM t CROSS JOIN (SELECT i FROM src) u) TO STDOUT",
]


# Only the two unguarded, direct projections on the present source now
# establish a destination descriptor. The other dependencies stay pinned.
CREATED = {DEPENDENT[0]: "r", DEPENDENT[2]: "m"}


def created(row, kind):
    column = dict(name="i", type="INTEGER", nullable=True, primaryKey=False, unique=False)
    relation = dict(name="d", schema="public", exposeUnqualified=True, columns=[column],
                    primaryKey=[], uniqueKeys=[], namedKeys={}, columnCollations=[])
    require(row["profile"] == "sqlean-pg16-supplied-table-as-v0.1" and row["status"] == "valid"
            and row["evidence"] == "declarative-derivation" and row["externalConditions"]
            and row["outputColumns"] == row["outputCollations"] == [] and row["catalogUnchanged"] is False
            and row["createdRelation"] == relation and row["relationKind"] == kind
            and row["relationPersistence"] == "p" and row["withData"] is True
            and "outputMaterializationState" not in row and "diagnostic" not in row, row)
    ns = row["outputTableNamespace"]
    names = [["public", n] for n in ("t", "src", "d")]
    types = names + [[schema, "_" + n] for schema, n in names]
    require(ns["creationSchema"] == "public" and sorted(ns["relations"]) == sorted(names)
            and sorted(ns["types"]) == sorted(types), ns)
    if kind == "m":
        require(row["materializedViewQuery"] == 'SELECT * FROM "public"."src"'
                and "outputCatalog" not in row, row)
    else:
        # These compact inputs omit nullable and keep their original default.
        # The newly stored table always has nullable columns.
        sources = [dict(relation, name=n, columns=[dict(column, nullable=False)]) for n in ("t", "src")]
        require("materializedViewQuery" not in row and row["outputCatalog"]["tables"] == sources + [relation], row)


def controls(args, path, db):
    def tables(*names):
        return dict(tables=[dict(name=n, schema="public", exposeUnqualified=True,
                                 columns=[dict(name="i", type="int")]) for n in names])

    def check(env, texts, state):
        forms, rows = paired(args.binary, path, env, texts)
        pairs = list(zip(range(len(texts)), texts, forms, strict=True))
        direct(args.binary, path, pairs, rows)
        for _, source, rendered in pairs:
            kind = CREATED.get(source) if state == "00000" and not args.baseline else None
            require(observe(db, source, kind) == observe(db, rendered, kind) == state, (source, rendered, state))
        return rows

    def dependencies(env, texts, present):
        rows = check(env, texts, "00000" if present else "42P01")
        for q, r in zip(texts, rows, strict=True):
            if q.startswith("COPY "):
                if args.baseline or present:
                    pending_copy(r)
                else:
                    missing_copy(r, ["src"])
            elif present and not args.baseline and q in CREATED:
                created(r, CREATED[q])
            elif args.baseline or present:
                pending(r)
            else:
                require(missing(r) == (["public", "src"] if "public.src" in q else ["src"]), r)

    db.execute("CREATE TABLE t(i int)")
    dependencies(tables("t"), DEPENDENT, False)
    # The source is analyzed even when a guarded destination is occupied.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE d(i int)")
        dependencies(tables("t", "d"), [q for q in DEPENDENT if "IF NOT EXISTS" in q], False)
    db.execute("CREATE MATERIALIZED VIEW src AS SELECT 1 AS i")
    context = tables("t", "src")
    dependencies(context, DEPENDENT, True)
    for r in check(context, ["EXPLAIN REFRESH MATERIALIZED VIEW absent",
                             "EXPLAIN ANALYZE REFRESH MATERIALIZED VIEW absent"], "00000"):
        require(r["status"] == "valid", r)
    for r in check(context, ["CREATE TABLE d AS WITH tmp AS (SELECT 1 AS i) SELECT * FROM tmp",
                             "CREATE TABLE d AS SELECT * FROM pg_description"], "00000"):
        pending(r)
    pending(check(context, ["CREATE TABLE d AS SELECT * FROM pg_temp.src"], "42P01")[0])
    row, = check(context, ['CREATE TABLE d AS SELECT * FROM dst."Missing User"'], "42P01")
    if args.baseline:
        pending(row)
    else:
        require(missing(row) == ["dst", "Missing User"], row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        path = Path(root) / "schema.json"
        require(db.info.server_version == 160015, db.info.server_version)
        upstream = replay(args, path, db)
        generated = replay(args, path, db, generated=True)
        controls(args, path, db)
    print("PostgreSQL 16.15 destination dependencies", "prior" if args.baseline else "current",
          "upstream", upstream, "generated", generated, "46 controls")


if __name__ == "__main__":
    main()
