#!/usr/bin/env python3
"""Check conditional CTAS, materialized views and their executing EXPLAIN statements on PG 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus

# The source and canonical spellings must match these pins before any
# replay against the private server. Each trial rolls back its own DDL.
INDICES = [
    28224, 6048, 5546, 5547, 5548, 5549, 4090, 4091, 6346, 26870, 6741, 5423, 5955, 4080, 5666,
    27309, 27641, 27227, 27226, 7003, 6642, 6641, 6640, 5295, 5206, 5923, 6785, 27501, 6816, 28199,
    27299, 28349, 27659, 27658, 6108, 6109, 4099, 4095, 26869, 26868, 6113, 6110, 4079, 4089, 10548,
    4088, 10547, 4087, 4086, 4072, 4085, 4071, 10546, 10544, 10545, 10543, 4115, 5302, 6892, 6893,
    4117, 4116, 5572, 5468, 6855, 6769, 5609, 5610, 5611, 5612, 6722, 10557, 6720, 10555, 5539,
    5538, 5208, 5537, 5207, 10554, 10551, 10553, 10550, 6432, 8269, 6967, 7052, 6811, 7242, 6083, 7085,
]
PAIRS = "b0fd959bb4471b4b6bf9994861766f183a77bce26c9946c8998c2ef6d2072ebb"
TREES = "8626fa9a08456251f2547437bee59565c790297d98f4be0e8d76b59286dfba95"
LIST_PAIRS = "ba070312633f367f6a0e580710b3811969ecdbf4f7444602d3796c77cc45cd2e"
LIST_TREES = "f0a89b5f160b90909af39a8c09eba5a96c97df260bafe61e07ed480a60545f68"
PRIOR = "7f42dc4064c6b92c9503f163874312f6bb3ddbc63ea74fa8df925d61117454fa"
NATIVE = "3fac2f64f739fa0c113512a1d7d29566f1c879e495767448c90a010fbaa80ff3"
PROFILE = "sqlean-pg16-materialization-transitions-v0.1"
ERRORS = {
    "42704": {28224, 7003, 6892, 6893, 7085},
    "42883": {5955, 6110, 4079, 4117},
    "22012": {26869, 4086, 4072, 10546, 10544, 10545, 10543, 5538, 5208, 10554, 10551, 10553, 10550},
}
SLOT = 5423
CATALOG_SOURCES = {5295, 5206, 6432, 6816}


def previous(row):
    spec = row["staticContract"]
    name = "explain" if spec["mode"] == "analyze" else "materialization"
    return dict(assurance="declarative", diagnostic=dict(code="materialization.catalog",
                message="Supply the effective relation, type, storage and index inventory"),
                evidence="none", profile=f"sqlean-pg16-{name}-v0.1", staticContract=spec, status="unsupported")


def confirm(row, state):
    """Verify the new action before comparing a previous compact snapshot."""
    action = row["materializationAction"]
    spec = row["staticContract"]
    good = state == "00000"
    require(row["profile"] == PROFILE and row["externalConditions"] and
            row["status"] == ("valid" if good else "invalid") and
            code(row) == (None if good else "postgresql." + state), (state, row))
    ns, name = (["public"] + spec["target"])[-2:]
    require(action["kind"] == "query-destination" and action["ifNotExists"] == spec["guarded"] and
            action["withData"] == spec["withData"] and action["explainAnalyze"] == (spec["mode"] == "analyze") and
            action["schema"] == ns and action["name"] == name and
            action["relationsAdded"] == ([[ns, name]] if good else []) and
            action["typesAdded"] == ([[ns, name], [ns, "_" + name]] if good else []), action)
    if good:
        reg = action["registration"]
        require(reg["schema"] == ns and reg["name"] == name and reg["arrayType"] == "_" + name and
                reg["kind"] == ("r" if spec["operation"] == "create-table" else "m") and
                reg["populated"] == (reg["kind"] == "r" or spec["withData"]) and
                [f["name"] for f in reg["columns"]][:len(spec["aliases"])] == spec["aliases"] and
                row["catalogUnchanged"] is False, row)
    else:
        require(action["registration"] is None and action["rowCount"] is None, row)
    return previous(row)


EMPTY_PROJECTIONS = {56, 67, 290, 301, 1997, 1998, 1999, 2007, 2008, 2009,
                     2020, 2021, 2022, 2024, 2025, 2026}


def empty_projection(row):
    prior = confirm(row, "00000")
    action = row["materializationAction"]
    reg = action["registration"]
    count = 1 if action["withData"] else (0 if reg["kind"] == "r" else None)
    require(reg["columns"] == [] and action["rowCount"] == count, action)
    return prior


def expected(index):
    return next((state for state, ids in ERRORS.items() if index in ids), "00000")


def changed():
    texts = corpus()
    return {texts[i]: ("valid", None) if expected(i) == "00000" else
            ("invalid", "postgresql." + expected(i)) for i in INDICES}


def inspect(db, schema, name, index):
    from psycopg import sql
    # Both links of the automatically created row type and array are
    # checked, including the array element and namespace identities.
    row = db.execute("""
        SELECT c.oid, n.nspname, c.relname, c.relkind, pg_get_userbyid(c.relowner), c.relpersistence,
               c.relispopulated, c.reltablespace, am.amname, a.typname
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
        JOIN pg_am am ON am.oid=c.relam
        JOIN pg_type t ON t.oid=c.reltype AND t.typrelid=c.oid AND t.typnamespace=n.oid AND t.typname=c.relname
        JOIN pg_type a ON a.oid=t.typarray AND a.typnamespace=n.oid AND a.typelem=t.oid
        WHERE n.nspname=%s AND c.relname=%s""", (schema, name)).fetchone()
    require(row is not None, ("missing destination", schema, name))
    oid, ns, rel, kind, owner, persistence, populated, space, method, array = row
    columns = [dict(name=c, typeSchema=n, sqlType=t, modifier=m, collation=x) for c, n, t, m, x in db.execute("""
        SELECT a.attname, n.nspname, t.typname, a.atttypmod, x.collname
        FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid JOIN pg_namespace n ON n.oid=t.typnamespace
        LEFT JOIN pg_collation x ON x.oid=a.attcollation
        WHERE a.attrelid=%s AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum""", (oid,))]
    count = None
    if populated and index != SLOT and index not in CATALOG_SOURCES:
        count = db.execute(sql.SQL("SELECT count(*) FROM {}.{}").format(
            sql.Identifier(schema), sql.Identifier(name))).fetchone()[0]
    return dict(state="00000", rowCount=count, registration=dict(schema=ns, name=rel, kind=kind,
                owner=owner, persistence=persistence, populated=populated, tablespace=space,
                accessMethod=method, arrayType=array, columns=columns))


def observe(db, text, spec, index, create_schema=True):
    import psycopg
    from psycopg import sql
    ns, name = (["public"] + spec["target"])[-2:]
    with db.transaction(force_rollback=True):
        if create_schema and ns != "public":
            db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(ns)))
        if index == SLOT:
            # Plan the original, then materialize just the descriptor.
            # No read or advance of any logical replication slot.
            db.execute("EXPLAIN (COSTS OFF) " + text)
            text = re.sub(r"(?: WITH DATA)?;$", "", text.rstrip()) + " WITH NO DATA"
        try:
            db.execute(text)
        except psycopg.Error as exc:
            return dict(state=exc.sqlstate)
        return inspect(db, ns, name, index)


def observations(db, pairs, rows):
    out = []
    for (i, source, form), row in zip(pairs, rows, strict=True):
        spec = row["staticContract"]

        def run(text):
            current = observe(db, text, spec, i)
            if len(spec["target"]) == 2:
                current["absentSchema"] = observe(db, text, spec, i, False)["state"]
            return current

        a, b = run(source), run(form)
        require(a == b, (i, a, b))
        out.append(a)
    return out


def compare(row, observed):
    confirm(row, observed["state"])
    spec = row["staticContract"]
    action = row["materializationAction"]
    require(action["registration"] == observed.get("registration"), (action, observed))
    if action["rowCount"] is not None:
        require(action["rowCount"] == observed["rowCount"], (action, observed))
    if observed["state"] == "00000":
        require([c["name"] for c in row["outputColumns"]] == (
            ["QUERY PLAN"] if spec["mode"] == "analyze" else []), row)


CONTROLS = [
    ("CREATE MATERIALIZED VIEW v AS SELECT 4 / 0 AS bad WITH NO DATA", "00000"),
    ("CREATE MATERIALIZED VIEW v AS SELECT 4 / 0 AS bad", "22012"),
    ("CREATE TABLE IF NOT EXISTS existing AS SELECT 4 / 0", "22012"),
    ("CREATE TABLE q (a) AS VALUES (1,2), (3,4)", "00000"),
    ("CREATE TABLE q AS SELECT 1 AS x, 2 AS x", "42701"),
    ("CREATE TABLE q AS SELECT 5 + 7 AS x", "00000"),
    ("CREATE TABLE app.q (c) AS SELECT generate_series(1,3)", "00000"),
    ("CREATE MATERIALIZED VIEW app.z AS SELECT generate_series(9,4)", "00000"),
    ("CREATE TABLE q AS SELECT pg_missing_fn() AS x", "42883"),
    ("EXPLAIN (ANALYZE) CREATE MATERIALIZED VIEW mv AS SELECT 1/0 AS x WITH NO DATA", "22012"),
    ("CREATE MATERIALIZED VIEW app.xx AS SELECT generate_series(1,3) AS k WITH NO DATA", "00000"),
    ("CREATE TABLE app.z AS VALUES (2),(3)", "00000"),
]


def controls(args, path, db):
    texts = [q for q, _ in CONTROLS]
    forms, rows = paired(args.binary, path, EMPTY, texts)
    for spelling in [texts, forms]:
        for text, (_, state), row in zip(spelling, CONTROLS, rows, strict=True):
            actual = observe(db, text, row["staticContract"], -1)
            require(actual["state"] == state, (text, actual))
            if not args.baseline:
                compare(row, actual)
        # A guarded, occupied target bypasses the constant-folding error.
        with db.transaction(force_rollback=True):
            db.execute("CREATE TABLE existing (keep integer)")
            db.execute(spelling[2])
            require(db.execute("SELECT * FROM existing").description[0].name == "keep", spelling[2])
    if args.baseline:
        return
    for extra in [dict(rawModeVariables=["x"]), dict(extra=True), dict(tables=[dict(name="x", columns=[])])]:
        other = paired(args.binary, path, {**EMPTY, **extra}, texts)[1]
        require(not any("materializationAction" in r for r in other), other)
    deferred = ["CREATE TABLE q AS SELECT 7 AS x WHERE false",
                "CREATE TABLE app.zz AS SELECT generate_series(1,20,5)",
                "EXPLAIN CREATE TABLE target AS SELECT 1"]
    other = paired(args.binary, path, EMPTY, deferred)[1]
    require(all("materializationAction" not in r for r in other), other)
    richer = paired(args.binary, path, dict(EMPTY, rawModeVariables=["x"]), deferred[:2])[1]
    for text, row, prior, expected_state in zip(deferred[:2], other[:2], richer, ("00000", "3F000"), strict=True):
        require(prior["status"] == "unsupported" and prior["diagnostic"] == row["priorDiagnostic"] and
                prior["diagnostic"]["code"] == "materialization.catalog", (row, prior))
        actual = observe(db, text, row["staticContract"], -1, create_schema=False)
        require(actual["state"] == expected_state, (text, actual))
        if expected_state == "00000":
            field, = actual["registration"]["columns"]
            require(row["status"] == "valid" and row["catalogUnchanged"] is False and
                    row["destinationAnalysis"] == dict(rule="literal", creates=True, sqlstate=None,
                        sourceRows=0, destination=row["destinationDescriptor"]) and actual["rowCount"] == 0 and
                    row["destinationDescriptor"] == dict(schema="public", name="q", withData=True,
                        fields=[{k: v for k, v in field.items() if k != "typeSchema"}]), (row, actual))
        else:
            require(row["status"] == "invalid" and code(row) == "postgresql.3F000" and
                    row["standaloneDestination"] == dict(rule="namespace", scope="rejection", sqlstate="3F000"), row)
    from check_schema_materialization_cli import check_decision
    check_decision(other[2], "00000")
    require(other[2]["catalogUnchanged"] and other[2]["destinationCreation"]["state"] is None, other[2])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = sha256(args.binary.read_bytes()).hexdigest()
    texts = corpus()
    source = [texts[i] for i in INDICES]
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "context.json"
        docs = typed(args.binary, path, source, EMPTY)
        rows = [d["static"] for d in docs]
        pairs = [(i, q, d["canonical"]) for i, q, d in zip(INDICES, source, docs, strict=True)]
        spelling, trees = (PAIRS, TREES) if args.baseline else (LIST_PAIRS, LIST_TREES)
        require(len(set(source)) == 91 and digest(pairs) == spelling and digest([d["ast"] for d in docs]) == trees,
                "unreviewed query destination")
        require(digest(rows if args.baseline else [previous(row) for row in rows]) == PRIOR, "prior obligations")
        require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), source)[1] == rows, "raw context drift")
        path.write_text(json.dumps(EMPTY))
        direct(args.binary, path, pairs, rows)
        outcomes = observations(db, pairs, rows)
        require(digest(outcomes) == NATIVE, ("native destinations", digest(outcomes)))
        records = []
        for (i, q, form), row, actual in zip(pairs, rows, outcomes, strict=True):
            require(expected(i) == actual["state"], (i, actual))
            if not args.baseline:
                compare(row, actual)
            records.append(dict(index=i, sql=q, canonical=form, static=row, native=actual))
        controls(args, path, db)
    require(sha256(args.binary.read_bytes()).hexdigest() == binary, "parser changed")
    counts = Counter(r["status"] for r in rows)
    print("PostgreSQL 16.15 query destination checks", counts)
    if args.report_json:
        args.report_json.write_text(json.dumps(dict(baseline=args.baseline, parserSha256=binary, postgres=160015,
            counts=counts, nativeSha256=NATIVE, pairSha256=PAIRS, treeSha256=TREES, records=records),
            sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
