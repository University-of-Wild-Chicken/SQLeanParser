#!/usr/bin/env python3
"""Exercise grouped whole rows, lateral sources and row comparisons on PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import same_type
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import TIERS
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance
from check_supplied_aggregate_levels_cli import pg_check, roundtrips


INPUTS = "b3c25d7c6689c24cf6f29b7b36fafd92062f4ed1f647d938ad97cedee7b4b16d"
NATIVE = "2655d659eda439ad291c73edc4a2cdee6382eef7ffeb32df75c1eda342cd94e0"
SYNTAX = "1fd4cceb03df2337a8afcf5a73350c34380b28e30ea383fcc34d5cc76232e048"
PROFILE = "sqlean-pg16-supplied-row-aggregates-v0.1"
TABLES = {
    "events": [("bucket", "int", False), ("points", "bigint", True), ("label", "name", False)],
    "samples": [("event_id", "int", False), ("amount", "int", True), ("seq", "int", False)],
}
SCHEMA = dict(tables=[
    dict(name=table, columns=[dict(name=n, type=t, nullable=b) for n, t, b in fields])
    for table, fields in TABLES.items()
])
JOINS = ("INNER", "LEFT", "RIGHT", "FULL")


def cases():
    # Nullability is checked independently of Parse/Describe, which does not
    # include this metadata. A composite COUNT cannot itself become null
    # until its containing derived relation is on the nullable side of a join.
    for fn in ("variance", "var_pop", "var_samp", "stddev", "stddev_pop", "stddev_samp"):
        for cast in ("int4", "int8", "float8", "real", "numeric"):
            sql = (f"SELECT {fn}(amount::{cast}), sum(amount::int8), regr_count(amount::float8, seq::float8) "
                   "FROM (SELECT * FROM samples UNION ALL SELECT * FROM samples) data")
            yield "dispersion", sql, [True, True, False]
    for join in JOINS:
        nullable_left, nullable_right = join in ("RIGHT", "FULL"), join in ("LEFT", "FULL")
        for relation in (
            "samples", "(SELECT * FROM samples)", "(SELECT * FROM samples OFFSET 0)",
            "(SELECT event_id, CASE WHEN amount=1 THEN 1 ELSE amount END AS value FROM samples)",
        ):
            sql = (f"SELECT p.bucket, count(q.*) AS n FROM events p {join} JOIN {relation} q "
                   "ON p.bucket=q.event_id GROUP BY p.bucket ORDER BY 1")
            yield "wholeRow", sql, [nullable_left, False]
        sql = ("SELECT * FROM (SELECT label, count(points) AS n FROM events GROUP BY label ORDER BY label) a "
               f"{join} JOIN (VALUES (1),(2)) b(x) ON TRUE")
        yield "derived", sql, [nullable_left, nullable_left, nullable_right]
        for op in ("=", "<>"):
            sql = f"SELECT count(*) FROM events p {join} JOIN samples q ON p.ctid {op} q.ctid WHERE q.amount=0"
            yield "tid", sql, [False]
    for op in ("", "+2", "-2", "*2", "/2", "%2"):
        sql = ("SELECT * FROM samples a WHERE (a.event_id, a.seq) IN "
               f"(SELECT b.bucket, generate_series(1,20){op} n FROM events b GROUP BY b.bucket)")
        yield "membership", sql, [False, True, False]
    for join in ("INNER", "LEFT"):
        for fn in ("sum", "max", "min", "avg", "count"):
            sql = (f"SELECT p.bucket, {fn}(x) FROM events p {join} JOIN LATERAL "
                   "(SELECT p.bucket + q.amount AS x, q.event_id FROM samples q) s "
                   "ON p.bucket=s.event_id GROUP BY p.bucket ORDER BY p.bucket")
            yield "lateral", sql, [False, fn != "count"]
    for method in ("bernoulli", "system", "pg_catalog.bernoulli", "pg_catalog.system"):
        for source in (
            "(VALUES (0),(100)) v(pct)",
            "((VALUES (0)) v(pct) FULL JOIN (VALUES (100)) w(pct) USING (pct))",
            "events v(pct)",
        ):
            sql = (f"SELECT pct, count(amount) FROM {source}, LATERAL "
                   f"(SELECT * FROM samples TABLESAMPLE {method} (pct)) s GROUP BY pct ORDER BY pct")
            yield "sample", sql, [False, False]


JOIN_ALIAS = (" FROM events a LEFT JOIN (samples b JOIN events c ON c.bucket=0) combined "
              "ON a.bucket=combined.event_id")
BOUNDARY = [
    "SELECT count(hidden.*) FROM samples s",
    "SELECT count(samples.*) FROM samples s",
    "SELECT amount, count(s.*) FROM samples s GROUP BY event_id",
    "SELECT count(s.*) FROM samples s JOIN events s ON true",
    "SELECT count(s.*) FROM missing s",
    "SELECT count(s.*) FROM samples s ORDER BY 2",
    "SELECT count(*) FROM samples s JOIN events e ON s.ctid=e.missing",
    "SELECT count(*) FROM (SELECT * FROM samples) s JOIN events e ON s.ctid=e.ctid",
    "SELECT count(*) FROM samples s JOIN events e ON s.ctid=e.bucket",
    "SELECT variance(missing), regr_count(seq, seq) FROM samples",
    "SELECT variance(label) FROM events",
    "SELECT regr_count(label, bucket) FROM events",
    "SELECT count(amount) FROM events p, LATERAL (SELECT * FROM samples TABLESAMPLE system(label)) t",
    "SELECT count(amount) FROM events p, LATERAL (SELECT * FROM samples TABLESAMPLE bogus(bucket)) t",
    "SELECT count(amount) FROM events p, LATERAL (SELECT * FROM samples TABLESAMPLE system(ghost)) t",
    "SELECT sum(x) FROM events p LEFT JOIN (SELECT p.bucket+q.amount AS x FROM samples q) s ON true",
    "SELECT sum(x) FROM events p RIGHT JOIN LATERAL (SELECT p.bucket+q.amount AS x FROM samples q) s ON true",
    "SELECT sum(x) FROM events p LEFT JOIN LATERAL (SELECT p.bucket+p.amount AS x FROM samples p) s ON true",
    "SELECT * FROM samples WHERE (event_id,seq) IN (SELECT points, generate_series(1,20) FROM events GROUP BY bucket)",
    "SELECT * FROM samples WHERE (event_id,seq) IN (SELECT bucket FROM events GROUP BY bucket)",
    "SELECT a.bucket, count(combined)" + JOIN_ALIAS + " GROUP BY a.bucket ORDER BY 1",
    "SELECT combined, count(*)" + JOIN_ALIAS + " GROUP BY combined ORDER BY 1",
]


def programs():
    return [(SCHEMA, sql) for _, sql, _ in cases()] + [(SCHEMA, sql) for sql in BOUNDARY]


def setup(db):
    db.execute("SET search_path TO public")
    require(db.info.server_version == 160015 and db.execute("SELECT current_schemas(true)").fetchone()[0]
            == ["pg_catalog", "public"], "expected PostgreSQL 16.15 with pg_catalog before public")
    for table, fields in TABLES.items():
        columns = ", ".join(f"{n} {t}" + ("" if b else " NOT NULL") for n, t, b in fields)
        db.execute(f"CREATE TABLE {table} ({columns})")


def replay(binary, path, entry):
    sql, canonical, _, static = entry
    pair = None
    for spelling in (sql, canonical):
        docs = [assurance(binary, spelling, tier, path) for tier in ("contract", "checked")]
        require(docs[0] == static and (pair is None or docs == pair), ("round trip", sql, docs, static))
        pair = docs
    return pair


def verify(case, native, pair):
    kind, sql, nulls = case
    left, right = pair
    detail = (sql, native, left, right)
    if kind == "boundary":
        # A failed binding must never yield an aggregate certificate.
        # In particular the two aliased joins fail inside PostgreSQL, so
        # their observed XX000 is not a portable static rejection rule.
        require(native["status"] == "prepare_error" and left["status"] in ("invalid", "unsupported")
                and right["status"] in ("rejected", "unsupported")
                and all(d.get("profile") != PROFILE and d["evidence"] == "none"
                        and "outputColumns" not in d for d in pair), detail)
        if native["sqlstate"] == "XX000":
            require(left["status"] == "unsupported", detail)
        if left["status"] == "invalid":
            states = {"duplicate_relation_alias": "42712", "relation_binding": "42P01",
                      "column_binding": "42703", "relation_reference": "42P01"}
            code = left["diagnostic"]["code"]
            require(code == "postgresql." + native["sqlstate"] or states.get(code) == native["sqlstate"], detail)
        return
    require(native["status"] == "described" and not native["parameters"]
            and left["status"] == "valid" and right["status"] == "checked"
            and left["profile"] == PROFILE and left["catalogUnchanged"] and left["externalConditions"]
            and left["typePrecision"] == "exact" and right["typePrecision"] == "family"
            and left["evidence"] == "declarative-derivation" and right["evidence"] == "checker-acceptance"
            and {k: v for k, v in left.items() if k not in TIERS}
            == {k: v for k, v in right.items() if k not in TIERS}, detail)
    for col, (name, typ), nullable, coll in zip(left["outputColumns"], native["columns"], nulls,
                                                left["outputCollations"], strict=True):
        require(col["name"] == name and same_type(col["type"], typ) and col["nullable"] == nullable
                and coll == ("C" if typ == "name" else None), detail)


def catalog_controls(binary, path):
    sql = next(sql for key, sql, _ in cases() if key == "wholeRow")
    a, b = SCHEMA["tables"]
    controls = [([a], "relation_binding"), ([b], "relation_binding"), ([a, b, b], "invalid_environment"),
                ([a, dict(b, columns=b["columns"] * 2)], "invalid_environment"),
                ([a, dict(b, columns=b["columns"][1:])], "whole_row_function")]
    for tables, code in controls:
        path.write_text(json.dumps(dict(tables=tables)))
        left, right = [assurance(binary, sql, tier, path) for tier in ("contract", "checked")]
        require(left["diagnostic"]["code"] == code and left["status"] in ("invalid", "unsupported")
                and right["status"] == "rejected" and all(doc["evidence"] == "none"
                and doc.get("profile") != PROFILE for doc in (left, right)), (tables, left, right))
    return len(controls)


def run(args, root):
    matrix = list(cases()) + [("boundary", sql, []) for sql in BOUNDARY]
    sqls = [row[1] for row in matrix]
    require(len(sqls) == len(set(sqls)) == 108 and fingerprint(programs()) == INPUTS, "changed row matrix")
    binary, postgres = digest(args.binary), digest(args.local_bin / "postgres")
    controls = catalog_controls(args.binary, root / "control.json")
    path = root / "tables.json"
    path.write_text(json.dumps(SCHEMA))
    syntax, observed, pairs = [], [], []
    with local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        setup(db)
        types = {}
        entries = list(roundtrips(args.binary, path, sqls))
        results = pool.map(lambda e: replay(args.binary, path, e), entries)
        for case, entry, pair in zip(matrix, entries, results, strict=True):
            native = pg_check(db, types, entry)
            verify(case, native, pair)
            syntax.append(entry[1:3])
            observed.append(native)
            pairs.append(pair)
    require(fingerprint(syntax) == SYNTAX and fingerprint(observed) == NATIVE,
            ("changed syntax or PostgreSQL observations", fingerprint(syntax), fingerprint(observed)))
    require(binary == digest(args.binary) and postgres == digest(args.local_bin / "postgres"), "changed binaries")
    return dict(binarySha256=binary, driverSha256=digest(Path(__file__)), postgresSha256=postgres,
                serverVersion=160015, contexts=len(matrix), contextsSha256=INPUTS, syntaxSha256=SYNTAX,
                nativeSha256=NATIVE, reportsSha256=fingerprint(pairs), catalogControls=controls,
                families=Counter(kind for kind, _, _ in matrix), counts=Counter(doc["status"] for doc, _ in pairs),
                sqlstates=Counter(doc.get("sqlstate", "00000") for doc in observed))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    cli.add_argument("--jobs", type=int, default=3)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        report = run(args, Path(folder))
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Supplied row aggregates", report["contexts"], report["counts"], report["families"])


if __name__ == "__main__":
    main()
