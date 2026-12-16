#!/usr/bin/env python3
"""Compare stored column defaults and CHECK trees to a disposable PostgreSQL 16.15 cluster."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_create_population_cli import PHYSICAL, compare, relation_sql
from check_create_table_vendored_contract_cli import report
from check_initial_database_transitions_cli import local_cluster
from check_initial_definitions_cli import typed
from check_polymorphic_source_calls import digest, encoded
from table_creation_catalog import NAMESPACE_SQL

FIXTURE_PAIRS = "cdbf031eb185aa3e8112c846653d17a230a193a9587679145651583cd4cc72a9"
CONTROL_PAIRS = "bf05a3f5afab506ac8e81f4c69d490ac77bb6215f52e3c97ee45ddcf78b7fa1e"
# Source, native SQLSTATE, implicit decision, supplied snapshot decision.
# No user routine inventory is supplied, so public overloads cannot be excluded.
CONTROLS = [
    ("CREATE TABLE trial (k SMALLINT PRIMARY KEY DEFAULT NULL, f BIGINT DEFAULT NULL)", "00000", "valid", "valid"),
    ("CREATE TABLE decimal14 (r REAL DEFAULT 2.25e-3, d DOUBLE PRECISION DEFAULT 0.25E+4)", "00000", "valid", "valid"),
    ("CREATE TABLE document (value JSONB DEFAULT CAST('[1, true, null]' AS jsonb), at timestamptz DEFAULT CURRENT_TIMESTAMP)",
     "00000", "valid", "valid"),
    ("CREATE TABLE names (n text CHECK (pg_catalog.char_length(n) >= 1 AND length(n) <= 7))",
     "00000", "valid", "valid"),
    ("CREATE TABLE wrong (x integer CHECK (char_length(x) > 1))", "42883", "invalid", "unsupported"),
    ("CREATE TABLE missing (n text CHECK (public.char_length(n) <> 4))", "42883", "invalid", "unsupported"),
    ("CREATE TABLE wrong_string (j jsonb DEFAULT '{bad'::jsonb)", "22P02", "invalid", "invalid"),
    ("CREATE TABLE wides (f real DEFAULT 8.25e19)", "00000", "valid", "valid"),
    ("CREATE TABLE temporal (d date DEFAULT CURRENT_TIMESTAMP)", "00000", "valid", "valid"),
    ("CREATE TABLE stale (i INT DEFAULT NULL GENERATED ALWAYS AS IDENTITY)", "42601", "invalid", "invalid"),
    ("CREATE TABLE invalid_json (j jsonb DEFAULT '1e999999'::jsonb)", "22003", "invalid", "invalid"),
    ("CREATE TABLE wide_pair (f real DEFAULT -8.25e-20, d double precision DEFAULT 7e270)",
     "00000", "valid", "valid"),
    ("CREATE TABLE numeric_scale (j jsonb DEFAULT '1.00e-16382'::jsonb)", "22003", "invalid", "invalid"),
    ("CREATE TABLE numeric_weight (j jsonb DEFAULT '-96.42e+131071'::jsonb)", "22003", "invalid", "invalid"),
    ("CREATE TABLE numeric_edge (j jsonb DEFAULT '1e-16383'::jsonb)", "00000", "valid", "valid"),
    ("CREATE TABLE numeric_text (j jsonb DEFAULT '\"1e999999\"'::jsonb)", "00000", "valid", "valid"),
    ("CREATE TABLE written (a text DEFAULT NULL CHECK (char_length(a) > 0))", "00000", "valid", "valid"),
    ("CREATE TABLE integer_or (i int DEFAULT NULL NOT NULL)", "00000", "valid", "valid"),
    ("CREATE TABLE validity (i text DEFAULT 'ok' CHECK (length(i)>0))", "00000", "valid", "valid"),
]


def fixtures():
    made = json.loads((ROOT / "fixtures/advanced/cases.json").read_bytes())["create_table"]
    for index in (8, 18, 28, 32, 38, 42, 48):
        yield made[index]["sql"].removesuffix(";")
    river = ROOT / "fixtures/external_postgresql/sources/river/riverdriver/riverpgxv5/internal/dbsqlc"
    for name, size in (("leader", 364), ("migration", 305), ("queue", 255)):
        source = (river / f"river_{name}.sql").read_bytes()[:size]
        yield source.decode().removesuffix(";")


def reviewed(binary, sources, pin):
    pairs = [(q, typed(binary, q)[1]) for q in sources]
    if digest(encoded(pairs)) != pin:
        raise ValueError("Review the changed source and rendered SQL before running these statements")
    return pairs


TREES = """
SELECT a.attname,a.atthasdef,d.adbin::text
FROM pg_class r JOIN pg_attribute a ON r.oid=a.attrelid
LEFT JOIN pg_attrdef d ON d.adrelid=r.oid AND d.adnum=a.attnum
WHERE r.relnamespace='public'::regnamespace AND r.relkind='r'
  AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum
"""
# Independent reference expressions. Execute only these fixed inputs to
# reconstruct pg_attrdef, never SQL derived from an output catalog.
DEFAULTS = [
    ("REAL", "1.5"), ("DOUBLE PRECISION", "2.5e1"), ("TEXT", "'default'"),
    ("TIMESTAMP WITH TIME ZONE", '"now"()'), ("JSONB", "CAST('{}' AS JSONB)"),
    ("TIMESTAMP WITH TIME ZONE", "CURRENT_TIMESTAMP"), ("REAL", "2.25e-3"),
    ("DOUBLE PRECISION", "0.25E+4"), ("JSONB", "CAST('[1, true, null]' AS JSONB)"),
    ("DATE", "CURRENT_TIMESTAMP"), ("TEXT", "'ok'"),
    ("REAL", "8.25e19"), ("REAL", "(-8.25e-20)"), ("DOUBLE PRECISION", "7e270"),
    ("JSONB", "CAST('\"1e999999\"' AS JSONB)"),
    ("JSONB", "CAST('1e-16383' AS JSONB)"),
]


def trees(conn):
    results = {}
    for name, present, tree in conn.execute(TREES):
        assert present == (tree is not None)
        if present:
            results[name] = re.sub(r":location -?[0-9]+", ":location -1", tree)
    return results


def reference(conn):
    fields = [f"c{i} {ty} DEFAULT {e}" for i, (ty, e) in enumerate(DEFAULTS)]
    with conn.transaction(force_rollback=True):
        conn.execute("CREATE TABLE reconstructed (" + ", ".join(fields) + ")")
        nodes = trees(conn)
        assert len(nodes) == len(fields)
        return {key: nodes[f"c{i}"] for i, key in enumerate(DEFAULTS)}


def observe(conn, sql):
    import psycopg
    try:
        with conn.transaction(force_rollback=True):
            conn.execute(sql)
            return ("00000", conn.execute(relation_sql(include_public=True)).fetchone()[0],
                    conn.execute(NAMESPACE_SQL).fetchone()[0], trees(conn))
    except psycopg.Error as exc:
        return exc.sqlstate, None, None, None


def check(result, expected, observed, defaults):
    state, relations, names, native_trees = observed
    assert result["status"] == expected, (result.get("diagnostic"), expected)
    if expected == "invalid":
        assert result["diagnostic"]["code"] == "postgresql." + state
    if expected != "valid":
        assert "outputCatalog" not in result
        return
    assert state == "00000" and result["profile"] == "sqlean-pg16-table-storage-v0.1"
    assert not result["catalogUnchanged"]
    catalog = result["outputCatalog"]
    compare(catalog, relations, names)
    table, = catalog["tables"]
    columns = table["columns"]
    projected = {c["name"]: defaults[c["type"], c["default"]] for c in columns if "default" in c}
    assert projected == native_trees, (columns, native_trees)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    sources = list(fixtures())
    reviewed_fixtures = reviewed(args.binary, sources, FIXTURE_PAIRS)
    reviewed_controls = reviewed(args.binary, (c[0] for c in CONTROLS), CONTROL_PAIRS)
    cases = [("00000", "valid", "valid")] * len(sources) + [c[1:] for c in CONTROLS]
    with TemporaryDirectory() as directory, local_cluster(args.local_bin) as conn:
        snapshot = Path(directory) / "schema.json"
        assert conn.execute(relation_sql(include_public=True)).fetchone()[0] == []
        snapshot.write_text(json.dumps({"tables": [], "tableStorage": conn.execute(PHYSICAL).fetchone()[0],
                                        "tableNamespace": conn.execute(NAMESPACE_SQL).fetchone()[0]}))
        defaults = reference(conn)
        for pair, (code, initial, supplied) in zip(reviewed_fixtures + reviewed_controls, cases, strict=True):
            for sql in pair:
                observed = observe(conn, sql)
                assert observed[0] == code, (sql, observed[0], code)
                for path, expected in ((None, initial), (snapshot, supplied)):
                    result, rendered = typed(args.binary, sql, path)
                    assert rendered == pair[1] and report(args.binary, sql, path) == result, sql
                    check(result, expected, observed, defaults)
        assert conn.execute(relation_sql(include_public=True)).fetchone()[0] == []
    print(f"PostgreSQL 16.15 table declarations checked for {len(sources)} fixtures and {len(CONTROLS)} "
          "controls in both spellings and both snapshot modes")


if __name__ == "__main__":
    main()
