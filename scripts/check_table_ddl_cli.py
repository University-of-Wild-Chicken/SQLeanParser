#!/usr/bin/env python3
"""Compare whole catalog transitions to PostgreSQL 16 in a rolled-back transaction."""
import argparse
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection, run, sql_literal

PROFILE = "sqlean-pg16-table-ddl-v0.1"
START = {"tables": [{
    "name": "records", "columns": [
        {"name": "id", "type": "int", "nullable": False},
        {"name": "label", "type": "text", "nullable": True, "default": "'base'"}],
    "primaryKey": ["id"], "uniqueKeys": [["label", "id"]],
    "namedKeys": {"rec_pk": ["id"], "rec_pair": ["label", "id"]},
    "columnCollations": [{"column": "label", "collation": "C"}],
}, {
    "name": "composite", "columns": [
        {"name": "part1", "type": "int", "nullable": True},
        {"name": "part2", "type": "int", "nullable": True}],
    "primaryKey": ["part1", "part2"], "namedKeys": {"composite_pk": ["part1", "part2"]},
}]}
# Each accepted post-state is the actual input to the next Lean check.
STEPS = [
    ("CREATE TABLE spare (flag BOOLEAN NOT NULL, value INTEGER)", "valid", "00000"),
    ("CREATE TABLE IF NOT EXISTS spare (other TEXT)", "valid", "00000"),
    ("CREATE TABLE spare (other TEXT)", "invalid", "42P07"),
    ("ALTER TABLE records RENAME COLUMN label TO description", "valid", "00000"),
    ("ALTER TABLE records RENAME COLUMN id TO description", "invalid", "42701"),
    ("ALTER TABLE records RENAME COLUMN absent TO x", "invalid", "42703"),
    ("ALTER TABLE records RENAME COLUMN id TO xmin", "invalid", "42701"),
    ("ALTER TABLE records RENAME TO spare", "invalid", "42P07"),
    ("ALTER TABLE records RENAME TO rec_pair", "invalid", "42P07"),
    ("ALTER TABLE records RENAME TO composite_pk", "invalid", "42P07"),
    ("ALTER TABLE spare RENAME TO rec_pk", "invalid", "42P07"),
    ("CREATE TABLE rec_pair (id integer)", "invalid", "42P07"),
    ("CREATE TABLE IF NOT EXISTS rec_pair (id integer)", "valid", "00000"),
    ("ALTER TABLE records RENAME TO renamed", "valid", "00000"),
    ("DROP TABLE records", "invalid", "42P01"),
    ("DROP TABLE IF EXISTS records", "valid", "00000"),
    ("DROP TABLE IF EXISTS rec_pair", "invalid", "42809"),
    ("DROP TABLE rec_pk", "invalid", "42809"),
    ("DROP TABLE IF EXISTS composite_pk", "invalid", "42809"),
    ("ALTER TABLE renamed ADD COLUMN count INTEGER NOT NULL DEFAULT 1", "valid", "00000"),
    ("ALTER TABLE renamed ADD COLUMN IF NOT EXISTS count INTEGER", "valid", "00000"),
    ("ALTER TABLE renamed ADD COLUMN count INTEGER", "invalid", "42701"),
    ("ALTER TABLE renamed ADD COLUMN missing BOOLEAN", "valid", "00000"),
    ("ALTER TABLE renamed DROP COLUMN description RESTRICT", "valid", "00000"),
    # The index backing UNIQUE disappears with its member column.
    ("DROP TABLE IF EXISTS rec_pair", "valid", "00000"),
    ("CREATE TABLE rec_pair (id integer)", "valid", "00000"),
    ("DROP TABLE rec_pair", "valid", "00000"),
    ("ALTER TABLE renamed DROP COLUMN absent", "invalid", "42703"),
    ("ALTER TABLE renamed DROP COLUMN IF EXISTS absent", "valid", "00000"),
    ("ALTER TABLE renamed DROP COLUMN id", "valid", "00000"),
    ("ALTER TABLE composite DROP COLUMN part1", "valid", "00000"),
    ("DROP TABLE composite", "valid", "00000"),
    ("DROP TABLE spare RESTRICT", "valid", "00000"),
    ("DROP TABLE renamed", "valid", "00000"),
    ("CREATE TABLE bad (id INTEGER, id TEXT)", "invalid", "42701"),
]

SNAPSHOT = """
SELECT COALESCE(jsonb_agg(jsonb_build_array(c.relname, a.columns, k.keys) ORDER BY c.oid), '[]')
FROM pg_class c
CROSS JOIN LATERAL (
  SELECT jsonb_agg(jsonb_build_array(att.attname, format_type(att.atttypid, att.atttypmod),
    NOT att.attnotnull, col.collname, regexp_replace(pg_get_expr(d.adbin, d.adrelid), '::text$', ''))
    ORDER BY att.attnum) AS columns
  FROM pg_attribute att LEFT JOIN pg_collation col ON col.oid=att.attcollation
  LEFT JOIN pg_attrdef d ON d.adrelid=c.oid AND d.adnum=att.attnum
  WHERE att.attrelid=c.oid AND att.attnum>0 AND NOT att.attisdropped
) a
CROSS JOIN LATERAL (
  SELECT COALESCE(jsonb_object_agg(con.conname, ARRAY(
    SELECT att.attname FROM unnest(con.conkey) WITH ORDINALITY AS keys(num, pos)
    JOIN pg_attribute att ON att.attrelid=c.oid AND att.attnum=keys.num ORDER BY keys.pos)), '{}') AS keys
  FROM pg_constraint con WHERE con.conrelid=c.oid AND con.contype IN ('p','u')
) k WHERE c.relnamespace='ddl_probe'::regnamespace AND c.relkind='r';
"""


def observed_shape(catalog):
    tables = []
    for table in catalog["tables"]:
        collations = {item["column"]: item["collation"] for item in table.get("columnCollations", [])}
        columns = []
        for col in table["columns"]:
            typ = col["type"].lower()
            if typ == "int":
                typ = "integer"
            collation = collations.get(col["name"], "default" if typ == "text" else None)
            nullable = col["nullable"] and col["name"] not in table.get("primaryKey", []) and not col.get("primaryKey")
            columns.append([col["name"], typ, nullable, collation, col.get("default")])
        tables.append([table["name"], columns, table.get("namedKeys", {})])
    return tables


def main():
    p = argparse.ArgumentParser(description=__doc__)
    target = p.add_mutually_exclusive_group(required=True)
    target.add_argument("--local-bin")
    target.add_argument("--dsn")
    p.add_argument("--psql")
    args = p.parse_args()
    commands = [
        "BEGIN;", "CREATE SCHEMA ddl_probe;", "SET LOCAL search_path TO ddl_probe, pg_catalog;",
        "CREATE TABLE records (id INTEGER NOT NULL, label TEXT COLLATE \"C\" DEFAULT 'base', "
        "CONSTRAINT rec_pk PRIMARY KEY(id), CONSTRAINT rec_pair UNIQUE(label, id));",
        "CREATE TABLE composite (part1 INT, part2 INT, CONSTRAINT composite_pk PRIMARY KEY(part1, part2));",
        "INSERT INTO records VALUES (1, 'stored');",
        "CREATE FUNCTION pg_temp.ddl(q TEXT) RETURNS TEXT LANGUAGE plpgsql AS $$ BEGIN "
        "EXECUTE q; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;",
    ]
    expected = []
    catalog = START
    with tempfile.TemporaryDirectory(prefix="sqlean-ddl-input-") as td:
        schema = Path(td) / "catalog.json"
        for sql, status, sqlstate in STEPS:
            schema.write_text(json.dumps(catalog))
            proc = invoke(["--assurance", "contract", "--schema", str(schema), sql])
            report = json.loads(proc.stdout)
            assert (proc.returncode, report["status"], report["profile"]) == (EXIT_CODES[status], status, PROFILE), (sql, report)
            if status == "valid":
                before = observed_shape(catalog)
                catalog = report["outputCatalog"]
                assert report["catalogUnchanged"] == (before == observed_shape(catalog)), (sql, report)
                assert report["evidence"] == "declarative-derivation" and report["outputColumns"] == []
            else:
                assert report["evidence"] == "none" and "outputCatalog" not in report, (sql, report)
                if sqlstate in ("42809", "42P07") and sql not in (
                        "ALTER TABLE records RENAME TO spare", "CREATE TABLE spare (other TEXT)"):
                    assert report["diagnostic"]["code"] == "postgresql." + sqlstate, (sql, report)
            commands.extend(["SELECT pg_temp.ddl(" + sql_literal(sql) + ");", SNAPSHOT])
            expected.extend([sqlstate, observed_shape(catalog)])
        # A partial or multi-schema snapshot cannot identify this name
        # as an index in the active schema.
        for mode in ("omitted", "qualified", "ambiguous"):
            profile = json.loads(json.dumps(START))
            first, other = profile["tables"]
            if mode == "omitted":
                del first["namedKeys"]["rec_pair"]
            elif mode == "qualified":
                first["schema"] = "also_visible"
                first["exposeUnqualified"] = True
            else:
                other["namedKeys"] = {"rec_pair": ["part1", "part2"]}
            schema.write_text(json.dumps(profile))
            for sql in ("DROP TABLE IF EXISTS rec_pair", "ALTER TABLE records RENAME TO rec_pair",
                        "CREATE TABLE IF NOT EXISTS rec_pair (id integer)"):
                proc = invoke(["--assurance", "contract", "--schema", str(schema), sql])
                result = json.loads(proc.stdout)
                assert proc.returncode == EXIT_CODES["unsupported"] and result["status"] == "unsupported", (
                    mode, sql, result)
    commands.append("ROLLBACK;")
    with connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version"]).stdout.strip()
        assert version.startswith("16."), version
        lines = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(commands)).stdout.splitlines()
        actual = [line if i % 2 == 0 else json.loads(line) for i, line in enumerate(lines)]
        assert actual == expected, [(i, a, e) for i, (a, e) in enumerate(zip(actual, expected)) if a != e]
    print(f"PASS: {len(STEPS)} table DDL contract/SQLSTATE comparisons and catalog snapshots on PostgreSQL {version}")


if __name__ == "__main__":
    main()
