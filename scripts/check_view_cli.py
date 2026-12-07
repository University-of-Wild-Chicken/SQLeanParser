#!/usr/bin/env python3
"""Check view definition descriptors, view-drop binding, and the TPC-H Q15 templates."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection
from check_create_schema_cli import native as check_sqlstate
from table_creation_catalog import NAMESPACE_SQL

PROFILE = "sqlean-pg16-view-v0.1"


def cert(sql, schema_file, tier="contract", status="valid"):
    proc = invoke(["--assurance", tier, "--schema", str(schema_file)], stdin=sql)
    report = json.loads(proc.stdout)
    if (proc.returncode, report["profile"], report["status"]) != (EXIT_CODES[status], PROFILE, status):
        raise AssertionError((sql, tier, report, proc.stderr))
    if status in ("valid", "checked") and (report["outputColumns"] or "outputCatalog" in report
                                           or "catalogUnchanged" in report):
        raise AssertionError(("wrong DDL output claim", report))
    return report


def native(psql, sql, success=True):
    result = subprocess.run([*psql, "-XAtq", "-v", "ON_ERROR_STOP=1", "-c", sql],
                            capture_output=True, text=True, timeout=30)
    if (result.returncode == 0) != success:
        raise AssertionError((sql, result.stdout, result.stderr))
    return result.stdout.strip() if success else result.stderr


def canonical(sql):
    result = invoke(["--postgres"], stdin=sql)
    if result.returncode:
        raise AssertionError(result.stderr)
    return result.stdout.strip()


def q15(psql, schema_file):
    rows = {}
    for line in (ROOT / "fixtures/external_postgresql/benchbase.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row["id"].startswith("benchbase:tpch:Q15:"):
            rows[row["id"].split(":")[-1]] = row["sql"]
    for key in ["createview_stmt", "dropview_stmt"]:
        sql = rows[key]
        for spelling in [sql, canonical(sql)]:
            proc = invoke(["--assurance", "syntax"], stdin=spelling)
            if proc.returncode or json.loads(proc.stdout)["status"] != "parsed":
                raise AssertionError((sql, proc.stdout, proc.stderr))
    create = rows["createview_stmt"]
    native(psql, "CREATE TABLE lineitem (l_suppkey int, l_extendedprice numeric, l_discount numeric, l_shipdate date)")
    schema_file.write_text(json.dumps({"tables": [], "tableNamespace": json.loads(native(psql,NAMESPACE_SQL))}))
    for key, state, diagnostic in [("createview_stmt","42P02","view_parameter"), ("dropview_stmt","42P01","view_missing")]:
        for spelling in (rows[key], canonical(rows[key])):
            assert cert(spelling,schema_file,status="invalid")["diagnostic"]["code"] == diagnostic
            check_sqlstate(psql,spelling,state)
    # The registry records the bind template; the running benchmark substitutes the dates.
    sql = create.replace("$1", "'1996-01-01'").replace("$2", "'1996-01-01'")
    for spelling in [sql, canonical(sql)]:
        native(psql, spelling)
        names = native(psql, "SELECT attname FROM pg_attribute WHERE attrelid = 'revenue0'::regclass AND attnum > 0 ORDER BY attnum")
        if names.splitlines() != ["supplier_no", "total_revenue"]:
            raise AssertionError(names)
        native(psql, rows["dropview_stmt"])
    schema_file.write_text(json.dumps({"tables": [], "views": [{"name": "revenue0"}]}))
    if cert(rows["dropview_stmt"], schema_file)["outputViews"]:
        raise AssertionError("TPC-H DROP VIEW did not remove its view")


def run_cases(psql, schema_file):
    native(psql, "CREATE SCHEMA app; CREATE TABLE t (id integer NOT NULL, label varchar(5) COLLATE \"C\")")
    tables = [{"name": "t", "columns": [{"name": "id", "type": "int", "nullable": False},
              {"name": "label", "type": "varchar(5)", "nullable": True}], "columnCollations": [{"column": "label", "collation": "C"}]}]
    schema_file.write_text(json.dumps({"tables": tables, "views": []}))
    cases = [
        ("CREATE VIEW v(a) AS SELECT id, label FROM public.t", "public.v"),
        ("CREATE VIEW app.v AS VALUES (1, 'x')", "app.v"),
        ("CREATE VIEW v AS SELECT 1", "public.v"),
        ("CREATE VIEW v(ctid) AS SELECT 1", "public.v"),
        ('CREATE VIEW v AS SELECT CAST(1 AS BIGINT) AS "Exact"', "public.v"),
        ("CREATE VIEW v AS TABLE t", "public.v"),
    ]
    types = {"int": "integer", "bigint": "bigint", "varchar(5)": "character varying(5)", "text": "text"}
    for sql, name in cases:
        a = cert(sql, schema_file)
        b = cert(canonical(sql), schema_file, tier="checked", status="checked")
        if a["viewColumns"] != b["viewColumns"] or a["outputViews"] != b["outputViews"]:
            raise AssertionError((a, b))
        expected = [(c["name"], types.get(c["type"], c["type"]), c["nullable"], c["collation"]) for c in a["viewColumns"]]
        for spelling in (sql, canonical(sql)):
            native(psql, spelling)
            descriptor = native(psql, "SELECT json_agg(json_build_array(a.attname, format_type(a.atttypid,a.atttypmod),"
                                " NOT a.attnotnull, c.collname) ORDER BY a.attnum) FROM pg_attribute a "
                                f"LEFT JOIN pg_collation c ON c.oid=a.attcollation WHERE a.attrelid='{name}'::regclass AND a.attnum>0")
            if list(map(tuple, json.loads(descriptor))) != expected:
                raise AssertionError((sql, a["viewColumns"], descriptor))
            native(psql, "DROP VIEW " + name)
    for sql in ["CREATE VIEW v(a,b) AS SELECT id FROM t", "CREATE VIEW v(a) AS SELECT id, id AS a FROM t",
                "CREATE VIEW v AS SELECT 1, 1", "CREATE VIEW public.t AS SELECT 1",
                "CREATE VIEW v AS SELECT $1", "DROP VIEW IF EXISTS public.t", "DROP VIEW missing"]:
        cert(sql, schema_file, status="invalid")
        native(psql, sql, False)
    cert("DROP VIEW IF EXISTS missing RESTRICT", schema_file)
    native(psql, "DROP VIEW IF EXISTS missing RESTRICT")
    views = [{"schema": "public", "name": "v"}, {"schema": "app", "name": "v"}]
    schema_file.write_text(json.dumps({"tables": tables, "views": views}))
    native(psql, "CREATE VIEW v AS SELECT 1 AS a; CREATE VIEW app.v AS SELECT 1 AS a;")
    cert("CREATE VIEW v AS SELECT 2 AS b", schema_file, status="invalid")
    cert("CREATE VIEW v2 AS TABLE v", schema_file, status="unsupported")
    result = cert("DROP VIEW public.v CASCADE", schema_file)
    if result["outputViews"] != [views[1]]:
        raise AssertionError(result)
    native(psql, "DROP VIEW public.v CASCADE")
    if native(psql, "SELECT to_regclass('app.v') IS NOT NULL AND to_regclass('public.v') IS NULL") != "t":
        raise AssertionError("native DROP targeted a different namespace")
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, connection(args) as psql:
        schema_file = Path(tmp) / "schema.json"
        count = run_cases(psql, schema_file)
        q15(psql, schema_file)
    print(f"Passed {count} original/canonical view descriptors, 7 native rejection cases, view-drop namespace checks, "
          "and both unchanged Q15 registry templates.")


if __name__ == "__main__":
    main()
