#!/usr/bin/env python3
"""Check PostgreSQL ARRAY sublink descriptors, values, and Temporal's membership-pruning DELETE."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection

CASES = [
    ("SELECT ARRAY(SELECT 1)", "integer[]", "integer[]", None, "{1}"),
    ("SELECT ARRAY(SELECT NULL::int WHERE FALSE)", "integer[]", "integer[]", None, "{}"),
    ("SELECT ARRAY(SELECT NULL::int)", "integer[]", "integer[]", None, "{NULL}"),
    ('SELECT ARRAY(SELECT CAST(\'x\' AS VARCHAR(3)) COLLATE "C")', "varchar(3)[]", "character varying(3)[]", "C", "{x}"),
    ("SELECT ARRAY(VALUES (ARRAY[1,2]),(ARRAY[3,4]))", "integer[]", "integer[]", None, "{{1,2},{3,4}}"),
    ("WITH x(k) AS (VALUES (3),(2)) SELECT ARRAY(SELECT k FROM x ORDER BY k)", "integer[]", "integer[]", None, "{2,3}"),
]


def doc(sql, *args, status="valid"):
    p = invoke(list(args), stdin=sql)
    data = json.loads(p.stdout)
    expected = 0 if status == "rendered" else EXIT_CODES[status]
    if (p.returncode, data["status"]) != (expected, status):
        raise AssertionError((sql, args, p.returncode, data, p.stderr))
    return data


def pg(psql, sqls, success=True):
    proc = subprocess.run([*psql, "-XAtq", "-P", "null=(null)", "-v", "ON_ERROR_STOP=1",
                           *[arg for sql in sqls for arg in ("-c", sql)]], capture_output=True, text=True, timeout=30)
    if (proc.returncode == 0) != success:
        raise AssertionError((sqls, proc.stdout, proc.stderr))
    return proc.stdout.strip().splitlines() if success else proc.stderr


def projections(psql):
    for sql, ty, display, coll, value in CASES:
        report = doc(sql, "--assurance", "contract")
        if report["outputColumns"] != [{"name": "array", "type": ty, "nullable": False}] or report["outputCollations"] != [coll]:
            raise AssertionError((sql, report))
        rendered = doc(sql, "--render-assurance", "postgres", status="rendered")["sql"]
        for spelling in [sql, rendered]:
            got = pg(psql, [spelling, "CREATE TEMP VIEW probe AS " + spelling.rstrip(";"),
                             "SELECT json_build_array(attname,format_type(atttypid,atttypmod),collname) FROM pg_attribute "
                             "LEFT JOIN pg_collation ON attcollation=pg_collation.oid WHERE attrelid='probe'::regclass AND attnum>0"])
            if got[0] != value or json.loads(got[1]) != ["array", display, coll]:
                raise AssertionError((spelling, got))
    for sql, result in [
        ("SELECT 1 = ANY(ARRAY(SELECT NULL::int WHERE FALSE))", "f"),
        ("SELECT 1 = ANY(ARRAY(SELECT NULL::int))", "(null)"),
        ("SELECT (ARRAY(SELECT 42))[1]", "42"),
    ]:
        doc(sql, "--assurance", "contract")
        rendered = doc(sql, "--render-assurance", "postgres", status="rendered")["sql"]
        if pg(psql, [sql, rendered]) != [result, result]:
            raise AssertionError(sql)
    wrong = "SELECT ARRAY(SELECT 1,2)"
    if doc(wrong, "--assurance", "contract", status="invalid")["diagnostic"]["code"] != "array_subquery_arity":
        raise AssertionError(wrong)
    if "subquery must return only one column" not in pg(psql, [wrong], False):
        raise AssertionError(wrong)
    ragged = "SELECT ARRAY(VALUES (ARRAY[1]),(ARRAY[2,3]))"
    doc(ragged, "--assurance", "contract")
    if "cannot accumulate arrays of different dimensionality" not in pg(psql, [ragged], False):
        raise AssertionError(ragged)
    p = invoke(["--render-assurance", "sqlite"], stdin=CASES[0][0])
    if p.returncode == 0:
        raise AssertionError(p.stdout)
    identity = "SELECT ARRAY(SELECT ?::int)"
    mapped = doc(identity, "--render-assurance", "postgres", status="rendered")
    if "$1" not in mapped["sql"] or len(mapped["parameterMap"]) != 1:
        raise AssertionError(mapped)


def temporal(psql, tmp):
    rows = [row for row in map(json.loads, (ROOT / "fixtures/external_postgresql/temporal.jsonl").read_text().splitlines())
            if row["symbol"] == "templatePruneStaleClusterMembership" and row["source_file"].endswith("/postgresql/cluster_metadata.go")]
    if len(rows) != 1 or rows[0]["sql"] != rows[0]["raw_sql"] or rows[0]["transformations"]:
        raise AssertionError("expected unchanged Temporal PostgreSQL source")
    sql = rows[0]["sql"]
    # Column declarations in temporalio/temporal b7bc978d1040afe2dcbc68ecfe8b228ae198e0b6,
    # schema/postgresql/v12/temporal/schema.sql (cluster_membership). DELETE does not read defaults.
    cols = [("membership_partition", "integer", False), ("host_id", "bytea", False),
            ("rpc_address", "varchar(128)", False), ("rpc_port", "smallint", False), ("role", "smallint", False),
            ("session_start", "timestamp", True), ("last_heartbeat", "timestamp", True), ("record_expiry", "timestamp", True)]
    key = "membership_partition, host_id"
    path = Path(tmp) / "catalog.json"
    path.write_text(json.dumps({"tables": [{"name": "cluster_membership", "columns": [
        {"name": n, "type": ty, "nullable": may_null} for n, ty, may_null in cols], "primaryKey": key.split(", ")}]}))
    query = "CREATE TEMP TABLE cluster_membership (" + ", ".join(
        f"{n} {ty}" + ("" if may_null else " NOT NULL") for n, ty, may_null in cols) + f", PRIMARY KEY ({key}))"
    args = ["--assurance", "contract", "--schema", str(path), "--param-types", "int,timestamp"]
    result = doc(sql, *args)
    if result["profile"] != "sqlean-pg16-mutation-v0.1" or result["outputColumns"]:
        raise AssertionError(result)
    rendered = invoke(["--postgres"], stdin=sql)
    if rendered.returncode or "ARRAY(" not in rendered.stdout:
        raise AssertionError(rendered.stderr)
    seed = ("INSERT INTO cluster_membership(membership_partition,host_id,rpc_address,rpc_port,role,record_expiry) "
            "VALUES (0,decode('01','hex'),'a',1,1,'2020-01-01'),(1,decode('01','hex'),'b',2,1,'2100-01-01'),"
            "(0,decode('02','hex'),'c',3,1,'2030-01-01'),(0,decode('03','hex'),'d',4,1,NULL)")
    for spelling in (sql, rendered.stdout):
        got = pg(psql, [query, seed, "PREPARE prune(integer,timestamp) AS " + spelling,
                         "EXECUTE prune(0,'2025-01-01')",
                         "SELECT membership_partition::text || ':' || encode(host_id,'hex') "
                         "FROM cluster_membership ORDER BY membership_partition,host_id"])
        if got != ["0:02", "0:03"]:
            raise AssertionError((spelling, got))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, connection(args) as psql:
        projections(psql)
        temporal(psql, tmp)
    print(f"Passed {len(CASES)} original/canonical native ARRAY subquery descriptors, empty/NULL/shape/ANY boundaries "
          "and the unchanged parameterized Temporal DELETE with native row effects.")


if __name__ == "__main__":
    main()
