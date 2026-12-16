#!/usr/bin/env python3
"""Check supplied derived queries through Parse/Describe and separately EXPLAIN.

Every case is authored. Use a private PostgreSQL 16.15 instance with two
empty tables. Never run the SELECTs or invoke the SQL functions.
"""
import argparse
import json

import psycopg
from psycopg import pq

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_postgresql_cli import connection


PROFILE = "sqlean-pg16-derived-query-v0.1"
TYPES = {"int32": 23, "bigint": 20, "text": 25}
# The distinction between skipped and planned locks is observable even if
# the outer query has a constant false filter or a second, unused CTE.
VALID = (
    "SELECT * FROM items i CROSS JOIN LATERAL (SELECT i.id) d",
    "SELECT * FROM (SELECT id FROM items) d FOR UPDATE",
    "SELECT * FROM (SELECT id FROM items) d FOR UPDATE OF d",
    "WITH c AS (SELECT COUNT(*) AS n FROM items) SELECT n FROM c",
    "WITH c AS (SELECT 1 AS x) SELECT d.x FROM c CROSS JOIN LATERAL (SELECT c.x) d",
    "SELECT * FROM (SELECT * FROM items) d FOR SHARE",
    "SELECT id FROM (SELECT id FROM items) AS d FOR NO KEY UPDATE OF d SKIP LOCKED",
    "SELECT id FROM (SELECT id FROM items) AS d FOR KEY SHARE OF d NOWAIT",
    "SELECT * FROM (SELECT 1 AS x) d FOR UPDATE",
    "SELECT * FROM (SELECT 1 AS x) FOR UPDATE",
    "SELECT * FROM (SELECT id FROM items) FOR UPDATE",
    "SELECT * FROM (SELECT d.id FROM (SELECT id FROM items) d) x FOR UPDATE OF x",
    "SELECT * FROM (SELECT id FROM items) d FOR UPDATE OF d FOR SHARE",
    "SELECT * FROM (SELECT id FROM items) d WHERE d.id=3 FOR UPDATE",
    "SELECT * FROM items i CROSS JOIN (SELECT id FROM labels) d FOR UPDATE",
    "SELECT * FROM items i CROSS JOIN (SELECT id FROM labels) d FOR UPDATE OF d",
    "SELECT * FROM (SELECT * FROM (SELECT 1 AS x) z) t FOR UPDATE",
    "SELECT i.id,d.k FROM items i CROSS JOIN LATERAL (SELECT i.id + 3 AS k) d",
    "SELECT * FROM items i CROSS JOIN LATERAL (SELECT i.id) d(k)",
    "SELECT d.* FROM items i CROSS JOIN LATERAL (SELECT i.score,i.name) d",
    "SELECT d.* FROM items i CROSS JOIN LATERAL (SELECT i.score,i.name WHERE i.id=4) d",
    "SELECT d.* FROM items i LEFT JOIN LATERAL (SELECT i.score,i.name) d ON TRUE",
    "SELECT d.* FROM items i JOIN LATERAL (SELECT i.id) d ON i.id=d.id",
    "SELECT d.* FROM items i CROSS JOIN LATERAL (SELECT i.id, i.score) d WHERE d.id>1",
    "SELECT d.* FROM items i CROSS JOIN LATERAL (SELECT i.id, i.score) d ORDER BY d.id",
    "SELECT d.* FROM items i CROSS JOIN LATERAL (SELECT i.id) d FOR UPDATE",
    "SELECT * FROM items i CROSS JOIN LATERAL (SELECT i.id)",
    "SELECT * FROM items i, LATERAL (SELECT i.id) d",
    "SELECT d.* FROM items i CROSS JOIN LATERAL (SELECT l.id FROM labels l WHERE l.id=i.id) d",
    "SELECT d.* FROM items i CROSS JOIN LATERAL (SELECT 42 AS k) d",
    "WITH c AS (SELECT id FROM items) SELECT * FROM (SELECT * FROM c) d FOR UPDATE",
    "WITH c AS (SELECT id FROM items) SELECT * FROM c CROSS JOIN LATERAL (SELECT c.id) d",
    "WITH c(x) AS (SELECT id FROM items) SELECT d.* FROM c CROSS JOIN LATERAL (SELECT c.x) d",
    "WITH c AS (SELECT 1 AS x) SELECT d.x FROM c CROSS JOIN LATERAL (SELECT c.x) d FOR UPDATE",
    "WITH c AS (SELECT count(id) AS n FROM items) SELECT * FROM c",
    "WITH c AS (SELECT MAX(id) AS n FROM items) SELECT n FROM c",
    "WITH c AS (SELECT count(*) AS n FROM items) SELECT n+1 FROM c",
    "SELECT * FROM items i LEFT JOIN (SELECT 1 AS id) d ON FALSE FOR UPDATE OF d",
    "SELECT * FROM items i LEFT JOIN LATERAL (SELECT i.id) d ON FALSE FOR UPDATE OF d",
    "SELECT * FROM (SELECT 1 AS id,1 AS id) d FOR UPDATE",
)
BLOCKED = (
    "WITH c AS (SELECT r.id FROM items l LEFT JOIN labels r ON FALSE FOR UPDATE OF r) SELECT * FROM c",
    "SELECT * FROM items i LEFT JOIN (SELECT id FROM labels) d ON false FOR UPDATE OF d",
    "SELECT * FROM (SELECT r.id FROM items i LEFT JOIN labels r ON false) d FOR UPDATE",
    "SELECT * FROM (SELECT l.id FROM items l LEFT JOIN labels r ON l.id=r.id) d FOR UPDATE",
    "WITH c AS (SELECT r.id FROM items l LEFT JOIN labels r ON l.id=r.id FOR UPDATE OF r) SELECT * FROM c",
    "WITH c AS (SELECT r.id FROM items l LEFT JOIN labels r ON FALSE FOR UPDATE OF r) SELECT * FROM c WHERE false",
    "WITH c AS NOT MATERIALIZED (SELECT r.id FROM items l LEFT JOIN labels r ON FALSE FOR UPDATE OF r) SELECT * FROM c",
    "WITH c AS (SELECT r.id FROM items l LEFT JOIN labels r ON FALSE FOR UPDATE OF r), d AS (SELECT * FROM c) SELECT 1",
    "WITH c AS (SELECT r.id FROM items l LEFT JOIN labels r ON FALSE FOR UPDATE OF r), d AS (SELECT * FROM c) SELECT * FROM d",
    "SELECT * FROM items i LEFT JOIN (SELECT id FROM labels LIMIT 1) d ON FALSE FOR UPDATE OF d",
    "SELECT * FROM items i LEFT JOIN (SELECT id FROM labels OFFSET 0) d ON FALSE FOR UPDATE OF d",
    "SELECT * FROM items i LEFT JOIN (SELECT id FROM labels ORDER BY id) d ON FALSE FOR UPDATE OF d",
    "SELECT * FROM items i LEFT JOIN (SELECT id FROM labels) d ON i.id=d.id FOR UPDATE OF d",
    "SELECT i.id FROM items i LEFT JOIN (SELECT id FROM labels) d ON i.id=d.id FOR UPDATE OF d",
    "WITH c AS (SELECT r.id FROM items i LEFT JOIN labels r ON i.id=r.id FOR UPDATE OF r) SELECT * FROM c WHERE id=1",
    "SELECT * FROM items i LEFT JOIN (SELECT id FROM labels FOR UPDATE) d ON TRUE FOR UPDATE OF d",
)
UNREFERENCED = (
    "WITH unused AS (SELECT r.id FROM items l LEFT JOIN labels r ON FALSE FOR UPDATE OF r) SELECT 1",
    "WITH c AS (SELECT r.id FROM items l LEFT JOIN labels r ON l.id=r.id FOR UPDATE OF r) SELECT 1",
    "WITH c AS MATERIALIZED (SELECT r.id FROM items l LEFT JOIN labels r ON FALSE FOR UPDATE OF r) SELECT 1",
    "WITH c AS (SELECT r.id FROM items i LEFT JOIN labels r ON i.id=r.id FOR UPDATE OF r) SELECT * FROM (WITH c AS (SELECT 42) SELECT * FROM c) t",
)
# Both outcomes are possible. The type of the row is known in either case.
CONDITIONAL = {
    "SELECT * FROM items i LEFT JOIN (SELECT id FROM labels) d ON i.id=d.id WHERE d.id=1 FOR UPDATE OF d": "00000",
    "SELECT * FROM (SELECT r.id FROM items i LEFT JOIN labels r ON i.id=r.id WHERE r.id=1) d FOR UPDATE": "00000",
    "SELECT * FROM (SELECT r.id FROM items i LEFT JOIN labels r ON i.id=r.id) d WHERE d.id=1 FOR UPDATE": "00000",
    "SELECT * FROM items i LEFT JOIN LATERAL (SELECT l.id FROM labels l WHERE l.id=i.id) d ON FALSE FOR UPDATE OF d": "0A000",
    "WITH c AS (SELECT r.id FROM items i LEFT JOIN labels r ON i.id=r.id WHERE r.id=1 FOR UPDATE OF r) SELECT * FROM c": "00000",
}
ANALYSIS_ERRORS = (
    ("0A000", "SELECT * FROM (SELECT DISTINCT id FROM items) d FOR UPDATE"),
    ("0A000", "SELECT * FROM (SELECT id FROM items GROUP BY id) d FOR UPDATE"),
    ("0A000", "SELECT * FROM (SELECT count(*) FROM items) d FOR UPDATE"),
    ("0A000", "SELECT * FROM (SELECT id FROM items UNION ALL SELECT id FROM labels) d FOR UPDATE"),
    ("42703", "SELECT d.* FROM items i CROSS JOIN LATERAL (SELECT missing) d"),
    ("42P01", "SELECT d.* FROM items i CROSS JOIN LATERAL (SELECT other.id) d"),
    ("42702", "SELECT id FROM items i CROSS JOIN LATERAL (SELECT i.id) d"),
    ("42P10", "SELECT * FROM items i CROSS JOIN LATERAL (SELECT i.id) d(a,b)"),
    ("42712", "SELECT i.* FROM items i CROSS JOIN LATERAL (SELECT i.id) i"),
    ("42703", "WITH c AS (SELECT r.id FROM items l LEFT JOIN labels r ON FALSE FOR UPDATE OF r) SELECT missing FROM c"),
    ("0A000", "WITH c AS (SELECT r.id FROM items i LEFT JOIN labels r ON i.id=r.id FOR UPDATE OF r) SELECT * FROM c FOR UPDATE OF c"),
    ("42703", "SELECT * FROM items i CROSS JOIN LATERAL (SELECT missing) i"),
    ("42703", "SELECT * FROM items i CROSS JOIN LATERAL (SELECT missing) i(a,b)"),
    ("42P10", "SELECT * FROM items i CROSS JOIN LATERAL (SELECT i.id) i(a,b)"),
    ("42712", "SELECT * FROM items i CROSS JOIN LATERAL (SELECT i.id) i WHERE fail"),
    ("42P10", "SELECT * FROM items i CROSS JOIN LATERAL (SELECT i.id) d(a,b) WHERE fail"),
)
WHOLE_ROW_GUARDS = (
    ("whole_row_function", "SELECT d.absent FROM (SELECT id FROM items) d"),
    ("lateral_source", "SELECT d.missing FROM items i CROSS JOIN LATERAL (SELECT i.id) d"),
    ("lateral_source", "SELECT d.* FROM items i CROSS JOIN LATERAL (SELECT i.missing) d"),
)


def bodies():
    queries = (
        ("integer", "SELECT d.id FROM items i CROSS JOIN LATERAL (SELECT i.id) d"),
        ("integer", "WITH c AS (SELECT 1 AS x) SELECT d.x FROM c CROSS JOIN LATERAL (SELECT c.x) d"),
        ("integer", "SELECT id FROM (SELECT id FROM items) d FOR UPDATE"),
        ("integer", "WITH unused AS (SELECT r.id FROM items l LEFT JOIN labels r ON FALSE FOR UPDATE OF r) SELECT 1"),
        ("integer", "WITH c AS (SELECT r.id FROM items l LEFT JOIN labels r ON FALSE FOR UPDATE OF r) SELECT * FROM c"),
        ("bigint", "WITH c AS (SELECT COUNT(*) AS n FROM items) SELECT n FROM c"),
    )
    cases = [("00000", "", typ, sql) for typ, sql in queries]
    cases.extend((
        ("0A000", "", "integer", "SELECT * FROM (SELECT DISTINCT id FROM items) d FOR UPDATE"),
        ("42703", "", "integer", "SELECT d.* FROM items i CROSS JOIN LATERAL (SELECT missing) d"),
        ("42703", "", "integer", "WITH c AS (SELECT r.id FROM items l LEFT JOIN labels r ON FALSE FOR UPDATE OF r) SELECT missing FROM c"),
        ("00000", "integer", "integer", "SELECT i.id FROM items i CROSS JOIN LATERAL (SELECT i.id) d WHERE i.id=$1"),
    ))
    for expected, args, typ, sql in cases:
        head = f"CREATE FUNCTION supplied({args}) RETURNS {typ} LANGUAGE sql"
        yield expected, f"{head} AS $$ {sql} $$"
        yield expected, f"{head} BEGIN ATOMIC {sql}; END"


def typed(sql, schema):
    result = invoke(["--postgres-typed", "--schema", str(schema)], stdin=sql)
    assert result.returncode == 0, (sql, result.stderr)
    entry, = json.loads(result.stdout)["statements"]
    return entry


def pair(sql):
    group = "derived" if sql.startswith("SELECT") else "cte"
    schema = ROOT / f"fixtures/{group}_contract/schema.json"
    source = typed(sql, schema)
    canonical = typed(source["canonical"], schema)
    for field in ("ast", "canonical", "static"):
        assert source[field] == canonical[field], (sql, field, source[field], canonical[field])
    for text in (sql, source["canonical"]):
        result = invoke(["--assurance", "checked", "--schema", str(schema)], stdin=text)
        checked = json.loads(result.stdout)
        assert result.returncode == EXIT_CODES[checked["status"]], (text, checked)
        yield text, source["static"], checked


def describe(conn, sql):
    with conn.transaction(force_rollback=True):
        result = conn.pgconn.prepare(b"", sql.encode())
        if result.status == pq.ExecStatus.FATAL_ERROR:
            return result.error_field(pq.DiagnosticField.SQLSTATE).decode(), []
        assert result.status == pq.ExecStatus.COMMAND_OK, (sql, result.error_message)
        desc = conn.pgconn.describe_prepared(b"")
        assert desc.status == pq.ExecStatus.COMMAND_OK, (sql, desc.error_message)
        return "00000", [(desc.fname(i).decode(), desc.ftype(i), desc.fmod(i)) for i in range(desc.nfields)]


def state(conn, sql):
    try:
        with conn.transaction(force_rollback=True):
            conn.execute(sql)
    except psycopg.Error as error:
        return error.sqlstate
    return "00000"


def verify(conn):
    for sql in VALID + BLOCKED + UNREFERENCED + tuple(CONDITIONAL):
        plan = CONDITIONAL.get(sql, "0A000" if sql in BLOCKED else "00000")
        for text, report, checked in pair(sql):
            assert report["status"] == "valid" and report["profile"] == PROFILE, (text, report)
            assert checked["status"] == "checked", (text, checked)
            columns = report["outputColumns"]
            expected = [(c["name"], TYPES[c["type"]], -1) for c in columns]
            assert describe(conn, text) == ("00000", expected), (text, expected)
            assert state(conn, "EXPLAIN (COSTS OFF) " + text) == plan, (text, plan)
            if "LEFT JOIN LATERAL" in sql and "SELECT d.*" in sql:
                assert [c["nullable"] for c in columns] == [True, True], columns
                assert report["outputCollations"] == [None, "default"], report
            if sql in BLOCKED and sql.endswith("SELECT * FROM c"):
                assert columns == [{"name": "id", "type": "int32", "nullable": True}], columns
            for item in (report, checked):
                if sql in VALID:
                    assert "lockingPlan" not in item, (text, item)
                    continue
                if sql in CONDITIONAL:
                    assert item["lockingPlan"] == {"status": "conditional", "possibleSqlstate": "0A000"}, item
                    assert any("outer join reduction" in c for c in item["externalConditions"]), item
                    continue
                kind = "blocked" if sql in BLOCKED else "unreferenced"
                assert item["lockingPlan"] == {"status": kind, "sqlstate": plan}, (text, item)
                condition = "0A000" if sql in BLOCKED else "unused"
                assert any(condition in c for c in item["externalConditions"]), (text, item)
    for expected, sql in ANALYSIS_ERRORS:
        for text, report, checked in pair(sql):
            assert describe(conn, text) == (expected, []), (text, expected)
            assert report["status"] == "invalid" and checked["status"] == "rejected", (text, report, checked)
            for item in (report, checked):
                assert item["profile"] == PROFILE and item["diagnostic"]["code"] == "postgresql." + expected, item
                assert "lockingPlan" not in item and "outputColumns" not in item, item
    for code, sql in WHOLE_ROW_GUARDS:
        for text, report, _ in pair(sql):
            # An empty database lacks the candidate. A table-only descriptor
            # leaves open the possibility of a function taking the whole row.
            assert describe(conn, text) == ("42703", []), text
            assert report["status"] == "unsupported" and report["diagnostic"]["code"] == code, (text, report)
    for expected, sql in bodies():
        for text, report, checked in pair(sql):
            assert report["profile"] == "sqlean-pg16-routine-body-v0.1", (text, report)
            assert state(conn, text) == expected, (text, expected)
            if expected == "00000":
                assert report["status"] == "valid" and checked["status"] == "checked", (text, report, checked)
            else:
                assert report["status"] == "invalid" and checked["status"] == "rejected", (text, report, checked)
                for item in (report, checked):
                    assert item["diagnostic"]["code"] == "postgresql." + expected, item


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg:
        with psycopg.connect(host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1],
                             dbname="postgres", autocommit=True) as conn, conn.transaction(force_rollback=True):
            assert conn.info.server_version == 160015
            conn.execute("CREATE TABLE public.items(id integer NOT NULL,score integer,name text NOT NULL)")
            conn.execute("CREATE TABLE public.labels(id integer NOT NULL,category text NOT NULL)")
            verify(conn)
    print(f"PASS PostgreSQL 16.15 supplied derived queries, both forms, {len(VALID)} ordinary, "
          f"{len(BLOCKED)} planning errors, {len(UNREFERENCED)} unused locks, {len(ANALYSIS_ERRORS)} analysis errors, "
          f"{len(CONDITIONAL)} conditional plans, {len(WHOLE_ROW_GUARDS)} metadata guards, {len(list(bodies()))} SQL body creation checks")


if __name__ == "__main__":
    main()
