#!/usr/bin/env python3
"""Replay PostgreSQL FETCH, OFFSET and peer-group behavior on the public parser."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXIT_CODES
from check_create_schema_cli import native
from check_postgresql_cli import connection
from check_postgresql_raw_actions_cli import compile_oracle, oracle
from check_prepared_materialization_cli import canon, invoke

PREFIX = "SELECT i FROM seq ORDER BY i "
POSITIVE = [
    ("FETCH FIRST ROW ONLY", [1]),
    ("FETCH NEXT ROWS ONLY", [1]),
    ("FETCH NEXT 2 ROWS ONLY", [1, 1]),
    ("FETCH FIRST (1+1) ROWS ONLY", [1, 1]),
    ("FETCH FIRST +2 ROW ONLY", [1, 1]),
    ("FETCH FIRST ROW WITH TIES", [1, 1, 1]),
    ("FETCH NEXT 2 ROWS WITH TIES", [1, 1, 1]),
    ("FETCH NEXT 4 ROWS WITH TIES", [1, 1, 1, 2, 2]),
    ("FETCH NEXT 0 ROWS WITH TIES", []),
    ("OFFSET 1 ROW FETCH NEXT ROW WITH TIES", [1, 1]),
    ("FETCH NEXT ROW WITH TIES OFFSET 3 ROWS", [2, 2]),
    ("OFFSET (1+2) ROWS FETCH NEXT (2-1) ROWS ONLY", [2]),
    ("OFFSET 1 ROW", [1, 1, 2, 2, 3]),
    ("LIMIT 1 OFFSET 1 ROWS", [1]),
    ("OFFSET 3 ROW LIMIT 4", [2, 2, 3]),
]
INVALID = [
    "SELECT i FROM seq FETCH FIRST 2 ROWS WITH TIES",
    PREFIX + "FOR UPDATE SKIP LOCKED FETCH FIRST ROW WITH TIES",
    PREFIX + "FETCH FIRST 2 ROWS WITH TIES FOR UPDATE SKIP LOCKED",
    PREFIX + "FETCH FIRST 1+2 ROWS ONLY",
    PREFIX + "OFFSET 1+2 ROWS",
    PREFIX + "FETCH NEXT -i ROWS ONLY",
    PREFIX + "FETCH FIRST ROWS",
    PREFIX + "FETCH 3 ROWS ONLY",
]

# insertSelectOptions combines clauses across parentheses, but stops at a
# set operation. A SELECT nested in a CTE has an independent sort/limit.
NESTED = [
    ("(SELECT i FROM seq LIMIT 4) ORDER BY i", [1, 1, 1, 2]),
    ("(SELECT i FROM seq ORDER BY i) FETCH FIRST 2 ROWS WITH TIES", [1, 1, 1]),
    ("((SELECT i FROM seq OFFSET 3) LIMIT 2) ORDER BY i", [2, 2]),
    ("(SELECT i FROM seq ORDER BY i LIMIT ALL) OFFSET 4", [2, 3]),
    ("(TABLE ONLY seq ORDER BY i) LIMIT 2", [1, 1]),
    ("(TABLE ONLY (seq) LIMIT 4) ORDER BY i DESC", [3, 2, 2, 1]),
    ("(SELECT 4 LIMIT 1) UNION ALL (SELECT 2 LIMIT 1) ORDER BY 1 LIMIT 1", [2]),
    ("WITH a AS (SELECT i FROM seq LIMIT 2) (SELECT 1 ORDER BY 1) LIMIT 1", [1]),
]
DUPLICATES = [
    "(SELECT 1 ORDER BY 1) ORDER BY 1",
    "(SELECT 1 OFFSET 1) OFFSET 2",
    "((SELECT 1 LIMIT ALL) ORDER BY 1) FETCH FIRST ROW ONLY",
    "(SELECT 1 ORDER BY 1 FETCH FIRST ROW WITH TIES) OFFSET 1",
    "WITH a AS (SELECT 1) (WITH b AS (SELECT 2) SELECT 1)",
    "SELECT EXISTS ((SELECT 1 LIMIT 1) LIMIT 2)",
    "((SELECT 1 ORDER BY 1) FOR UPDATE SKIP LOCKED) FETCH FIRST ROW WITH TIES",
]


def check_nested(pg, exe, schema, bins, directory):
    positive = [sql for sql, _ in NESTED]
    canonical = [canon(exe, sql) for sql in positive]
    _, states = oracle(pg, compile_oracle(bins, directory), positive + canonical + DUPLICATES)
    for (sql, expected), rendered in zip(NESTED, canonical, strict=True):
        assert canon(exe, rendered) == rendered
        for spelling in (sql, rendered):
            assert states[spelling] == "00000"
            assert list(map(int, native(pg, spelling).splitlines())) == expected, spelling
            result = json.loads(invoke(exe, ["--schema", str(schema), "--postgres-typed"], spelling).stdout)
            item, = result["statements"]
            assert item["static"]["status"] == "valid", (spelling, item["static"])
    for sql in DUPLICATES:
        assert states[sql] == "42601", (sql, states[sql])
        result = json.loads(invoke(exe, ["--postgres-typed"], sql).stdout)
        if result["status"] == "typed":
            result = result["statements"][0]["static"]
            assert result["status"] == "invalid"
        else:
            assert result["status"] == "grammar-rejected"
        assert result["diagnostic"]["code"] == "postgresql.42601", (sql, result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sqlean", type=Path, default=ROOT/".lake/build/bin/sqlean")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    exe = args.sqlean.resolve()
    with connection(args) as pg, TemporaryDirectory() as directory:
        schema = Path(directory)/"schema.json"
        schema.write_text(json.dumps({"tables":[{"name":"seq","columns":[{"name":"i","type":"INTEGER","nullable":False}]}]}))
        native(pg, "CREATE TABLE seq(i integer NOT NULL); INSERT INTO seq VALUES (1),(3),(1),(2),(2),(1)")
        check_nested(pg, exe, schema, Path(args.local_bin).resolve(), Path(directory))
        for suffix, expected in POSITIVE:
            sql = PREFIX + suffix
            canonical = canon(exe, sql)
            assert canon(exe,canonical) == canonical, sql
            for text in (sql, canonical):
                for tier in ("checked", "contract"):
                    p = invoke(exe, ["--schema",str(schema),"--assurance",tier],text)
                    doc = json.loads(p.stdout)
                    status = "valid" if tier=="contract" else "checked"
                    assert (doc["status"],p.returncode)==(status,EXIT_CODES[status]), (text,doc)
                    assert doc["outputColumns"][0]["name"]=="i", (text,doc)
                rows = [int(n) for n in native(pg,text).splitlines()]
                assert rows==expected, (text,rows,expected)
            explain = "EXPLAIN (COSTS OFF) " + sql
            assert canon(exe,canon(exe,explain)) == canon(exe,explain)
            assert native(pg,explain), explain
        for sql in INVALID:
            native(pg, sql, "42601")
            p=invoke(exe, ["--postgres"],sql)
            assert p.returncode==1, (sql,p.stdout)
        sql=PREFIX+"OFFSET $1 ROWS FETCH NEXT $2 ROWS WITH TIES"
        canonical=canon(exe,sql)
        for text in (sql,canonical):
            actual=native(pg, "PREPARE bounded(int,int) AS "+text+"; EXECUTE bounded(3,1)")
            assert actual.splitlines()==["2","2"], (text,actual)
        for text in (PREFIX+"FETCH FIRST -1 ROW ONLY",canon(exe,PREFIX+"FETCH FIRST -1 ROW ONLY")):
            native(pg,text,"2201W")
    print(f"PASS: {2*len(NESTED)} parenthesized query forms, {len(DUPLICATES)} conflicting clause refutations, {2*len(POSITIVE)} source/canonical FETCH and OFFSET queries, {len(INVALID)} syntax refutations, "
          "negative row counts, EXPLAIN and parameter order")

if __name__=="__main__":
    main()
