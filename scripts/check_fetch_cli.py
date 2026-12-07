#!/usr/bin/env python3
"""Replay PostgreSQL FETCH, OFFSET and peer-group behavior on the public parser."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXIT_CODES
from check_create_schema_cli import native
from check_postgresql_cli import connection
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
    print(f"PASS: {2*len(POSITIVE)} source/canonical FETCH and OFFSET queries, {len(INVALID)} syntax refutations, "
          "negative row counts, EXPLAIN and parameter order")

if __name__=="__main__":
    main()
