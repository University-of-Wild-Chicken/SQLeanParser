#!/usr/bin/env python3
"""Compare PL/pgSQL datum targets and row-producing loop commands with PostgreSQL 16."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT
from check_create_schema_cli import native
from check_postgresql_cli import connection
from check_foreign_tables_cli import bootstrap as foreign_bootstrap, snapshot as foreign_snapshot
from check_session_guc_cli import seed as settings_snapshot
from check_prepared_materialization_cli import canon, invoke


def controls():
    record = "DECLARE r record; BEGIN SELECT 0 AS n INTO r; "
    yield "repeated DECLARE", "DECLARE DECLARE v int := 2; DECLARE BEGIN ASSERT v=2;", None
    yield "current diagnostics field", ("DECLARE r record; BEGIN SELECT 0::bigint AS n INTO r; PERFORM 1; "
            "GET CURRENT DIAGNOSTICS r.n=ROW_COUNT; ASSERT r.n=1;"), None
    yield "stacked diagnostics field", ("DECLARE r record; BEGIN SELECT ''::text AS msg INTO r; "
            "BEGIN RAISE EXCEPTION 'message'; EXCEPTION WHEN OTHERS THEN "
            "GET STACKED DIAGNOSTICS r.msg:=MESSAGE_TEXT; ASSERT r.msg='message'; END;"), None
    yield "fetch into field and scalar", ("DECLARE r record; v int; c CURSOR FOR SELECT 7, 3; "
            "BEGIN SELECT 0 AS n INTO r; OPEN c; FETCH NEXT FROM c INTO r.n,v; "
            "ASSERT r.n=7 AND v=3; FETCH FROM c INTO r.n,v; ASSERT r.n IS NULL AND v IS NULL AND NOT FOUND; CLOSE c;"), None
    yield "select field loop", record+"FOR r.n IN SELECT 1 LOOP ASSERT r.n=1; END LOOP;", None
    yield "foreach field", record+"FOREACH r.n IN ARRAY ARRAY[1,2] LOOP ASSERT r.n>0; END LOOP; ASSERT r.n=2;", None
    yield "field scalar dynamic INTO", ("DECLARE r record; v int; BEGIN SELECT 0 AS n INTO r; "
            "EXECUTE 'SELECT $1, $2' USING 4,7 INTO STRICT r.n,v; ASSERT r.n=4 AND v=7;"), None
    yield "field INTO before USING", record+"EXECUTE 'SELECT $1' INTO r.n USING 6; ASSERT r.n=6;", None
    yield "dynamic FOR field", record+"FOR r.n IN EXECUTE 'SELECT $1' USING 9 LOOP ASSERT r.n=9; END LOOP;", None
    yield "plan FOR field", ("DECLARE r record; BEGIN SELECT ''::text AS plan INTO r; "
            "FOR r.plan IN EXPLAIN (COSTS OFF) SELECT 1 LOOP ASSERT r.plan='Result'; END LOOP;"), None
    yield "update scalar", ("DECLARE x int; BEGIN FOR x IN UPDATE src SET num=num+1 RETURNING num "
            "LOOP ASSERT x=2; END LOOP; ASSERT FOUND;"), None
    yield "update record", ("DECLARE r record; BEGIN FOR r IN UPDATE src SET num=num+1 RETURNING num "
            "LOOP ASSERT r.num=2; END LOOP; ASSERT FOUND;"), None
    yield "insert field", record+"FOR r.n IN INSERT INTO src VALUES(9) RETURNING num LOOP ASSERT r.n=9; END LOOP;", None
    yield "delete field", record+"FOR r.n IN DELETE FROM src RETURNING num LOOP ASSERT r.n=1; END LOOP;", None
    yield "update without returning", "DECLARE x int; BEGIN FOR x IN UPDATE src SET num=0 LOOP NULL; END LOOP;", "42P11"
    yield "diagnostics absent field", record+"GET DIAGNOSTICS r.absent=ROW_COUNT;", "42703"
    yield "foreach absent field", record+"FOREACH r.absent IN ARRAY ARRAY[1] LOOP NULL; END LOOP;", "42703"
    yield "dynamic INTO absent field", record+"EXECUTE 'SELECT 1' INTO r.absent;", "42703"
    yield "fetch absent field", ("DECLARE r record; c CURSOR FOR SELECT 7; BEGIN SELECT 0 AS n INTO r; "
            "OPEN c; FETCH FROM c INTO r.absent;"), "42703"

    yield "declared updating cursor", ("DECLARE x int; c CURSOR FOR UPDATE src SET num=num+1 RETURNING num; "
            "BEGIN OPEN c; FETCH c INTO x; ASSERT x=2; CLOSE c;"), None
    yield "declared cursor arguments", ("DECLARE x int; c CURSOR(v int) IS INSERT INTO src VALUES(v) RETURNING num; "
            "BEGIN OPEN c(4); FETCH c INTO x; ASSERT x=4; CLOSE c;"), None
    yield "declared unused command", "DECLARE c CURSOR FOR UPDATE src SET num=num+1; BEGIN NULL;", None
    yield "declared nonrow OPEN", "DECLARE c CURSOR FOR UPDATE src SET num=0; BEGIN OPEN c;", "42P11"
    yield "declared nonrow FOR", "DECLARE c CURSOR FOR UPDATE src SET num=0; BEGIN FOR r IN c LOOP NULL; END LOOP;", "42P11"
    yield "declared plan", ("DECLARE x text; c CURSOR FOR EXPLAIN (COSTS OFF) SELECT 1; "
            "BEGIN OPEN c; FETCH c INTO x; ASSERT x='Result'; CLOSE c;"), None
    yield "anonymous cursor update", ("DECLARE x int; c refcursor; BEGIN OPEN c FOR UPDATE src SET num=num+1 RETURNING num; "
            "FETCH c INTO x; ASSERT x=2; CLOSE c;"), None
    yield "dynamic cursor mutation", ("DECLARE x int; c refcursor; BEGIN OPEN c FOR EXECUTE 'UPDATE src SET num=$1 RETURNING num' USING 9; "
            "FETCH c INTO x; ASSERT x=9; CLOSE c;"), None
    yield "dynamic nonrow OPEN", ("DECLARE c refcursor; BEGIN OPEN c FOR EXECUTE 'DELETE FROM src';"), "42P11"
    yield "WITH write loop", ("DECLARE x int; BEGIN FOR x IN WITH a AS (SELECT 1 AS v) "
            "UPDATE src SET num=3 RETURNING num LOOP ASSERT x=3; END LOOP;"), None
    yield "SHOW loop", "DECLARE x text; BEGIN FOR x IN SHOW client_encoding LOOP ASSERT x IS NOT NULL; END LOOP;", None
    yield "SHOW cursor", ("DECLARE x text; c CURSOR FOR SHOW client_encoding; "
            "BEGIN OPEN c; FETCH c INTO x; ASSERT x IS NOT NULL; CLOSE c;"), None

    yield "constant record declaration", "DECLARE r CONSTANT record; BEGIN NULL;", None
    yield "constant record diagnostics", "DECLARE r CONSTANT record; BEGIN GET DIAGNOSTICS r.n=ROW_COUNT;", "22005"
    yield "constant record field assignment", "DECLARE r CONSTANT record; BEGIN r.n:=1;", "22005"
    yield "constant record iteration", "DECLARE r CONSTANT record; BEGIN FOREACH r.n IN ARRAY ARRAY[1] LOOP NULL; END LOOP;", "22005"

    yield "qualified bound cursor", ("<<b>> DECLARE c CURSOR FOR SELECT 7; x int; "
            "BEGIN OPEN b.c; FETCH b.c INTO x; ASSERT x=7; CLOSE b.c;"), None
    yield "qualified unbound cursor", ("<<b>> DECLARE c refcursor; x int; "
            "BEGIN OPEN b.c FOR SELECT 8; FETCH b.c INTO x; ASSERT x=8; CLOSE b.c;"), None
    yield "record cursor field", "DECLARE r record; BEGIN OPEN r.c;", "42804"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sqlean", type=Path, default=ROOT/".lake/build/bin/sqlean")
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    binary = args.sqlean.resolve()
    count = 0
    with connection(args) as pg, TemporaryDirectory() as td:
        native(pg, "CREATE TABLE src(num integer); INSERT INTO src VALUES(1)")
        schema = Path(td)/"schema.json"
        catalog = {"tables": [{"name": "src", "columns": [{"name":"num","type":"int","nullable":True}]}]}
        settings = settings_snapshot(pg)
        for name, body, state in controls():
            metadata = dict(catalog,sessionSettings=settings) if "SHOW" in body else catalog
            schema.write_text(json.dumps(metadata))
            sql = "DO $$"+body+" END$$"
            for text in (sql, canon(binary, sql)):
                result = invoke(binary, ["--assurance","contract","--schema",str(schema)], text)
                report = json.loads(result.stdout)
                if state:
                    assert (report["status"],report.get("diagnostic",{}).get("code")) == ("invalid","postgresql."+state), (name,text,report)
                else:
                    assert report["status"] == "valid", (name,text,report)
                native(pg, "BEGIN; "+text+"; ROLLBACK", state)
                count += 1
        foreign_bootstrap(pg)
        foreign,tables = foreign_snapshot(pg,"sqlean_test")
        schema.write_text(json.dumps({"tables":[],"foreignState":foreign,"foreignTableState":tables}))
        for server,state in [("loopback",None),("absent","42704")]:
            sql = "DO $$BEGIN IMPORT FOREIGN SCHEMA origin LIMIT TO (rows) FROM SERVER "+server+" INTO limited; END$$"
            for text in (sql,canon(binary,sql)):
                report = json.loads(invoke(binary,["--assurance","contract","--schema",str(schema)],text).stdout)
                assert report["status"] == ("invalid" if state else "valid"), (sql,report)
                observed = native(pg,"BEGIN; SET LOCAL search_path=app; "+text+"; SELECT count(*) FROM "
                     "information_schema.foreign_tables WHERE foreign_table_schema='limited' AND foreign_table_name='rows'; ROLLBACK",state)
                if not state:
                    assert observed == "1", (text,observed)
                count += 1
    print(f"PASS: {count} source/canonical PL datum, cursor and loop source comparisons on PostgreSQL 16.15")


if __name__ == "__main__":
    main()
