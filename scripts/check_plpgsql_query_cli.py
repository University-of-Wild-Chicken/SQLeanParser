#!/usr/bin/env python3
"""Compare table-backed PL/pgSQL row binding, assignment and control flow with PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def function(args, returns, body):
    return f"CREATE FUNCTION f({args}) RETURNS {returns} LANGUAGE plpgsql AS " + "$$" + body + "$$"


def report(path, sql, status="valid", reason=None):
    r = invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
    if not r.stdout.strip():
        raise AssertionError((sql, r.returncode, r.stderr))
    doc = json.loads(r.stdout)
    assert (r.returncode,doc["status"]) == (EXIT_CODES[status],status), (sql,doc,r.stderr)
    if reason:
        assert reason == doc["diagnostic"]["code"], (sql,doc)
    return doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    sets = "SETOF integer"
    with connection(args) as psql, tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"catalog.json"
        path.write_text(json.dumps({"tables":[{"schema":"public","name":"samples","exposeUnqualified":True,"columns":[
            {"name":"id","type":"int","nullable":False},{"name":"reading","type":"int","nullable":True}]}]}))
        assert int(native(psql,"SHOW server_version_num")) // 10000 == 16
        native(psql,"CREATE TABLE public.samples(id int NOT NULL, reading int); INSERT INTO public.samples VALUES (1,10),(2,NULL),(3,30);")
        pairs = [
          (function("n int",sets,"BEGIN RETURN QUERY SELECT s.id+$1 FROM public.samples AS s WHERE s.id>=f.n ORDER BY s.id; END"),
           "SELECT array_agg(i) FROM f(2) i","{4,5}"),
          (function("n int",sets,"DECLARE n int := 100; BEGIN RETURN QUERY SELECT n+$1+f.n+s.id FROM samples s ORDER BY s.id; END"),
           "SELECT array_agg(i) FROM f(2) i","{105,106,107}"),
          (function("id int",sets,"BEGIN RETURN QUERY SELECT s.id AS id FROM samples s WHERE s.id>$1 ORDER BY id DESC; END"),
           "SELECT array_agg(i) FROM f(1) i","{3,2}"),
          (function("",sets,"BEGIN RETURN QUERY SELECT reading FROM samples s ORDER BY s.id; END"),
           "SELECT array_agg(i) FROM f() i","{10,NULL,30}"),
          (function("n int","integer","DECLARE a int; b int; total int := 0; BEGIN "
                    "<<rows>> FOR a,b IN SELECT s.id,s.reading FROM samples s WHERE s.id >= n ORDER BY s.id LOOP "
                    "CONTINUE rows WHEN b IS NULL; total := total+a+b; END LOOP rows; RETURN total; END"),
           "SELECT f(1),f(2),f(8)","44|33|0"),
          (function("","integer","DECLARE x int := 8; BEGIN FOR x IN SELECT s.id FROM samples s WHERE false LOOP "
                    "RETURN 100; END LOOP; IF NOT found AND x IS NULL THEN RETURN 7; END IF; RETURN 99; END"),
           "SELECT f()","7"),
          (function("n int","integer","DECLARE v int; BEGIN SELECT reading INTO v FROM samples AS s WHERE s.id>=n ORDER BY s.id; RETURN v; END"),
           "SELECT f(1),f(2) IS NULL,f(10) IS NULL","10|t|t"),
          (function("n int","integer","DECLARE v int NOT NULL := 0; BEGIN SELECT INTO STRICT v s.id FROM samples s WHERE s.id>=n; RETURN v; END"),
           "SELECT f(3)","3"),
          (function("id int",sets,'DECLARE "$1" int := 10; BEGIN RETURN QUERY SELECT s.id+$1+f.id FROM samples s ORDER BY s.id; END'),
           "SELECT array_agg(i) FROM f(2) i","{13,14,15}"),
          (function("n int","integer","BEGIN FOR $1 IN SELECT s.id FROM samples s ORDER BY s.id LOOP NULL;END LOOP;RETURN f.n;END"),
           "SELECT f(11)","3"),
          (function("",sets,"DECLARE x int := 1; BEGIN RETURN QUERY SELECT x+1 WHERE x=1; END"),
           "SELECT array_agg(i) FROM f() i","{2}"),
          (function("","integer","DECLARE x int; BEGIN SELECT 7 INTO STRICT x; RETURN x; END"),"SELECT f()","7")
        ]
        for sql,query,expected in pairs:
            for spelling in (sql,canonical(sql)):
                report(path,spelling)
                assert native(psql, "BEGIN;" + spelling + ";" + query + ";ROLLBACK;") == expected, (sql,query,expected)
        strict = pairs[7][0]
        for spelling in (strict,canonical(strict)):
            for input_,code in [(9,"P0002"),(1,"P0003")]:
                native(psql,"BEGIN;" + spelling + f"; SELECT f({input_});",code)
        controls = [
          (function("id int",sets,"BEGIN RETURN QUERY SELECT id FROM samples; END"),"invalid","postgresql.42702","SELECT * FROM f(2)","42702"),
          (function("id int",sets,"BEGIN RETURN QUERY SELECT f.id FROM samples f; END"),"invalid","postgresql.42702","SELECT * FROM f(2)","42702"),
          (function("samples int",sets,"BEGIN RETURN QUERY SELECT samples FROM samples; END"),"invalid","postgresql.42702","SELECT * FROM f(2)","42702"),
          (function("int",sets,"BEGIN RETURN QUERY SELECT $2 FROM samples; END"),"invalid","postgresql.42P02","SELECT * FROM f(2)","42P02"),
          (function("",sets,"BEGIN RETURN QUERY SELECT * FROM samples; END"),"invalid","plpgsql_return_query_type","SELECT * FROM f()","42804"),
          (function("",sets,"BEGIN RETURN QUERY SELECT reading::bigint FROM samples; END"),"invalid","plpgsql_return_query_type","SELECT * FROM f()","42804"),
          (function("","integer","DECLARE x CONSTANT int := 0; BEGIN SELECT id INTO x FROM samples; RETURN x; END"),
           "invalid","plpgsql_constant","SELECT f()","22005"),
          (function("","integer","BEGIN FOR missing IN SELECT id FROM samples LOOP NULL;END LOOP;RETURN 1;END"),
           "invalid","plpgsql_query_target","SELECT f()","42601"),
          (function("","integer","DECLARE x int NOT NULL := 0; BEGIN FOR x IN SELECT id FROM samples WHERE false LOOP NULL; END LOOP; RETURN x; END"),
           "unsupported","plpgsql_query_null","SELECT f()","22004"),
          (function("","integer","DECLARE x int; BEGIN FOR x IN SELECT id FROM samples WHERE false LOOP RETURN x; END LOOP; END"),
           "unsupported","routine_plpgsql_fallthrough","SELECT f()","2F005"),
          (function("","integer","DECLARE x int NOT NULL := 0; BEGIN SELECT reading INTO STRICT x FROM samples WHERE id=2; RETURN x; END"),
           "unsupported","plpgsql_query_null","SELECT f()","22004"),
        ]
        for sql,status,reason,query,code in controls:
            for spelling in (sql,canonical(sql)):
                report(path,spelling,status,reason)
                native(psql,"BEGIN;"+spelling+";"+query+";",code)
        multi = function("","integer","DECLARE x int; BEGIN FOR x IN SELECT id,reading FROM samples ORDER BY id LOOP NULL;END LOOP;RETURN x;END")
        report(path,multi,"unsupported","plpgsql_query_width")
        assert native(psql,"BEGIN;"+multi+";SELECT f();ROLLBACK;") == "3"
        joined = function("",sets,"BEGIN RETURN QUERY SELECT a.id FROM samples a JOIN samples b ON a.id=b.id ORDER BY a.id; END")
        for ddl in (joined, canonical(joined)):
            report(path,ddl)
            assert native(psql,"BEGIN;"+ddl+";SELECT array_agg(i) FROM f() i;ROLLBACK;") == "{1,2,3}"
        bound_join = function("threshold int",sets,"BEGIN RETURN QUERY SELECT a.id FROM samples a "
            "JOIN samples b ON a.id=b.id AND a.id>threshold ORDER BY a.id; END")
        for ddl in (bound_join, canonical(bound_join)):
            report(path,ddl,"unsupported")
            assert native(psql,"BEGIN;"+ddl+";SELECT array_agg(i) FROM f(1) i;ROLLBACK;") == "{2,3}"
        do = "DO $$DECLARE x int; BEGIN SELECT id INTO STRICT x FROM samples WHERE id=1; ASSERT x=1; END$$"
        for spelling in (do,canonical(do)):
            assert report(path,spelling)["profile"] == "sqlean-pg16-plpgsql-block-v0.1"
            native(psql,spelling)
    print(f"Passed {len(pairs)} original/canonical PL/pgSQL routine call pairs and a table-backed DO block, "
          f"{len(controls)} native SQLSTATE pairs, STRICT empty/multiple-row outcomes, and two profile boundaries.")


if __name__ == "__main__":
    main()
