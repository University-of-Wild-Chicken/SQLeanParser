#!/usr/bin/env python3
"""Check embedded static DML name resolution, writable destinations and row effects."""
import argparse
import json
from pathlib import Path
import tempfile

from check_plpgsql_body_corpus import SOURCE, SOURCE_SHA256, statements
import hashlib

from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    with connection(parser.parse_args()) as pg, tempfile.TemporaryDirectory() as folder:
        version = int(native(pg, "SHOW server_version_num"))
        assert version // 10000 == 16
        schema = Path(folder) / "catalog.json"
        schema.write_text(json.dumps({"tables": [{"schema": "public", "name": "samples", "exposeUnqualified": True,
            "columns": [{"name": "id", "type": "int", "nullable": False},
                        {"name": "v", "type": "int", "nullable": True}]}]}))
        native(pg, "CREATE TABLE samples(id integer NOT NULL, v integer DEFAULT 5);"
                   "INSERT INTO samples VALUES (1,10),(2,20)")
        def fn(body, args="n int", typ="int"):
            return function(args, typ, body)
        cases = [
            (fn("DECLARE x int; BEGIN INSERT INTO samples(id,v) VALUES(n,n+1) RETURNING v INTO x; RETURN x; END"),
             "SELECT f(5); SELECT v FROM samples WHERE id=5", "6\n6"),
            (fn("DECLARE x int; BEGIN INSERT INTO samples(id,v) VALUES(id,DEFAULT) RETURNING samples.v INTO STRICT x; RETURN x; END","id int"),
             "SELECT f(5); SELECT v FROM samples WHERE id=5", "5\n5"),
            (fn("DECLARE x int; BEGIN UPDATE public.samples AS s SET v=s.v+$1 WHERE s.id=f.n RETURNING s.v INTO x; RETURN x; END"),
             "SELECT f(1); SELECT v FROM samples WHERE id=1", "11\n11"),
            (fn("BEGIN DELETE FROM samples AS s WHERE s.id=n; IF FOUND THEN RETURN 1; END IF; RETURN 0; END"),
             "SELECT f(1),f(8); SELECT count(*) FROM samples", "1|0\n1"),
            (fn("DECLARE r record; BEGIN DELETE FROM samples WHERE id=n RETURNING * INTO STRICT r; RETURN r.v; END"),
             "SELECT f(2); SELECT count(*) FROM samples","20\n1"),
            (fn("DECLARE x int; y int; BEGIN UPDATE samples SET v=7 WHERE id=n RETURNING v,id INTO x,y; RETURN x+y; END"),
             "SELECT f(2); SELECT v FROM samples WHERE id=2","9\n7"),
            (fn("DECLARE x int := 9; BEGIN UPDATE samples SET v=0 WHERE id=n RETURNING v INTO x; IF x IS NULL THEN RETURN 8; END IF; RETURN x; END"),
             "SELECT f(8)","8"),
            (fn("DECLARE r record; BEGIN UPDATE samples SET v=10 WHERE id=n RETURNING f.n AS picked INTO r; RETURN r.picked; END"),
             "SELECT f(1)","1"),
            (fn("DECLARE r record; BEGIN INSERT INTO samples VALUES(n,20) RETURNING n INTO r; RETURN r.n; END"),
             "SELECT f(3)","3"),
            (fn("DECLARE row_total bigint; BEGIN INSERT INTO samples VALUES(8,16),(9,18); GET DIAGNOSTICS row_total=ROW_COUNT; RETURN row_total; END",typ="bigint"),
             "SELECT f(0); SELECT count(*) FROM samples","2\n4"),
        ]
        # CASE functions execute inside a transaction that always rolls back writes.
        for sql, query, expected in cases:
            for spelling in (sql, canonical(sql)):
                report(schema, spelling)
                assert native(pg, "BEGIN;" + spelling + ";" + query + ";ROLLBACK") == expected, (spelling, query)
        errors = [
            (fn("DECLARE x int; BEGIN UPDATE samples SET v=id RETURNING v INTO x; RETURN x; END", "id int"),
             "SELECT f(1)", "invalid", "postgresql.42702", "42702"),
            (fn("DECLARE x int; BEGIN DELETE FROM samples WHERE v=id RETURNING v INTO x; RETURN x; END", "id int"),
             "SELECT f(1)", "invalid", "postgresql.42702", "42702"),
            (fn("DECLARE x int; BEGIN INSERT INTO samples VALUES(n,n) RETURNING id INTO x; RETURN x; END", "id int,n int"),
             "SELECT f(1,2)", "invalid", "postgresql.42702", "42702"),
            (fn("BEGIN DELETE FROM samples RETURNING v; RETURN 1; END"),
             "SELECT f(0)", "invalid", "postgresql.42601", "42601"),
            (fn("DECLARE x int; BEGIN DELETE FROM samples WHERE id=n INTO x; RETURN x; END"),
             "SELECT f(1)", "invalid", "postgresql.42601", "42601"),
            (fn("BEGIN UPDATE samples SET v=$2; RETURN 1; END"),
             "SELECT f(0)", "invalid", "postgresql.42P02", "42P02"),
            (fn("DECLARE x int; BEGIN UPDATE samples SET v=4 RETURNING v INTO x; RETURN x; END"),
             "SELECT f(0)", "valid", None, "P0003"),
            (fn("DECLARE x int; BEGIN DELETE FROM samples WHERE id=n RETURNING v INTO STRICT x; RETURN x; END"),
             "SELECT f(99)", "valid", None, "P0002"),
            (fn("BEGIN INSERT INTO samples VALUES(NULL,4); RETURN 1; END"),
             "SELECT f(0)", "valid", None, "23502"),
        ]
        for sql, query, status, reason, state in errors:
            for spelling in (sql, canonical(sql)):
                report(schema, spelling, status, reason)
                native(pg, "BEGIN;" + spelling + ";" + query, state)
        block = ("DO $$DECLARE x int; BEGIN INSERT INTO samples VALUES(8,16) RETURNING v INTO x;"
                 "ASSERT x=16; END$$")
        for spelling in (block, canonical(block)):
            report(schema, spelling)
            assert native(pg, "BEGIN;" + spelling + ";SELECT v FROM samples WHERE id=8;ROLLBACK") == "16"
        upstream = SOURCE.read_bytes()
        assert hashlib.sha256(upstream).hexdigest() == SOURCE_SHA256
        native(pg, "CREATE TABLE found_test_tbl(a int); CREATE TABLE perform_test(a int,b int); CREATE TABLE foo(f1 int,f2 int)")
        metadata = [{"name": table, "columns": [{"name": c, "type": "int", "nullable": True} for c in columns]}
                    for table, columns in [("found_test_tbl", ["a"]), ("perform_test", ["a","b"]), ("foo", ["f1","f2"])]]
        schema.write_text(json.dumps({"tables": metadata}))
        # Exact upstream statements include the implicit strictness failure for
        # a two-row INSERT RETURNING INTO, which is deferred until invocation.
        fixture = {i: sql for i, _, sql in statements(upstream.decode())}
        for index, call, expected, state in [
            (286, "SELECT test_found(); SELECT array_agg(a ORDER BY a) FROM found_test_tbl","t\n{2,3,4,5,6,100}",None),
            (364, "SELECT perform_simple_func(2); SELECT * FROM perform_test","t\n2|12",None),
            (457, "SELECT stricttest(); SELECT * FROM foo","5|6",None),
            (459, "SELECT stricttest()",None,"P0003"),
        ]:
            for spelling in (fixture[index], canonical(fixture[index])):
                report(schema, spelling)
                result = native(pg, "BEGIN;" + spelling + ";" + call + ";ROLLBACK", state)
                if expected is not None:
                    assert result == expected, (index, result)
        print(f"Passed {len(cases)} mutation result/effect pairs, {len(errors)} SQLSTATE pairs, a DO block and four exact upstream routine definition/call pairs on PostgreSQL {version}.")


if __name__ == "__main__":
    main()
