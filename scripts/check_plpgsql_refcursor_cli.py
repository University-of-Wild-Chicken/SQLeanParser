#!/usr/bin/env python3
"""Check PL refcursor descriptors, externally visible portals, and failure phases on PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import tempfile

from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    statements_by_index = {i: sql for i, _, sql in statements(SOURCE.read_text())}
    with connection(ap.parse_args()) as pg, tempfile.TemporaryDirectory() as folder:
        version = int(native(pg, "SHOW server_version_num"))
        assert version // 10000 == 16
        path = Path(folder) / "schema.json"
        path.write_text(json.dumps({"tables": [
            {"name": table, "columns": [{"name": column, "type": "integer", "nullable": True}]}
            for table, column in [("rc_test", "a"), ("int4_tbl", "f1")]]}))
        native(pg, "CREATE TABLE rc_test(a integer); INSERT INTO rc_test VALUES(14),(16);"
                   "CREATE TABLE int4_tbl(f1 integer); INSERT INTO int4_tbl VALUES(1),(2),(3),(4),(5)")
        assert native(pg, "SELECT oid,typcategory,typcollation FROM pg_type WHERE oid='pg_catalog.refcursor'::regtype") == "1790|U|0"
        upstream = [
            (387, "SELECT return_refcursor('named'); FETCH ALL FROM named", "named\n14\n16"),
            (400, "SELECT constant_refcursor(); FETCH ALL FROM my_cursor_name", "my_cursor_name\n14\n16"),
            (547, "SELECT array_agg(x) FROM sc_test() x", "{5,4,3,2,1}"),
            (549, "SELECT array_agg(x) FROM sc_test() x", "{5,3,1}"),
            (551, "SELECT array_agg(x) FROM sc_test() x", "{5,2}"),
        ]
        for index, call, expected in upstream:
            sql = statements_by_index[index]
            for spelling in [sql, canonical(sql)]:
                report(path, spelling)
                result = native(pg, "BEGIN;" + spelling + ";" + call + ";ROLLBACK")
                assert result == expected, (index, result, expected)
                if index == 387:
                    result = native(pg, "BEGIN;" + spelling + ";SELECT return_refcursor(NULL) AS c \\gset\nFETCH ALL FROM :\"c\";ROLLBACK")
                    assert result == "14\n16", result
                    native(pg, "BEGIN;" + spelling + ";DECLARE named CURSOR FOR SELECT 1;SELECT return_refcursor('named')", "42P03")
        sql = statements_by_index[398]
        for spelling in [sql, canonical(sql)]:
            report(path, spelling, "invalid", "postgresql.22005")
            native(pg, "BEGIN;" + spelling + ";ROLLBACK")
            native(pg, "BEGIN;" + spelling + ";SELECT constant_refcursor()", "22005")

        def do(decls, body):
            return "DO $$DECLARE " + decls + " BEGIN " + body + " END$$"

        dynamic = function("n integer", "integer", "DECLARE c pg_catalog.refcursor; x int; BEGIN "
                           "OPEN c NO SCROLL FOR EXECUTE 'SELECT f1 FROM int4_tbl WHERE f1 >= $1 ORDER BY f1' USING n;"
                           "FETCH NEXT FROM c INTO x; CLOSE c; RETURN x; END")
        for spelling in [dynamic, canonical(dynamic)]:
            report(path, spelling)
            assert native(pg, "BEGIN;" + spelling + ";SELECT f(4), f(9) IS NULL;ROLLBACK") == "4|t"

        # A caller can supply a live portal. MOVE and CLOSE need no row descriptor.
        external = function("c refcursor", "boolean", "BEGIN MOVE NEXT FROM c; CLOSE c; RETURN found; END")
        for spelling in [external, canonical(external)]:
            report(path, spelling)
            assert native(pg, "BEGIN;" + spelling + ";DECLARE ext CURSOR FOR SELECT 1;SELECT f('ext');ROLLBACK") == "t"
            native(pg, "BEGIN;" + spelling + ";SELECT f(NULL)", "22004")
            native(pg, "BEGIN;" + spelling + ";SELECT f('missing')", "34000")

        for sql, status, diagnostic, state in [
            (do("c int;", "OPEN c FOR SELECT 1;"), "invalid", "postgresql.42804", "42804"),
            (do("c refcursor;", "OPEN c;"), "invalid", "postgresql.42601", "42601"),
            (do("c CURSOR FOR SELECT 1;", "OPEN c FOR SELECT 2;"), "invalid", "postgresql.42601", "42601"),
            (do("c refcursor; v int;", "OPEN c NO SCROLL FOR SELECT f1 FROM int4_tbl; FETCH c INTO v; FETCH PRIOR FROM c INTO v;"),
             "valid", None, "55000"),
            (do("c refcursor;", "OPEN c FOR SELECT f1 FROM int4_tbl; CLOSE c; CLOSE c;"), "valid", None, "34000"),
            (do("c refcursor; v int;", "OPEN c FOR SELECT 1; c := 'missing'; FETCH c INTO v;"),
             "unsupported", "plpgsql_portal_rebinding", "34000"),
            (do("c refcursor; v int;", "FETCH c INTO v;"), "invalid", "postgresql.22004", "22004"),
            (do("c refcursor; s text:='SELECT 11'; v int;", "OPEN c FOR EXECUTE s; FETCH c INTO v; ASSERT v=11;"),
             "valid", None, None),
        ]:
            for spelling in [sql, canonical(sql)]:
                report(path, spelling, status, diagnostic)
                native(pg, spelling, state)
                if diagnostic == "plpgsql_portal_rebinding":
                    snapshot = json.loads(path.read_text())
                    path.write_text(json.dumps({**snapshot, "plpgsqlOpenPortals": []}))
                    failed = report(path, spelling, "invalid", "postgresql.34000")
                    assert failed["absentPortal"] == "missing"
                    path.write_text(json.dumps({**snapshot, "plpgsqlOpenPortals": ["missing"]}))
                    report(path, spelling, "unsupported", diagnostic)
                    native(pg, "BEGIN;DECLARE missing CURSOR FOR SELECT 7;" + spelling + ";ROLLBACK")
                    path.write_text(json.dumps(snapshot))
        print(f"Passed six exact upstream refcursor definitions, named and generated portals, dynamic USING, "
              f"external MOVE/CLOSE, and eight cursor controls in original and canonical SQL on PostgreSQL {version}.")


if __name__ == "__main__":
    main()
