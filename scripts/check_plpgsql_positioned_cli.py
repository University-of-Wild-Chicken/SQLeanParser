#!/usr/bin/env python3
"""Exercise positioned PL/pgSQL updates/deletes, portal binding and current-row failures."""
import argparse
import json
from pathlib import Path
import tempfile

from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    sources = {i: sql for i, _, sql in statements(SOURCE.read_text()) if i in (575, 578)}
    with connection(args) as pg, tempfile.TemporaryDirectory() as folder:
        assert int(native(pg, "SHOW server_version_num")) // 10000 == 16
        path = Path(folder) / "catalog.json"
        tables = [{"schema": "public", "name": n, "exposeUnqualified": True,
                   "columns": [{"name": c, "type": "int", "nullable": True} for c in columns]}
                  for n, columns in [("forc_test", ["i", "j"]), ("other", ["i"])]]
        path.write_text(json.dumps({"tables": tables}))
        native(pg, "CREATE TABLE forc_test(i int,j int); INSERT INTO forc_test VALUES(1,2),(3,4),(5,6);"
                   "CREATE TABLE other(i int); INSERT INTO other VALUES(9)")
        for sql in sources.values():
            for ddl in (sql, canonical(sql)):
                report(path, ddl)
                result = native(pg, "BEGIN;" + ddl + ";SELECT forc01();"
                                "SELECT i,j FROM forc_test ORDER BY i; ROLLBACK")
                assert result == "100|4\n300|8\n500|12", (ddl, result)
        open_ = "OPEN c FOR SELECT * FROM forc_test;"
        fetch = "FETCH c INTO v,w;"
        delete = "DELETE FROM public.forc_test WHERE CURRENT OF c;"
        for cmd, expected, static, reason in [
            (open_ + fetch + delete + "ASSERT FOUND;" + delete + "ASSERT NOT FOUND;", "{3,5}", "valid", None),
            (open_ + delete, "24000", "valid", None),
            (open_ + "MOVE FORWARD ALL FROM c;" + delete, "24000", "valid", None),
            (open_ + fetch + "CLOSE c;" + delete, "34000", "valid", None),
            ("OPEN c FOR SELECT * FROM other;FETCH c INTO v;" + delete, "24000", "unsupported", "plpgsql_cursor_target"),
            (delete, "42704", "unsupported", "plpgsql_cursor_origin"),
        ]:
            stmt = "DO $$DECLARE c refcursor; v int; w int; BEGIN " + cmd + " END$$"
            for ddl in (stmt, canonical(stmt)):
                report(path, ddl, static, reason)
                if expected.startswith("{"):
                    assert native(pg, "BEGIN;" + ddl + ";SELECT array_agg(i ORDER BY i) FROM forc_test;ROLLBACK") == expected
                else:
                    native(pg, "BEGIN;" + ddl, expected)
    print("PostgreSQL 16 matched both original positioned writes, named and generated portals, deleted rows and five failed invocations")


if __name__ == "__main__":
    main()
