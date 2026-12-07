#!/usr/bin/env python3
"""Compare nested WITH bindings in PL/pgSQL against PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import tempfile

from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    original = next(sql for index, _, sql in statements(SOURCE.read_text()) if index == 882)
    with connection(args) as pg, tempfile.TemporaryDirectory() as folder:
        assert int(native(pg, "SHOW server_version_num")) // 10000 == 16
        path = Path(folder) / "catalog.json"
        parent, child = "transition_table_level1", "transition_table_level2"
        tables = [{"schema": "public", "name": name, "exposeUnqualified": True,
                   "columns": [{"type": "int", "name": column, "nullable": False}]}
                  for name, column in [(parent, "level1_no"), (child, "parent_no")]]
        native(pg, f"CREATE TABLE {parent}(level1_no int NOT NULL); CREATE TABLE {child}(parent_no int NOT NULL);"
                   f"INSERT INTO {parent} VALUES(1),(2); INSERT INTO {child} VALUES(1)")
        path.write_text(json.dumps({"tables": tables}))
        simple = function("", "integer", "DECLARE x int; BEGIN WITH p(v) AS (VALUES(1),(2)), "
                          "q AS (SELECT v FROM p WHERE v>1) SELECT v INTO STRICT x FROM q; RETURN x; END")
        aggregate = function("", "setof bigint", "BEGIN RETURN QUERY WITH d AS "
                             "(SELECT parent_no,sum(parent_no) AS total FROM transition_table_level2 GROUP BY parent_no) "
                             "SELECT total FROM d; RETURN; END")
        for ddl, expected in [(simple, "2"), (aggregate, "1")]:
            for spelling in (ddl, canonical(ddl)):
                report(path, spelling)
                assert native(pg, "BEGIN;" + spelling + ";SELECT * FROM f();ROLLBACK") == expected
        ambiguous = function("parent_no int", "integer", "DECLARE x int; BEGIN WITH p AS "
                             "(SELECT parent_no FROM transition_table_level2) SELECT parent_no INTO x FROM p; RETURN x; END")
        for ddl in (ambiguous, canonical(ambiguous)):
            report(path, ddl, "unsupported", "plpgsql_cte_binding")
            native(pg, "BEGIN;" + ddl + ";SELECT f(1)", "42702")
        path.write_text(json.dumps({"tables": tables, "triggerInvocation": {
            "schema": "public", "table": parent, "operation": "update", "timing": "after", "rowLevel": False,
            "oldTable": "d", "newTable": "i"}}))
        install = (f"CREATE TRIGGER validate_parent AFTER UPDATE ON {parent} REFERENCING OLD TABLE AS d NEW TABLE AS i "
                   "FOR EACH STATEMENT EXECUTE FUNCTION transition_table_level1_ri_parent_upd_func()")
        for ddl in (original, canonical(original)):
            assert report(path, ddl)["triggerInvocationChecked"]
            setup = "BEGIN;" + ddl + ";" + install + ";"
            assert native(pg, setup + f"UPDATE {parent} SET level1_no=3 WHERE level1_no=2 RETURNING level1_no;ROLLBACK") == "3"
            native(pg, setup + f"UPDATE {parent} SET level1_no=9 WHERE level1_no=1", "P0001")
            assert native(pg, setup + f"UPDATE {parent} SET level1_no=3-level1_no;"
                          f"SELECT array_agg(level1_no ORDER BY level1_no) FROM {parent}; ROLLBACK") == "{1,2}"
    print("PostgreSQL 16 matched PL WITH dependencies, grouped result type, lexical ambiguity and three original trigger outcomes")


if __name__ == "__main__":
    main()
