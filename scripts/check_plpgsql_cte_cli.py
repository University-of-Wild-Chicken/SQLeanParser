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
            report(path, ddl, "invalid", "postgresql.42702")
            native(pg, "BEGIN;" + ddl + ";SELECT f(1)", "42702")
        # PL hooks apply to each WITH member in declaration order, and to
        # the consumer after the CTE column aliases have been installed.
        for mode, select, outcome, state in [
            ("use_column", "WITH p AS (SELECT parent_no FROM transition_table_level2) "
             "SELECT parent_no INTO x FROM p", "1", None),
            ("use_variable", "WITH p AS (SELECT parent_no FROM transition_table_level2) "
             "SELECT parent_no INTO x FROM p", "8", None),
            ("error", "WITH p AS (SELECT t.parent_no FROM transition_table_level2 t) "
             "SELECT parent_no INTO x FROM p", None, "42702"),
            ("error", "WITH p(parent_no) AS (VALUES(3)), q(v) AS "
             "(SELECT parent_no FROM p) SELECT v INTO x FROM q", None, "42702"),
            ("error", "WITH p(v) AS (VALUES($1),(3)), q(r) AS "
             "(SELECT v+parent_no FROM p WHERE v<>f.parent_no) SELECT r INTO x FROM q", "11", None),
            ("error", "WITH p AS (SELECT parent_no AS a), q AS "
             "(SELECT a+1 AS v FROM p) SELECT v INTO x FROM q", "9", None),
            ("error", "WITH transition_table_level2(k) AS (VALUES(parent_no)), "
             "p(v) AS (SELECT k+1 FROM transition_table_level2) SELECT v INTO x FROM p", "9", None),
            ("error", "WITH p AS (SELECT $1 AS i), q AS (SELECT i FROM p) "
             "SELECT q.i INTO x FROM q JOIN transition_table_level2 t ON t.parent_no=parent_no",
             None, "42702"),
            ("error", "WITH p AS (SELECT $1 AS i), q AS (SELECT i FROM p) "
             "SELECT q.i INTO x FROM q JOIN transition_table_level2 t ON t.parent_no=f.parent_no-7",
             "8", None),
            ("error", "WITH p AS (SELECT missing, parent_no FROM transition_table_level2) "
             "SELECT 1 INTO x FROM p", None, "42703"),
            ("error", "WITH p AS (SELECT parent_no, missing FROM transition_table_level2) "
             "SELECT 1 INTO x FROM p", None, "42702"),
            ("error", "WITH p(a,b) AS (SELECT parent_no) SELECT a INTO x FROM p", None, "42P10"),
            ("error", "WITH p AS (SELECT parent_no), p AS (SELECT 0) SELECT 0 INTO x", None, "42712"),
        ]:
            src = function("parent_no int", "integer", "#variable_conflict " + mode +
                           "\nDECLARE x int; BEGIN " + select + "; RETURN x; END")
            for sql in (src, canonical(src)):
                code = "column_binding" if state == "42703" else ("postgresql." + state if state else None)
                report(path, sql, "invalid" if state else "valid", code)
                native(pg, "BEGIN;" + sql + ";ROLLBACK")
                got = native(pg, "BEGIN;" + sql + ";SELECT f(8);ROLLBACK", state)
                if state is None:
                    assert got == outcome, (sql, got)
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
