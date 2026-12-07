#!/usr/bin/env python3
"""Execute PL/pgSQL PERFORM queries and two original transition-table triggers on PostgreSQL 16."""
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
    src = {i:s for i,_,s in statements(SOURCE.read_text())}
    with connection(args) as pg, tempfile.TemporaryDirectory() as folder:
        assert int(native(pg, "SHOW server_version_num")) // 10000 == 16
        path = Path(folder)/"catalog.json"
        def table(name, column):
            return {"schema":"public","name":name,"exposeUnqualified":True,"columns":[{"name":column,"type":"int","nullable":True}]}
        parent,child = "transition_table_level1","transition_table_level2"
        tables = [table(parent, "level1_no"), table(child,"parent_no")]
        native(pg,f"CREATE TABLE {parent}(level1_no int); CREATE TABLE {child}(parent_no int); "
                  f"INSERT INTO {parent} VALUES (1),(2);INSERT INTO {child} VALUES (1)")
        path.write_text(json.dumps({"tables": tables}))
        for stmt, expr, expected in [
            ("PERFORM FROM transition_table_level1 p WHERE p.level1_no=n","f(1),f(9)","t|f"),
            ("PERFORM n WHERE false","f(1)","f"),
            ("PERFORM 1 WHERE true","f(1)","t"),
            ("PERFORM (SELECT n)","f(2)","t"),
            ("PERFORM p.level1_no,c.parent_no FROM transition_table_level1 p JOIN transition_table_level2 c "
             "ON c.parent_no=p.level1_no WHERE p.level1_no=n","f(1),f(9)","t|f")]:
            source = function("n int","boolean","BEGIN "+stmt+"; RETURN FOUND; END")
            for ddl in (source, canonical(source)):
                report(path,ddl)
                assert native(pg,"BEGIN;"+ddl+";SELECT "+expr+";ROLLBACK") == expected
        ambiguous = function("parent_no int","boolean","BEGIN PERFORM FROM transition_table_level1 p "
            "JOIN transition_table_level2 c ON p.level1_no=parent_no; RETURN FOUND; END")
        for ddl in (ambiguous, canonical(ambiguous)):
            report(path,ddl,"unsupported")
            native(pg,"BEGIN;"+ddl+"; SELECT f(1)","42702")

        for i, table_name, op, alias, proc, noerror, failure in [
            (880,parent,"delete","old","transition_table_level1_ri_parent_del_func",
             "DELETE FROM transition_table_level1 WHERE level1_no=2", "DELETE FROM transition_table_level1 WHERE level1_no=1"),
            (884,child,"insert","new","transition_table_level2_ri_child_insupd_func",
             "INSERT INTO transition_table_level2 VALUES (1),(2)", "INSERT INTO transition_table_level2 VALUES (1),(9)")]:
            name = "p" if alias == "old" else "i"
            ctx = {"schema":"public","table":table_name,"operation":op,"timing":"after","rowLevel":False,alias+"Table":name}
            path.write_text(json.dumps({"tables":tables,"triggerInvocation":ctx}))
            install = (f"CREATE TRIGGER check_refs AFTER {op} ON {table_name} REFERENCING {alias} TABLE AS {name} "
                       f"FOR EACH STATEMENT EXECUTE FUNCTION {proc}()")
            for ddl in (src[i],canonical(src[i])):
                doc = report(path,ddl)
                assert doc["triggerInvocationChecked"] is True, doc
                native(pg,"BEGIN;"+ddl+";"+install+";"+noerror+";ROLLBACK")
                native(pg,"BEGIN;"+ddl+";"+install+";"+failure,"P0001")
    print("PostgreSQL 16 matched PERFORM queries, FOUND, join ambiguity and two original transition-table triggers")


if __name__ == "__main__":
    main()
