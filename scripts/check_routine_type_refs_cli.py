#!/usr/bin/env python3
"""Check routine-signature %TYPE resolution, stored signatures and both partition fixtures."""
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
    sources = {i:q for i,_,q in statements(SOURCE.read_text()) if i in (931,933)}
    with connection(args) as pg, tempfile.TemporaryDirectory() as folder:
        assert int(native(pg, "SHOW server_version_num")) // 10000 == 16
        path = Path(folder) / "catalog.json"
        tables = [{"schema":"public","name":name,"exposeUnqualified":True,
                   "columns":[{"name":c,"type":t,"nullable":True} for c,t in cols]}
                  for name,cols in [("partitioned_table",[("a","int"),("b","text")]),
                                    ("types",[("s","varchar(3)"),("n","int")])]]
        native(pg, "CREATE TABLE partitioned_table(a int,b text) PARTITION BY LIST(a);"
                   "CREATE TABLE pt1 PARTITION OF partitioned_table FOR VALUES IN(1);"
                   "CREATE TABLE pt2 PARTITION OF partitioned_table FOR VALUES IN(2);"
                   "INSERT INTO partitioned_table VALUES(1,'Row 1'),(2,'Row 2');"
                   "CREATE TABLE types(s varchar(3) COLLATE \"C\",n int)")
        path.write_text(json.dumps({"tables":tables}))
        for i,call,want in [(931,"SELECT * FROM get_from_partitioned_table(1)","1|Row 1"),
                            (933,"SELECT * FROM list_partitioned_table()","1\n2")]:
            for ddl in (sources[i],canonical(sources[i])):
                report(path,ddl)
                assert native(pg,"BEGIN;"+ddl+";"+call+";ROLLBACK")==want
        examples = [
            ("CREATE FUNCTION f(x public.types.s%TYPE) RETURNS types.s%TYPE LANGUAGE sql AS $$ SELECT $1 $$",
             "SELECT f('length exceeds three'),prorettype=1043 AND proargtypes[0]=1043 FROM pg_proc "
             "WHERE oid='f(varchar)'::regprocedure","length exceeds three|t"),
            ("CREATE FUNCTION f() RETURNS TABLE(n types.n%TYPE,s types.s%TYPE) LANGUAGE sql "
             "AS $$ SELECT 12,'value'::varchar $$",
             "SELECT n,s,proallargtypes=ARRAY[23,1043]::oid[] FROM f(),pg_proc WHERE oid='f()'::regprocedure","12|value|t"),
            ("CREATE FUNCTION f(OUT n types.n%TYPE) LANGUAGE plpgsql AS $$BEGIN n:=57; END$$",
             "SELECT f(),prorettype=23 FROM pg_proc WHERE oid='f()'::regprocedure","57|t")]
        for stmt,query,expected in examples:
            for ddl in (stmt,canonical(stmt)):
                report(path,ddl)
                assert native(pg,"BEGIN;"+ddl+";"+query+";ROLLBACK")==expected
        for name,state in [("missing.s","42P01"),("types.missing","42703")]:
            stmt = "CREATE FUNCTION f("+name+"%TYPE) RETURNS int LANGUAGE sql AS $$ SELECT 1 $$"
            for ddl in (stmt,canonical(stmt)):
                report(path,ddl,"invalid","postgresql."+state)
                native(pg,ddl,state)
        setup = {"currentSchema":"public","namespaces":["public"],"writableSchemas":["public"],"mayReplaceAll":True}
        previous = "CREATE FUNCTION public.f(x varchar) RETURNS varchar LANGUAGE sql AS $$ SELECT $1 $$"
        reg = {"searchPath":["public"],"definitions":[previous]}
        path.write_text(json.dumps({"tables":tables,"routineCreation":setup,"routineRegistry":reg}))
        fresh = examples[0][0].replace("CREATE FUNCTION", "CREATE OR REPLACE FUNCTION")
        for ddl in (fresh,canonical(fresh)):
            cert = report(path,ddl)
            assert cert["routineReplaced"] is True
            [stored] = cert["outputRoutineRegistry"]["definitions"]
            assert "%TYPE" not in stored.upper(), stored
            assert native(pg,"BEGIN;"+previous+";CREATE TEMP TABLE saved AS SELECT 'f(varchar)'::regprocedure::oid AS id;"
                          +ddl+";ALTER TABLE types ALTER COLUMN s TYPE text;"
                          "SELECT oid=(SELECT id FROM saved),"
                          "prorettype=1043,proargtypes[0]=1043 FROM pg_proc WHERE oid='f(varchar)'::regprocedure;ROLLBACK")=="t|t|t"
            assert native(pg,"BEGIN;"+stored+";SELECT f('still longer');ROLLBACK")=="still longer"
    print("PostgreSQL 16 matched both partitioned-table routines, type OIDs, unmodified arguments/results, missing names and replacement")


if __name__=="__main__":
    main()
