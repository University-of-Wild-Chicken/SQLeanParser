#!/usr/bin/env python3
"""Check PostgreSQL VARIADIC routine identity, array binding, overload boundaries and CALL effects."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    originals = {i: s for i, _, s in statements(SOURCE.read_text())}
    with connection(args) as pg, tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"env.json"
        path.write_text('{"tables":[]}')
        assert int(native(pg,"SHOW server_version_num"))//10000 == 16
        assert native(pg,"SELECT oid,proargtypes,prorettype,proisstrict FROM pg_proc WHERE proname IN "
                         "('array_lower','array_upper') ORDER BY oid") == "2091|2277 23|23|t\n2092|2277 23|23|t"
        def metadata(signature):
            return ("SELECT provariadic::regtype,proargtypes[0]::regtype,proargmodes FROM pg_proc WHERE oid="
                    f"'{signature}'::regprocedure")
        for i, sig, elem, call, result in [
            (670,"vari(int[])","integer","SELECT vari(1,2,3) IS NULL","f"),
            (675,"pleast(numeric[])","numeric","SELECT pleast(5::numeric,2,1),"
             "pleast(VARIADIC ARRAY[8,3]::numeric[]),pleast(VARIADIC NULL::numeric[]) IS NULL","1|3|t")]:
            for ddl in (originals[i],canonical(originals[i])):
                doc = report(path,ddl)
                assert doc["variadicElementType"] in {elem,"int"}, doc
                assert native(pg,"BEGIN;"+ddl+";"+metadata(sig)+";"+call+";ROLLBACK") == f"{elem}|{elem}[]|{{v}}\n{result}"
                if i == 670:
                    process=subprocess.run([*pg,"-XAtq","-v","ON_ERROR_STOP=1"],
                        input="BEGIN;"+ddl+";SELECT vari(VARIADIC '[0:2]={6,NULL,4}'::int[]);ROLLBACK",
                        capture_output=True,text=True,timeout=20)
                    assert process.returncode == 0 and process.stderr.splitlines() == ["NOTICE:  6","NOTICE:  <NULL>","NOTICE:  4"], process.stderr
                else:
                    native(pg,"BEGIN;"+ddl+";SELECT pleast(VARIADIC ARRAY[]::numeric[])","22004")
        strict="CREATE FUNCTION as_array(VARIADIC a int[]) RETURNS int STRICT LANGUAGE plpgsql AS $$BEGIN RETURN 42;END$$"
        for ddl in (strict,canonical(strict)):
            report(path,ddl)
            assert native(pg,"BEGIN;"+ddl+";SELECT as_array(NULL::int),as_array(VARIADIC NULL::int[]) IS NULL,"
                             "as_array(VARIADIC ARRAY[]::int[]);ROLLBACK") == "42|t|42"
            native(pg,"BEGIN;"+ddl+";SELECT as_array()","42883")
        for ddl in ["CREATE FUNCTION f(VARIADIC int) RETURNS int RETURN 1",
                    "CREATE FUNCTION f(VARIADIC int[], text) RETURNS int RETURN 1",
                    "CREATE FUNCTION f(VARIADIC int[], VARIADIC text[]) RETURNS int RETURN 1",
                    "CREATE PROCEDURE f(VARIADIC int[], OUT n int) LANGUAGE plpgsql AS $$BEGIN n:=1;END$$"]:
            for spelling in (ddl,canonical(ddl)):
                report(path,spelling,"invalid","postgresql.42P13")
                native(pg,spelling,"42P13")
        native(pg,"CREATE TABLE call_trace(nums int[])")
        tables=[{"schema":"public","name":"call_trace","exposeUnqualified":True,
                 "columns":[{"name":"nums","type":"int[]","nullable":True}]}]
        procedure="CREATE PROCEDURE public.v(p int, VARIADIC tail int[]) LANGUAGE sql BEGIN ATOMIC INSERT INTO call_trace VALUES(tail);END"
        def registry(defs):
            path.write_text(json.dumps({"tables":tables,"routineRegistry":{"searchPath":["public"],"definitions":defs}}))
        registry([procedure])
        report(path,procedure)
        for sql, result in [("CALL v(0,1,2)","{1,2}"),("CALL v(0,NULL)","{NULL}"),
                            ("CALL v(0,VARIADIC ARRAY[8,9])","{8,9}"),
                            ("CALL v(0,VARIADIC ARRAY[]::int[])","{}"),("CALL v(0,VARIADIC NULL::int[])","null")]:
            for spelling in (sql,canonical(sql)):
                report(path,spelling)
                assert native(pg,"BEGIN;"+procedure+";"+spelling+"; SELECT COALESCE(nums::text,'null') FROM call_trace;ROLLBACK") == result
        wrapped="DO $$BEGIN CALL v(0,1,2,3); END$$"
        for ddl in (wrapped,canonical(wrapped)):
            report(path,ddl)
            assert native(pg,"BEGIN;"+procedure+";"+ddl+";SELECT nums FROM call_trace;ROLLBACK") == "{1,2,3}"
        for sql in ["CALL v(0)", "CALL v(0,ARRAY[2])"]:
            for spelling in (sql,canonical(sql)):
                report(path,spelling,"invalid","postgresql.42883")
                native(pg,"BEGIN;"+procedure+";"+spelling,"42883")
        regular="CREATE PROCEDURE public.v(p int, i int) LANGUAGE sql BEGIN ATOMIC INSERT INTO call_trace VALUES(ARRAY[99]);END"
        registry([procedure,regular])
        for sql, types, effect in [
            ("CALL v(0,1)", ["INTEGER","INTEGER"], "{99}"),
            ("CALL v(0,NULL)", ["INTEGER","INTEGER"], "{99}"),
            ("CALL v(0,VARIADIC ARRAY[1])", ["INTEGER","INTEGER[]"], "{1}"),
            ("CALL v(0,1,2)", ["INTEGER","INTEGER[]"], "{1,2}")]:
            for text in (sql, canonical(sql)):
                target = report(path,text)["resolvedProcedure"]
                assert target == {"schema":"public", "name":"v", "inputTypes":types}, (text, target)
                assert native(pg,"BEGIN;"+procedure+";"+regular+";"+text+
                              ";SELECT nums FROM call_trace;ROLLBACK") == effect
        assert native(pg,"BEGIN;"+procedure+";"+regular+";CALL v(0,1);SELECT nums FROM call_trace;ROLLBACK") == "{99}"
        old="CREATE FUNCTION public.f(a int[]) RETURNS int RETURN 5"
        fresh="CREATE OR REPLACE FUNCTION public.f(VARIADIC a int[]) RETURNS int RETURN 5"
        path.write_text(json.dumps({"tables":[],"routineRegistry":{"searchPath":["public"],"definitions":[old]},
            "routineCreation":{"currentSchema":"public","namespaces":["public"],"writableSchemas":["public"],"mayReplaceAll":True}}))
        doc=report(path,fresh)
        assert doc["routineReplaced"],doc
        post=doc["outputRoutineRegistry"]["definitions"][0]
        assert native(pg,"BEGIN;"+old+";CREATE TEMP TABLE identity AS SELECT 'f(int[])'::regprocedure AS oid;"+post+";"
                         +metadata("f(int[])")+";SELECT oid='f(int[])'::regprocedure,f(1,2,3) FROM identity;ROLLBACK") == "integer|integer[]|{v}\nt|5"
    print("PostgreSQL 16 matched both variadic upstream bodies, packed and expanded calls, NULL behavior, pg_proc identity and replacement")


if __name__ == "__main__":
    main()
