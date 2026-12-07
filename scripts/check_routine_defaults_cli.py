#!/usr/bin/env python3
"""Check SQL and PL parameter defaults, abbreviated CALLs and SQL-standard RETURN sequencing."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection, sql_literal


def check(sql, status, catalog=None):
    args = ["--assurance", "contract"]
    if catalog is not None:
        args += ["--schema", str(catalog)]
    proc = invoke(args, stdin=sql)
    doc = json.loads(proc.stdout)
    assert (proc.returncode, doc["status"]) == (EXIT_CODES[status], status), (sql, doc)
    return doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as temp:
        assert int(native(pg, "SHOW server_version_num")) // 10000 == 16
        native(pg, "CREATE SCHEMA dflt")
        formulas = [
            ("CREATE FUNCTION f(a int DEFAULT 1.0, int DEFAULT '-1') RETURNS int LANGUAGE sql AS 'SELECT $1+$2'",
             "SELECT f(), f(4), f(4,3)", "0|3|7", 2),
            ("CREATE FUNCTION f(a int, b bigint = 3+2) RETURNS bigint LANGUAGE sql RETURN a+b",
             "SELECT f(3), f(3,8)", "8|11", 1),
            ("CREATE FUNCTION f(v text = 'λ', OUT s text) LANGUAGE sql AS 'SELECT v'",
             "SELECT f(), f('x')", "λ|x", 1),
            ("CREATE FUNCTION f(v int DEFAULT 2) RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN v; END'",
             "SELECT f(), f(6)", "2|6", 1),
            ("CREATE FUNCTION f(v int DEFAULT 3) RETURNS int BEGIN ATOMIC ;; RETURN v+1;; RETURN v*2;; END",
             "SELECT f(), f(4)", "6|8", 1),
            ("CREATE FUNCTION f() RETURNS int BEGIN ATOMIC RETURN true; SELECT 11; END",
             "SELECT f()", "11", 0),
        ]
        for source, call, result, count in formulas:
            for sql in (source, canonical(source)):
                doc = check(sql, "valid")
                assert len(doc.get("defaultArgumentPositions", [])) == count, (sql,doc)
                start = "BEGIN;SET LOCAL search_path=dflt,pg_catalog;" + sql.rstrip(";") + ";"
                assert native(pg, start + call + ";ROLLBACK") == result
                assert int(native(pg, start + "SELECT pronargdefaults FROM pg_proc WHERE pronamespace='dflt'::regnamespace;ROLLBACK")) == count
        for source, code in [
            ("CREATE FUNCTION f(a int DEFAULT 1,b int) RETURNS int RETURN a", "42P13"),
            ("CREATE FUNCTION f(OUT a int DEFAULT 1) LANGUAGE sql RETURN 1", "42P13"),
            ("CREATE PROCEDURE p(a int DEFAULT 1,OUT b int) LANGUAGE sql RETURN 1", "42P13"),
            ("CREATE FUNCTION f(a int DEFAULT (SELECT 1)) RETURNS int RETURN a", "0A000"),
            ("CREATE FUNCTION f(a int,b int DEFAULT a) RETURNS int RETURN b", "42703"),
        ]:
            for sql in (source, canonical(source)):
                doc = check(sql, "invalid")
                assert doc["diagnostic"]["code"] == "postgresql." + code, (sql, doc)
                native(pg, "BEGIN;SET LOCAL search_path=dflt,pg_catalog;" + sql, code)
        catalog = Path(temp) / "routines.json"
        sql = "CREATE PROCEDURE dflt.p(INOUT x int, step int DEFAULT 2) LANGUAGE plpgsql AS 'BEGIN x:=x+step; END'"
        reg = {"searchPath":["dflt"], "definitions":[sql]}
        catalog.write_text(json.dumps({"tables":[], "routineRegistry":reg}))
        native(pg, sql)
        for call, answer in [("CALL dflt.p(3)", "5"), ("CALL dflt.p(3,4)", "7")]:
            doc = check(call, "valid", catalog)
            assert doc["outputColumns"][0]["name"] == "x"
            assert native(pg, call) == answer
        check("DO 'DECLARE v int := 3; BEGIN CALL dflt.p(v); ASSERT v=5; END'", "valid", catalog)
        native(pg, "DO 'DECLARE v int := 3; BEGIN CALL dflt.p(v); ASSERT v=5; END'")
        creation = dict(currentSchema="dflt", namespaces=["dflt"], writableSchemas=["dflt"], mayReplaceAll=True)
        catalog.write_text(json.dumps({"tables":[], "routineRegistry":reg, "routineCreation":creation}))
        change = "CREATE OR REPLACE PROCEDURE dflt.p(INOUT x int, step int) LANGUAGE plpgsql AS 'BEGIN x:=x+step; END'"
        check(change, "invalid", catalog)
        native(pg, change, "42P13")
        # The numeric scanner used by the SELECT and PL parsers preserves the
        # server type across the int4 and int8 cutoff and strips digit separators.
        for literal in ["0b_1010","0O_71","0x7fff_ffff","-0x8000_0000","0x8000_0000",
                        "0xFFFF_FFFF_FFFF_FFFF","1_2.3_4e+0_1",".1_2", "1e1_0"]:
            src = "SELECT " + literal
            check(src, "valid")
            other = canonical(src)
            q = lambda s: "SELECT pg_typeof(x)::text,x::text FROM (" + s.rstrip(";") + ") v(x)"
            assert native(pg,q(src)) == native(pg,q(other)), (src,other)
        for bad in ["1__2", "0x_","0b_2", "1_"]:
            src = "SELECT " + bad
            assert invoke(["--postgres"], stdin=src).returncode != 0
            native(pg,src,"42601")
        block = "DO 'BEGIN FOR i IN 1_001..1_003 LOOP ASSERT i>=1001; END LOOP; END'"
        check(block, "valid")
        native(pg, canonical(block))
        print("PASS: 22 source/canonical SQL and PL/pgSQL default and RETURN comparisons, omitted CALL arguments, "
              "replacement, 13 numeric scanner boundaries and a PL integer loop")


if __name__ == "__main__":
    main()
