#!/usr/bin/env python3
"""Check written routine type names, stored OIDs, temporal defaults and indexed MERGE targets on PG16."""
import argparse
import json
import re
import subprocess
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import ROOT, connection
from check_routine_defaults_cli import check


def fixtures():
    rows = [json.loads(line) for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    functions = [r["sql"] for r in rows if r["grammar_family"] == "CreateFunctionStmt"]
    return (next(s for s in functions if "current_date" in s and "dfunc(" in s),
            next(s for s in functions if "merge_sf_test()" in s))


def routine_sources(pg):
    """Every fixed CREATE FUNCTION input gets an independent PostgreSQL outcome."""
    originals = [json.loads(line) for line in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    generated = json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text())
    catalog = """SELECT coalesce(json_agg(json_build_array(proname,prokind,proargtypes::text,
        proallargtypes,proargmodes,proargnames,prorettype,proretset,pronargdefaults,provolatile,proisstrict,
        prosecdef,proparallel,proleakproof,procost,prorows,prolang) ORDER BY proname),'[]')
        FROM pg_proc WHERE pronamespace='public'::regnamespace"""
    def outcome(sql):
        proc = subprocess.run([*pg,"-XAtq","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose","-c",
                               "BEGIN;"+sql.rstrip().rstrip(";")+";"+catalog+";ROLLBACK"],
                              text=True,capture_output=True,timeout=30)
        if proc.returncode:
            match = re.search(r"ERROR:  ([0-9A-Z]{5}):",proc.stderr)
            assert match, (sql,proc.stderr)
            return match.group(1),None
        return "created",json.loads(proc.stdout)
    for inputs, bad_count in [(originals,0),(generated,2)]:
        cases = [r for r in inputs if r["grammar_family"]=="CreateFunctionStmt"]
        assert len(cases)==50
        results=Counter()
        rejected=0
        for row in cases:
            source=row["sql"]
            expected=outcome(source)
            results[expected[0]]+=1
            if inputs is generated and " . * " in source:
                assert invoke(["--postgres"],stdin=source).returncode!=0 and expected[0]=="42601", row
                rejected+=1
            else:
                printed=canonical(source)
                assert canonical(printed)==printed, row["id"]
                assert outcome(printed)==expected, (row["id"],source,printed,expected)
        assert rejected==bad_count
        print(f"{len(cases)} CREATE FUNCTION inputs, {len(cases)-rejected} typed, native outcomes {dict(results)}")


def signature_cases(pg, date_function):
    for sql, declaration, oids, invocation, result in [
        ("CREATE FUNCTION f(x int[5][2]) RETURNS int ARRAY RETURN x",
         "f(int[])", "1007|1007", "f(ARRAY[10,20])", "{10,20}"),
        ("CREATE FUNCTION f(a varchar(3)) RETURNS varchar(2) RETURN a",
         "f(varchar)", "1043|1043", "f('long text')", "long text"),
        ("CREATE FUNCTION AUTHORIZATION(a numeric(6,2)) RETURNS numeric(3) LANGUAGE sql AS 'SELECT a'",
         '"authorization"(numeric)', "1700|1700", '"authorization"(1234.567)', "1234.567"),
        ("CREATE FUNCTION f() RETURNS TABLE(a int ARRAY[2]) LANGUAGE sql AS 'SELECT ARRAY[2,4]'",
         "f()", "0|1007", "f()", "{2,4}"),
        ("CREATE FUNCTION f(x char(2)) RETURNS char RETURN x",
         "f(bpchar)", "1042|1042", "f('abcdef'::pg_catalog.bpchar)", "abcdef"),
        ("CREATE FUNCTION f(x bpchar) RETURNS bpchar LANGUAGE plpgsql AS 'BEGIN RETURN x; END'",
         "f(bpchar)", "1042|1042", "f('abcdef'::pg_catalog.bpchar)", "abcdef"),
        ("CREATE FUNCTION f(x bit(1)) RETURNS bit(2) RETURN x",
         "f(bit)", "1560|1560", "f(B'10101')", "10101"),
        ("CREATE FUNCTION f(x char(4) ARRAY[1]) RETURNS bpchar[] RETURN x",
         "f(bpchar[])", "1014|1014", "f(ARRAY['abcdef'::pg_catalog.bpchar])", "{abcdef}"),
        (date_function, "dfunc(varchar,numeric,date)", "1043|2249",
         "(SELECT c = current_date FROM dfunc('abc',42))", "t"),
    ]:
        for form in (sql, canonical(sql)):
            check(form, "valid")
            prefix = "BEGIN;" + form.rstrip(";") + ";"
            assert native(pg, prefix + "SELECT coalesce(proargtypes[0],0),prorettype FROM pg_proc "
                          + "WHERE oid='" + declaration + "'::regprocedure;ROLLBACK") == oids, form
            assert native(pg, prefix + "SELECT " + invocation + ";ROLLBACK") == result, form
    for sql in ["CREATE FUNCTION f(x SETOF int) RETURNS int RETURN x",
                "CREATE FUNCTION f() RETURNS TABLE(x SETOF int) LANGUAGE sql AS 'SELECT 1'"]:
        for form in (sql, canonical(sql)):
            doc = check(form, "invalid")
            assert doc["diagnostic"]["code"] == "postgresql.42P13", doc
            native(pg, form, "42P13")


def registered_array_call(pg, path):
    proc = "CREATE PROCEDURE public.array_arg(x INT ARRAY[6]) LANGUAGE plpgsql AS 'BEGIN PERFORM x[1]; END'"
    path.write_text(json.dumps({"tables":[],"routineRegistry":{"searchPath":["public"],"definitions":[proc]}}))
    for source in (proc, canonical(proc)):
        check(source, "valid")
        for call in ("CALL array_arg(ARRAY[42,43])", "CALL array_arg(ARRAY[]::int[])"):
            doc = check(call, "valid", path)
            assert doc["profile"] == "sqlean-pg16-procedure-call-v0.1", doc
            native(pg, "BEGIN;" + source.rstrip(";") + ";" + call + ";ROLLBACK")
    column_proc = proc.replace("INT ARRAY[6]", "missing_table.id%TYPE")
    path.write_text(json.dumps({"tables":[],"routineRegistry":{"searchPath":["public"],"definitions":[column_proc]}}))
    check("CALL array_arg(ARRAY[42])","unsupported",path)


def temporal_cases(pg):
    for keyword, name, oid, mod in [
        ("CURRENT_DATE","current_date",1082,-1), ("CURRENT_TIME","current_time",1266,-1),
        ("CURRENT_TIME(3)","current_time",1266,3), ("CURRENT_TIMESTAMP(123)","current_timestamp",1184,6),
        ("LOCALTIME(0)","localtime",1083,0), ("LOCALTIMESTAMP(6)","localtimestamp",1114,6),
    ]:
        src = "SELECT " + keyword
        for sql in (src, canonical(src)):
            col, = check(sql, "valid")["outputColumns"]
            sql_types = {1082:"date",1266:"time",1184:"timestamp",1083:"time",1114:"timestamp"}
            base = sql_types[oid] + (f"({mod})" if mod >= 0 else "")
            expected = base + (" with time zone" if oid in (1266,1184) else "")
            assert (col["name"], col["type"], col["nullable"]) == (name, expected, False), col
            descriptor = native(pg, "BEGIN; CREATE TEMP VIEW v AS " + sql.rstrip(";") +
                                ";SELECT attname,atttypid,atttypmod FROM pg_attribute "
                                "WHERE attrelid='pg_temp.v'::regclass AND attnum=1;ROLLBACK")
            assert descriptor == f"{name}|{oid}|{mod}", descriptor


def merge_cases(pg, path, definition):
    tables = [("sf_target",[("id","int"),("data","text"),("filling","int[]")]),
              ("rule_merge1",[("a","int"),("b","text")])]
    path.write_text(json.dumps({"tables":[dict(name=name,
        columns=[dict(name=k,type=v,nullable=True) for k,v in cols]) for name,cols in tables]}))
    native(pg, "CREATE TABLE sf_target(id int,data text,filling int[]);CREATE TABLE rule_merge1(a int,b text)")
    for form in (definition,canonical(definition)):
        check(form,"valid",path)
        start = "BEGIN;" + form.rstrip(";") + ";"
        # -1 reaches the final, indexed INSERT. 201 reaches the indexed UPDATE.
        rows = ("INSERT INTO sf_target VALUES(201,'x',NULL);INSERT INTO rule_merge1 VALUES(-1,NULL),(201,'v');"
                "SELECT merge_sf_test();SELECT id,coalesce(filling[1],filling[201]) FROM sf_target ORDER BY id;ROLLBACK")
        assert native(pg,start + rows).strip() == "-1|-1\n201|201", form
    base = "MERGE INTO sf_target t USING rule_merge1 s ON t.id=s.a "
    for after, setup, expected in [
        ("WHEN MATCHED THEN UPDATE SET filling[s.a:s.a+1]=ARRAY[7,8]",
         "INSERT INTO sf_target VALUES(1,'x',ARRAY[0,0]);", "{7,8}"),
        ("WHEN NOT MATCHED THEN INSERT (id,filling[s.a]) VALUES (s.a,9)", "", "{9}"),
    ]:
        stmt = base + after
        for form in (stmt, canonical(stmt)):
            check(form,"valid",path)
            assert native(pg, "BEGIN;" + setup + "INSERT INTO rule_merge1 VALUES(1,'x');" + form.rstrip(";")
                          + ";SELECT filling FROM sf_target;ROLLBACK") == expected, form
    for after,code in [("WHEN MATCHED THEN UPDATE SET filling[1]=DEFAULT","0A000"),
                       ("WHEN NOT MATCHED THEN INSERT (filling[1]) VALUES (DEFAULT)","0A000")]:
        for form in (base+after,canonical(base+after)):
            check(form,"invalid",path)
            native(pg,form,code)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    date_function, merge = fixtures()
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as tmp:
        assert int(native(pg,"SHOW server_version_num")) // 10000 == 16
        routine_sources(pg)
        signature_cases(pg,date_function)
        temporal_cases(pg)
        registered_array_call(pg,Path(tmp)/"stored.json")
        merge_cases(pg,Path(tmp)/"catalog.json",merge)
    print("PostgreSQL 16 matched routine type OIDs and calls, six temporal descriptors, "
          "and element and slice MERGE writes including the original multi-branch SQL function")


if __name__ == "__main__":
    main()
