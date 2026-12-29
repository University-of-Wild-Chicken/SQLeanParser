#!/usr/bin/env python3
"""Compare table row types, procedural record assignments and composite routine returns with PostgreSQL 16."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXE
from check_initial_definitions_cli import typed as supplied
from check_initial_routine_options_cli import assurance, typed
from check_postgresql_grammar_cli import require
from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


@dataclass(frozen=True)
class CallError:
    state: str


# Each row pins the range, number of iterations, destination label,
# terminal field and first-use result (None means SQLSTATE 42703).
LOOPS = [
    ("1..2", 2, "b", "b", None),
    ("3..2", 0, "b", "a", 1),
    ("3..2", 0, "b", "b", None),
    ("1..1", 1, "b", "b", 1),
    ("1..1", 1, "b", "a", None),
    ("REVERSE 3..1", 3, "b", "b", None),
    ("REVERSE 1..3", 0, "b", "a", 1),
    ("REVERSE 8..8", 1, "b", "b", 1),
    ("1..4", 4, "a", "a", 1),
    ("REVERSE 4..1", 4, "a", "a", 1),
]


def field_loop(bounds, alias, result):
    return function("", "int", "DECLARE v RECORD; BEGIN SELECT 1 AS a INTO v; "
                    f"FOR i IN {bounds} LOOP SELECT v.a AS {alias} INTO v; END LOOP; RETURN v.{result}; END")


def invoke_loop(psql, sql, result):
    native(psql, "BEGIN;" + sql + ";ROLLBACK")
    actual = native(psql, "BEGIN;" + sql + ";SELECT f();ROLLBACK", "42703" if result is None else None)
    if result is not None:
        require(actual == str(result), (sql, actual))


def record_loops(psql, path):
    native(psql, "DROP FUNCTION IF EXISTS f()")
    for bounds, steps, alias, result, value in LOOPS:
        original = field_loop(bounds, alias, result)
        item = typed(EXE, original)
        rendered = item["canonical"]
        printed = typed(EXE, rendered)
        require(printed["ast"] == item["ast"] and printed["canonical"] == rendered, original)
        for sql in (original, rendered):
            invoke_loop(psql, sql, value)
            creation, _ = supplied(EXE, sql, path)
            require(creation["status"] == "unsupported" and creation["stage"] == "plpgsql-creation", creation)
            for body, ok, bad in [(creation["bodyAssurance"], "valid", "invalid"),
                                  (assurance(EXE, sql, "contract", path), "valid", "invalid"),
                                  (assurance(EXE, sql, "checked", path), "checked", "rejected")]:
                require(body["stage"] == "plpgsql-body" and body["status"] == (bad if value is None else ok),
                        (sql, body))
                if value is None:
                    require(body["diagnostic"]["code"] == "postgresql.42703", (sql, body))
                # The ordinary checker can handle a stable descriptor.
                if alias != "a" or "assignmentEntry" in body:
                    expected = dict(rule="record-loop",iterations=steps,initial="a",field="a",alias=alias,returned=result)
                    require(body["assignmentEntry"] == expected and body["externalConditions"], (sql, body))
    source = field_loop("1..2", "b", "b")
    for other, value in [
        (source.replace("1..2", "1..1+1"), None),
        (source.replace("1..2", "1..2 BY 2"), 1),
        (source.replace("v.a AS", "v.a+1 AS"), None),
        (source.replace("AS b INTO v;", "AS b INTO v WHERE true;"), None),
    ]:
        for sql in (other, canonical(other)):
            invoke_loop(psql, sql, value)
            for tier in ("contract", "checked"):
                doc = assurance(EXE, sql, tier, path)
                require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "plpgsql_record_assignment"
                        and "assignmentEntry" not in doc, (sql, doc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    options = parser.parse_args()
    row = "public.samples"
    def routine(result, decl, stmts):
        return function("", result, "DECLARE " + decl + " BEGIN " + stmts + " END")
    def c(result, decl, stmts, call, expected, status="valid", code=None):
        return (routine(result,decl,stmts),call,expected,status,code)
    cols = "SELECT id, reading"
    first = " FROM samples WHERE id=1"
    all_rows = " FROM samples ORDER BY id"
    cases = [
        c(row,"v public.samples;","v:=ROW(6,7); RETURN v;","SELECT id,reading FROM f()","6|7"),
        c(row,"v public.samples;","v:=ROW(6,7); v:=NULL; RETURN v;","SELECT (f()).id IS NULL","t"),
        c(row,"v RECORD;","RETURN ROW(8,9)::public.samples;","SELECT id,reading FROM f()","8|9"),
        c(row,"v RECORD;","RETURN NULL;","SELECT (f()).id IS NULL","t"),
        c("SETOF "+row,"v RECORD;","RETURN NEXT NULL;","SELECT count(*) FROM f()","1"),
        c("int","v public.samples%ROWTYPE;","RETURN v.id;","SELECT f() IS NULL","t"),
        c("int","v public.samples%ROWTYPE;","v.id := 7; RETURN v.id;","SELECT f()","7"),
        c(row,"v public.samples%ROWTYPE;","v.id := 7; v.reading := NULL; RETURN v;",
          "SELECT id,reading IS NULL FROM f()","7|t"),
        c(row,"v samples%ROWTYPE;",cols+" INTO STRICT v"+first+"; RETURN v;",
          "SELECT id,reading FROM f()","1|10"),
        c(row,"v RECORD;",cols+" INTO v"+first+"; RETURN v;",
          "SELECT id,reading FROM f()","1|10"),
        c("record","v RECORD;","SELECT id AS key, reading AS value INTO v"+first+"; RETURN v;",
          "SELECT k,val FROM f() AS x(k int,val int)","1|10"),
        c("int","v RECORD;","SELECT id AS k INTO v FROM samples WHERE id=2; v.k := v.k+7; RETURN v.k;","SELECT f()","9"),
        c("int","v RECORD;","SELECT id AS k INTO v FROM samples WHERE false; IF v.k IS NULL AND NOT found THEN RETURN 7; END IF; RETURN 0;","SELECT f()","7"),
        c("int","v RECORD; a int := 0;","FOR v IN SELECT id AS k FROM samples ORDER BY id LOOP a:=a+v.k; END LOOP; RETURN a;","SELECT f()","6"),
        c("int","v RECORD;","FOR v IN SELECT id AS k FROM samples WHERE false LOOP RETURN 99; END LOOP; IF v.k IS NULL THEN RETURN 5; END IF; RETURN 0;","SELECT f()","5"),
        c("int","cur CURSOR FOR SELECT id AS k FROM samples ORDER BY id; v RECORD;","OPEN cur; FETCH cur INTO v; CLOSE cur; RETURN v.k;","SELECT f()","1"),
        c("SETOF "+row,"v RECORD;","FOR v IN SELECT * FROM samples ORDER BY id LOOP RETURN NEXT v; END LOOP;","SELECT array_agg(id),array_agg(reading) FROM f()","{1,2,3}|{10,NULL,30}"),
        c("SETOF "+row,"v samples%ROWTYPE;","RETURN QUERY SELECT id,reading FROM samples ORDER BY id; RETURN;","SELECT array_agg(id) FROM f()","{1,2,3}"),
        c("SETOF record","v RECORD;","RETURN QUERY SELECT id AS a,reading AS b FROM samples ORDER BY id;",
          "SELECT array_agg(k) FROM f() AS x(k int,val int)","{1,2,3}"),
        c("record","v RECORD;","SELECT 42 AS k INTO v; RETURN v;","SELECT k FROM f() AS x(k text)",CallError("42804")),
        c(row,"v RECORD;","SELECT id AS k INTO v FROM samples LIMIT 1; RETURN v;","SELECT * FROM f()",CallError("42804"),"invalid","plpgsql_record_result"),
        c("SETOF "+row,"v RECORD;","RETURN QUERY SELECT id,reading::text FROM samples;","SELECT * FROM f()",CallError("42804"),"invalid","plpgsql_record_result"),
        c("int","v RECORD;","RETURN v.k;","SELECT f()",CallError("55000"),"invalid","postgresql.55000"),
        c("int","v samples%ROWTYPE;","RETURN v.missing;","SELECT f()",CallError("42703"),"invalid","postgresql.42703"),
        c("int","v RECORD;","SELECT id AS k INTO v FROM samples LIMIT 1; SELECT reading AS renamed INTO v FROM samples WHERE id=1; RETURN v.renamed;",
          "SELECT f()","10"),
        c("int","v RECORD;","SELECT 1 AS a INTO v; SELECT v.a+3 AS b, 4 AS c INTO v; RETURN v.b+v.c;",
          "SELECT f()","8"),
        c("text","v RECORD;","SELECT 1 AS a INTO v; SELECT 'new'::text AS a INTO v; RETURN v.a;",
          "SELECT f()","new"),
        c("int","v RECORD;","SELECT 1 AS a INTO v; SELECT 2 AS b INTO v WHERE false; RETURN v.b;",
          "SELECT f() IS NULL","t"),
        c("int","v RECORD;","SELECT 1 AS a INTO v; SELECT 2 AS b INTO v; RETURN v.a;",
          "SELECT f()",CallError("42703"),"invalid","postgresql.42703"),
        c("int","v RECORD;","SELECT 1 AS a INTO v; v:=ROW(2,3); RETURN v.f2;","SELECT f()","3"),
        c("int","v RECORD;","SELECT 1 AS a INTO v; SELECT 2 AS b INTO v; v.b:=7; RETURN v.b;",
          "SELECT f()","7"),
        c("int","v RECORD; x int;","x:=v.a; RETURN x;","SELECT f()",CallError("55000"),"invalid","postgresql.55000"),
        c("int","v RECORD;","RETURN v.a+1;","SELECT f()",CallError("55000"),"invalid","postgresql.55000"),
        c("boolean","v RECORD;","RETURN v.a IS NULL;","SELECT f()",CallError("55000"),"invalid","postgresql.55000"),
        # Known entry flags and closed ranges select the last descriptor.
        c("int","v RECORD;","SELECT 1 AS a INTO v; IF FOUND THEN SELECT 2 AS b INTO v; END IF; RETURN v.b;",
          "SELECT f()","2"),
        c("int","v RECORD;","IF FOUND THEN SELECT 1 AS a INTO v; END IF; RETURN v.a;",
          "SELECT f()",CallError("55000"),"invalid","postgresql.55000"),
        c("int","v RECORD;","SELECT 1 AS a INTO v; FOR i IN 1..2 LOOP SELECT i AS b INTO v; END LOOP; RETURN v.b;",
          "SELECT f()","2"),
        c("int","v RECORD;","SELECT 1 AS a INTO v; FOR i IN REVERSE 4..2 LOOP SELECT i AS b INTO v; END LOOP; RETURN v.b;",
          "SELECT f()","2"),
        c("int","v RECORD;","SELECT 1 AS a INTO v; FOR i IN 3..2 LOOP SELECT i AS b INTO v; END LOOP; RETURN v.a;",
          "SELECT f()","1"),
        c("int","v RECORD;","SELECT 1 AS a INTO v; FOR i IN 3..2 LOOP SELECT i AS b INTO v; END LOOP; RETURN v.b;",
          "SELECT f()",CallError("42703"),"invalid","postgresql.42703"),
        c("int","v RECORD;","SELECT 1 AS a INTO v WHERE false; IF FOUND THEN SELECT 2 AS b INTO v; END IF; RETURN v.a;",
          "SELECT f() IS NULL","t"),
        c("int","v RECORD;","SELECT 1 AS a INTO v; IF FOUND THEN SELECT 2 AS b INTO v; END IF; RETURN v.a;",
          "SELECT f()",CallError("42703"),"invalid","postgresql.42703"),
        c(row,"v samples%ROWTYPE;","IF found THEN RETURN v; END IF;","SELECT * FROM f()",CallError("2F005"),"invalid","postgresql.2F005"),
        c("int","x int;","IF FOUND THEN RETURN 3; END IF;",
          "SELECT f()",CallError("2F005"),"invalid","postgresql.2F005"),
        c("int","found boolean := true;","IF FOUND THEN RETURN 3; END IF;",
          "SELECT f()","3"),
        c("int","x int;","PERFORM 1; IF FOUND THEN RETURN 3; END IF;",
          "SELECT f()","3"),
        c("SETOF "+row,"c CURSOR(n int) FOR SELECT * FROM samples WHERE id>=c.n ORDER BY id;",
          "FOR v IN c(2) LOOP RETURN NEXT v; END LOOP;","SELECT array_agg(id) FROM f()","{2,3}"),
        c("SETOF words","x varchar(3) := 'a';","RETURN QUERY SELECT x;","SELECT v FROM f()","a"),
        c("SETOF words","x varchar(2) := 'a';","RETURN QUERY SELECT x;","SELECT v FROM f()",
          CallError("42804"),"invalid","plpgsql_record_result"),
    ]
    with connection(options) as psql, tempfile.TemporaryDirectory() as directory:
        path = Path(directory)/"schema.json"
        tables = [{"name":"samples","schema":"public","exposeUnqualified":True,"columns":[
            {"name":"id","type":"int","nullable":False},{"name":"reading","type":"int","nullable":True}]},
            {"name":"words","schema":"public","exposeUnqualified":True,"columns":[{"name":"v","type":"varchar(3)","nullable":True}]}]
        path.write_text(json.dumps({"tables":tables}))
        version=int(native(psql,"SHOW server_version_num"))
        assert version//10000==16
        native(psql,"CREATE TABLE public.samples(id int NOT NULL,reading int); CREATE TABLE public.words(v varchar(3)); INSERT INTO samples VALUES (1,10),(2,NULL),(3,30);")
        for sql,call,result,status,code in cases:
            for form in (sql,canonical(sql)):
                doc=report(path,form,status,code)
                if status=="valid" and "IF FOUND THEN RETURN 3; END IF;" in sql:
                    assert doc["invocationFlow"]["value"]==3 and doc["invocationFlow"]["arguments"]==[],doc
                if status=="valid" and (" RETURNS record " in sql or " RETURNS SETOF record " in sql):
                    assert any("caller-supplied descriptor" in text for text in doc["externalConditions"]),doc
                native(psql,"DROP FUNCTION IF EXISTS f();")
                native(psql,form)
                if isinstance(result,CallError):
                    native(psql,call,result.state)
                else:
                    real=native(psql,call)
                    assert real==result,(sql,call,result,real)
        record_loops(psql, path)
        # A repeated label is harmless for an immediate positional return.
        # A scalar record may also carry either descriptor to its consumer.
        fields=[{"name":"i","type":"int"},{"name":"j","type":"int"}]
        for many in [False,True]:
            send="RETURN NEXT v; RETURN NEXT v;" if many else "RETURN v;"
            typ="SETOF record" if many else "record"
            tail=" RETURN;" if many else ""
            query="SELECT * FROM f({}) AS r(i int,j int)"
            for projection,ok in [("7, 8",True),("7 AS x, 8 AS x",True),("7 AS x, 'x'::text AS x",False)]:
                src=function("n int",typ,"DECLARE v RECORD; BEGIN IF n>0 THEN "
                    "SELECT INTO v 5, 6; "+send+" ELSE SELECT INTO v "+projection+"; "+send+" END IF;"+tail+" END")
                for sql in (src,canonical(src)):
                    path.write_text(json.dumps({"tables": tables}))
                    if many:
                        report(path,sql,"unsupported","plpgsql_record_assignment")
                    else:
                        proof = report(path,sql)["recordAlternatives"]
                        assert proof["reachableOids"] == ([[23,23]] if ok else [[23,25],[23,23]]), proof
                    path.write_text(json.dumps({"tables":tables,"plpgsqlExpectedRecord":fields}))
                    if ok:
                        report(path,sql)
                    else:
                        # One arm alone fits. An argument chosen by the caller
                        # determines whether the other arm raises 42804.
                        report(path,sql,"unsupported","plpgsql_record_assignment")
                    if not ok:
                        # A known actual and an exact caller descriptor
                        # determine the selected branch and its tuple map.
                        meta={"tables":tables,"plpgsqlExpectedRecord":fields}
                        for value in [1,0,None]:
                            take=value==1
                            info=dict(meta,routineInvocationArguments=[value],routineInvocationNulls=[value is None])
                            path.write_text(json.dumps(info))
                            doc=report(path,sql,"valid" if take else "invalid",None if take else "postgresql.42804")
                            assert doc["assignmentEntry"]=={"rule":"positional","argument":value,"taken":take},doc
                        for guarded in [
                            {"tables":tables,"routineInvocationArguments":[1]},
                            dict(meta,routineInvocationArguments=[1],routineInvocationNulls=[True]),
                            dict(meta,routineInvocationArguments=["1"]),
                            dict(meta,routineInvocationArguments=[2147483648]),
                        ]:
                            path.write_text(json.dumps(guarded))
                            report(path,sql,"unsupported","plpgsql_record_assignment")
                        native(psql,"BEGIN;"+sql+";"+query.format("NULL")+";ROLLBACK","42804")
                    prefix="BEGIN;"+sql+";"
                    for value,expected in [(1,"5|6"),(0,"7|8")]:
                        stmt=prefix+query.format(value)+";ROLLBACK"
                        if value==0 and not ok:
                            native(psql,stmt,"42804")
                        else:
                            assert native(psql,stmt)=="\n".join([expected]*(2 if many else 1))
        # The original polymorphic row branches emit different tuple
        # types. A single descriptor does not fit both calls.
        originals={i:s for i,_,s in statements(SOURCE.read_text()) if i in (295,298)}
        for i,name,repetitions in [(295,"test_ret_set_rec_dyn",2),(298,"test_ret_rec_dyn",1)]:
            for sql in (originals[i],canonical(originals[i])):
                path.write_text(json.dumps({"tables":tables}))
                if repetitions == 2:
                    report(path,sql,"unsupported","plpgsql_record_assignment")
                else:
                    proof = report(path,sql)["recordAlternatives"]
                    assert proof["reachableOids"] == [[23,1700,25],[23,23,23]], proof
                fields=[{"name":n,"type":t} for n,t in zip("abc",["int","numeric","text"])]
                path.write_text(json.dumps({"tables":tables,"plpgsqlExpectedRecord":fields}))
                report(path,sql,"unsupported","plpgsql_record_assignment")
                for value,ok in [(1,True),(11,False)]:
                    meta={"tables":tables,"plpgsqlExpectedRecord":fields,"routineInvocationArguments":[value]}
                    path.write_text(json.dumps(meta))
                    doc=report(path,sql,"valid" if ok else "invalid",None if ok else "postgresql.42804")
                    assert doc["assignmentEntry"]=={"rule":"positional","argument":value,"taken":not ok},doc
                query="BEGIN;"+sql+";SELECT * FROM "+name+"({}) AS r(a int,b numeric,c text);ROLLBACK"
                assert native(psql,query.format(1))=="\n".join(["50|5|xxx"]*repetitions)
                native(psql,query.format(11),"42804")
        path.write_text(json.dumps({"tables":tables}))
        # Two structurally equal native tables have distinct composite type OIDs.
        tables.append({**tables[0],"name":"other_samples"})
        native(psql,"CREATE TABLE public.other_samples (LIKE public.samples); DROP FUNCTION IF EXISTS f();")
        old=routine("public.samples","v samples%ROWTYPE;","RETURN v;")
        native(psql,old)
        for result,status,state in [("samples","valid",None),("public.other_samples","invalid","42P13")]:
            new=routine(result,"v "+result+"%ROWTYPE;","RETURN v;").replace("CREATE FUNCTION","CREATE OR REPLACE FUNCTION",1)
            data={"tables":tables,"routineRegistry":{"searchPath":["public"],"definitions":[old.replace("FUNCTION f(","FUNCTION public.f(")]},
                  "routineCreation":{"currentSchema":"public","namespaces":["public"],"writableSchemas":["public"],"mayReplaceAll":True}}
            path.write_text(json.dumps(data))
            report(path,new,status)
            native(psql,new,state)
    print(f"Passed {len(cases)} original/canonical composite routine cases, {len(LOOPS)} record loops, six positional return branches, two upstream dynamic record definitions and two return-type identity replacements on PostgreSQL {version}.")


if __name__ == "__main__":
    main()
