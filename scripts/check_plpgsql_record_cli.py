#!/usr/bin/env python3
"""Compare table row types, procedural record assignments and composite routine returns with PostgreSQL 16."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import tempfile

from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


@dataclass(frozen=True)
class CallError:
    state: str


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
        c("int","v RECORD;","RETURN v.k;","SELECT f()",CallError("55000"),"unsupported"),
        c("int","v samples%ROWTYPE;","RETURN v.missing;","SELECT f()",CallError("42703"),"invalid","postgresql.42703"),
        c("int","v RECORD;","SELECT id AS k INTO v FROM samples LIMIT 1; SELECT reading AS renamed INTO v FROM samples WHERE id=1; RETURN v.renamed;",
          "SELECT f()","10","unsupported","plpgsql_record_assignment"),
        c(row,"v samples%ROWTYPE;","IF found THEN RETURN v; END IF;","SELECT * FROM f()",CallError("2F005"),"unsupported","routine_plpgsql_fallthrough"),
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
                if status=="valid" and (" RETURNS record " in sql or " RETURNS SETOF record " in sql):
                    assert any("caller-supplied descriptor" in text for text in doc["externalConditions"]),doc
                native(psql,"DROP FUNCTION IF EXISTS f();")
                native(psql,form)
                if isinstance(result,CallError):
                    native(psql,call,result.state)
                else:
                    real=native(psql,call)
                    assert real==result,(sql,call,result,real)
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
    print(f"Passed {len(cases)} original/canonical composite routine cases and two return-type identity replacements on PostgreSQL {version}.")


if __name__ == "__main__":
    main()
