#!/usr/bin/env python3
"""Check SQL and PL output parameters, return descriptors and replacement identity."""
import argparse
import json
from pathlib import Path
import tempfile

from check_plpgsql_query_cli import report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    opt=parser.parse_args()
    def fn(args,ret,body,lang="plpgsql"):
        return f"CREATE FUNCTION f({args}) {ret} LANGUAGE {lang} AS "+ "$$"+body+"$$"
    def proc(args,body,lang="plpgsql"):
        return f"CREATE PROCEDURE f({args}) LANGUAGE {lang} AS "+"$$"+body+"$$"
    cases=[
        (fn("OUT n int","","BEGIN n:=4; END"),"SELECT f()","4","","o"),
        (fn("n OUT int","RETURNS int","BEGIN n:=3; RETURN; END"),"SELECT f()","3","","o"),
        (fn("IN OUT n int","","BEGIN n:=n+2; END"),"SELECT f(3)","5","integer","b"),
        (fn("OUT b int,IN a int,INOUT c int","","BEGIN b:=$2+$3; c:=$3+7; END"),"SELECT * FROM f(1,5)","6|12","integer, integer","oib"),
        (fn("OUT x int,OUT y int","RETURNS SETOF record","BEGIN x:=3; y:=4; RETURN NEXT; END"),"SELECT * FROM f()","3|4","","oo"),
        (fn("OUT int,OUT int","","BEGIN $1:=1; $2:=2; END"),"SELECT column1,column2 FROM f()","1|2","","oo"),
        (fn("a int","RETURNS TABLE (x int,y int)","BEGIN x:=$1; $3:=2; RETURN NEXT; x:=4; y:=NULL; RETURN NEXT; END"),
          "SELECT x,y FROM f(3) ORDER BY x","3|2\n4|","integer","itt"),
        (fn("","RETURNS TABLE (x int)","BEGIN RETURN QUERY SELECT id FROM samples ORDER BY id; END"),"SELECT x FROM f() ORDER BY x","1\n2","","t"),
        (fn("INOUT n int","RETURNS SETOF int","BEGIN RETURN NEXT; n:=n+1; RETURN NEXT; RETURN; END"),"SELECT * FROM f(2) ORDER BY 1","2\n3","integer","b"),
        (fn("a int","RETURNS TABLE (x bigint,y int)","SELECT a,a+1","sql"),"SELECT x,y FROM f(3)","3|4","integer","itt"),
        (fn("OUT b int,IN a int,INOUT c int","","SELECT $1,$2","sql"),"SELECT b,c FROM f(1,3)","1|3","integer, integer","oib"),
        (fn("IN a int,OUT a int","","SELECT a","sql"),"SELECT f(4)","4","integer","io"),
        (fn("OUT n int","","SELECT 7","sql"),"SELECT f()","7","","o"),
        ("CREATE FUNCTION f(IN a int, OUT n int) LANGUAGE sql BEGIN ATOMIC SELECT a+3; END","SELECT f(5)","8","integer","io"),
        ("CREATE FUNCTION f(IN a int, OUT n int) LANGUAGE sql RETURN a+3","SELECT f(5)","8","integer","io"),
        (proc("IN i int,OUT x int,INOUT v text","BEGIN x:=i+2; v:='yes'; END"),"CALL f(3,NULL,'no')","5|yes","integer, text","iob"),
        (proc("OUT x int,OUT y int","SELECT 1,2","sql"),"CALL f(NULL,NULL)","1|2","","oo"),
        (proc("OUT x int","SELECT 1","sql"),"CALL f(NULL)","1","","o"),
    ]
    rejected=[
        (fn("OUT a int","RETURNS text","BEGIN a:=1; END"),"invalid","42P13"),
        (fn("","","SELECT 1","sql"),"invalid","42P13"),
        (fn("OUT a int,OUT b int","RETURNS int","SELECT 1,2","sql"),"invalid","42P13"),
        (fn("OUT a int","","BEGIN RETURN 1; END"),"invalid","42804"),
        (fn("a int","RETURNS TABLE (b int)","BEGIN RETURN NEXT 1; END"),"invalid","42804"),
        (fn("","RETURNS SETOF int","BEGIN RETURN NEXT; END"),"invalid","42601"),
        (fn("IN a int,OUT a int","","BEGIN RETURN; END"),"invalid","42P13"),
        (proc("OUT n int","SELECT true","sql"),"invalid","42P13"),
        (fn("OUT a int,IN b int","","SELECT a","sql"),"invalid","42703"),
    ]
    context={"currentSchema":"public","namespaces":["public"],"writableSchemas":["public"],"mayReplaceAll":True}
    def registry(*defs):
        return {"searchPath":["public"],"definitions":[s.replace(" f("," public.f(",1) for s in defs],
                "dropConditions":{"mayDropAll":True,"noDependents":True}}
    table={"schema":"public","name":"samples","exposeUnqualified":True,"columns":[{"name":"id","type":"int","nullable":False}]}
    with connection(opt) as pg,tempfile.TemporaryDirectory() as tmp:
        v=int(native(pg,"SHOW server_version_num"))
        assert v//10000==16
        path=Path(tmp)/"routines.json"
        def schema(reg=None):
            path.write_text(json.dumps({"tables":[table],**({"routineRegistry":reg,"routineCreation":context} if reg else {})}))
        native(pg,"CREATE TABLE samples(id int NOT NULL); INSERT INTO samples VALUES (1),(2)")
        def reset():
            native(pg,"DO $$DECLARE p record; BEGIN FOR p IN SELECT oid::regprocedure AS id FROM pg_proc WHERE proname='f' AND pronamespace='public'::regnamespace LOOP EXECUTE format('DROP ROUTINE %s',p.id); END LOOP; END$$")
        schema()
        for sql,call,expected,inputs,modes in cases:
            for form in (sql,canonical(sql)):
                reset()
                created=report(path,form)
                assert len(created["routineOutputColumns"])==sum(m in "obt" for m in modes),created
                assert all(c["nullable"] for c in created["routineOutputColumns"])
                native(pg,form)
                assert (got:=native(pg,call))==expected,(sql,call,got)
                metadata=native(pg,"SELECT oidvectortypes(proargtypes),array_to_string(proargmodes,'') FROM pg_proc WHERE proname='f' AND pronamespace='public'::regnamespace")
                assert metadata==inputs+"|"+modes,(sql,metadata)
                if call.startswith("CALL"):
                    schema(registry(sql)); result=report(path,call)
                    assert len(result["outputColumns"])==sum(m in "ob" for m in modes),(sql,result)
                    if len(result["outputColumns"])==2:
                        assert [c["name"] for c in result["outputColumns"]]==(["x","v"] if modes=="iob" else ["x","y"]),result
                    schema()
        for sql,status,state in rejected:
            reset()
            for form in (sql,canonical(sql)):
                doc=report(path,form,status)
                if sql == proc("OUT n int","SELECT true","sql"):
                    assert doc["diagnostic"]["code"]=="postgresql.42P13" and doc["assignmentTarget"]=="procedure-output",doc
                native(pg,form,state)
        pairs=[
            (fn("OUT n int","","BEGIN n:=1; END"),fn("OUT v int","","BEGIN v:=2; END"),True),
            (fn("n int","RETURNS int","SELECT 1","sql"),fn("INOUT n int","","SELECT 2","sql"),True),
            (fn("","RETURNS TABLE (n int)","SELECT 1","sql"),fn("OUT x int","RETURNS SETOF int","SELECT 2","sql"),True),
            (fn("OUT x int,OUT y int","","SELECT 1,2","sql"),fn("OUT x int,OUT y int","RETURNS record","SELECT 1,2","sql"),True),
            (fn("","RETURNS TABLE (x int,y int)","SELECT 1,2","sql"),fn("","RETURNS TABLE (x int,z int)","SELECT 2,3","sql"),False),
            (fn("","RETURNS TABLE (x int,y int)","SELECT 1,2","sql"),fn("","RETURNS TABLE (x int,y text)","SELECT 1,'a'","sql"),False),
            (proc("OUT x int","SELECT 1","sql"),proc("OUT y int","SELECT 2","sql"),False),
            (fn("IN a int,OUT n int","","SELECT a","sql"),fn("IN b int,OUT n int","","SELECT b","sql"),False),
        ]
        for old,fresh,valid in pairs:
            reset();native(pg,old);schema(registry(old))
            sql=fresh.replace("CREATE ","CREATE OR REPLACE ",1)
            for form in (sql,canonical(sql)):
                doc=report(path,form,"valid" if valid else "invalid")
                if valid: assert len(doc["outputRoutineRegistry"]["definitions"])==1
                native(pg,form,None if valid else "42P13")
        for kind,sig in [("PROCEDURE","int"),("PROCEDURE","int,text"),("ROUTINE","int,text")]:
            reset()
            decl=proc("IN n int,OUT x text","SELECT 'ok'","sql")
            native(pg,decl);schema(registry(decl))
            sql=f"DROP {kind} f({sig})"
            doc=report(path,sql)
            assert doc["routineDropped"] and doc["outputRoutineRegistry"]["definitions"]==[]
            native(pg,sql)
        # Function result labels and procedure result labels differ for an
        # unnamed singleton OUT. CALL counts output placeholders as arguments.
        for decl,call,label in [(fn("OUT int","","BEGIN $1:=1; END"),"SELECT * FROM f()","f"),
                                (proc("OUT int","BEGIN $1:=1; END"),"CALL f(NULL)","column1")]:
            reset();schema();native(pg,decl)
            assert report(path,decl)["routineOutputColumns"][0]["name"]==label
            real=native(pg,call+"\n"+r"\gdesc")
            assert real.split("|")[0]==label,(decl,real)
        for count in (100,101):
            reset()
            decl=proc(",".join("OUT x"+str(i)+" int" for i in range(count)),"BEGIN RETURN; END")
            schema();report(path,decl);native(pg,decl)
            schema(registry(decl))
            call="CALL f("+",".join(["NULL"]*count)+")"
            if count==100:
                assert len(report(path,call)["outputColumns"])==count
                native(pg,call)
            else:
                report(path,call,"invalid","postgresql.54023");native(pg,call,"54023")
        # CALL compares every supplied position; persistent identity uses inputs.
        p1="CREATE PROCEDURE p1.pick(IN x int,OUT y text) LANGUAGE sql AS $$SELECT 'one'$$"
        p2="CREATE PROCEDURE p2.pick(IN x int,OUT y int) LANGUAGE sql AS 'SELECT 2'"
        native(pg,"CREATE SCHEMA p1; CREATE SCHEMA p2; "+p1+"; "+p2)
        reg={"searchPath":["p1","p2","public"],"definitions":[p1,p2],"dropConditions":{"mayDropAll":True,"noDependents":True}}
        schema(reg)
        for call,winner,value in [("CALL pick(1,0)","p2","2"),("CALL pick(1,0::text)","p1","one")]:
            doc=report(path,call)
            assert doc["resolvedProcedure"]["schema"]==winner and doc["resolvedProcedure"]["inputTypes"]==["INTEGER"],doc
            assert native(pg,"SET search_path=p1,p2,public; "+call)==value
        sql="DROP PROCEDURE pick(int,int)"
        assert report(path,sql)["outputRoutineRegistry"]["definitions"]==[p1]
        native(pg,"SET search_path=p1,p2,public; "+sql)
        assert native(pg,"SELECT to_regprocedure('p2.pick(int)') IS NULL")=="t"
    print(f"Passed {len(cases)} routine signatures/calls, {len(rejected)} rejection pairs, {len(pairs)} replacement pairs, singleton descriptor labels, 100/101-position CALL boundaries, and qualified CALL/DROP overload and identity checks on PostgreSQL {v}.")


if __name__=="__main__":
    main()
