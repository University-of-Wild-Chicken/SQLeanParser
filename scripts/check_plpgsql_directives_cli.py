#!/usr/bin/env python3
"""Compare PL compiler directives, aliases and return descriptors with stock PostgreSQL 16."""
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
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    with connection(ap.parse_args()) as pg, tempfile.TemporaryDirectory() as folder:
        version = int(native(pg,"SHOW server_version_num"))
        assert version // 10000 == 16
        path = Path(folder)/"schema.json"
        tables = [{"schema":"public","name":"int8_tbl","exposeUnqualified":True,"columns":[
                    {"name":"q1","type":"bigint","nullable":True},{"name":"q2","type":"bigint","nullable":True}]},
                  {"schema":"public","name":"foo","exposeUnqualified":True,"columns":[
                    {"name":"f1","type":"int","nullable":True},{"name":"f2","type":"text","nullable":True}]}]
        path.write_text(json.dumps({"tables":tables}))
        native(pg,"CREATE TABLE int8_tbl(q1 bigint,q2 bigint); INSERT INTO int8_tbl VALUES(1,21),(2,22);"
                  "CREATE TABLE foo(f1 int, f2 text); INSERT INTO foo VALUES (3,'a'),(4,'b')")
        def f(args,body,out="int"):
            return f"CREATE OR REPLACE FUNCTION f({args}) RETURNS {out} LANGUAGE plpgsql AS $p$"+body+"$p$"

        actual={i:s for i,_,s in statements(SOURCE.read_text())}
        for i,expected in [(770,"42,42"),(772,"1,2")]:
            for sql in [actual[i],canonical(actual[i])]:
                report(path,sql)
                native(pg,sql)
                assert native(pg,"SELECT string_agg(q1::text,',' ORDER BY q2) FROM conflict_test()") == expected
        for i,wants_details in [(494,False),(497,True)]:
            for sql in [actual[i],canonical(actual[i])]:
                report(path,sql)
                native(pg,sql)
                args=[*pg,"-XAtq","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose"]
                proc=subprocess.run(args,input="SELECT stricttest()",text=True,capture_output=True,timeout=20)
                assert proc.returncode and "P0003" in proc.stderr and ("parameters:" in proc.stderr)==wants_details,proc.stderr

        cases = [
            (f("x int","DECLARE first ALIAS FOR $1; second ALIAS FOR first; BEGIN second:=1+x; RETURN $1; END"),"SELECT f(8)","9"),
            (f("x int","DECLARE outer_x ALIAS FOR f.x; x int:=19; BEGIN outer_x:=x; RETURN $1; END"),"SELECT f(8)","19"),
            (f("","DECLARE v int:=3; a ALIAS FOR v; BEGIN DECLARE v int:=7; BEGIN a:=a+v; END; RETURN v; END"),"SELECT f()","10"),
            (f("","DECLARE r foo%ROWTYPE; a ALIAS FOR r; BEGIN a.f1:=11; RETURN r.f1; END"),"SELECT f()","11"),
            (f("","#variable_conflict use_column\n#variable_conflict use_variable\nDECLARE q1 bigint:=8; x bigint; BEGIN SELECT q1 INTO x FROM int8_tbl; RETURN x; END","bigint"),"SELECT f()","8"),
            (f("","#option dump\nBEGIN RETURN 1; END"),"SELECT f()","1"),
        ]
        for sql,run,result in cases:
            for spelling in [sql,canonical(sql)]:
                native(pg,"DROP FUNCTION IF EXISTS f();DROP FUNCTION IF EXISTS f(integer)")
                report(path,spelling)
                native(pg,spelling)
                assert native(pg,run)==result,(sql,result)

        clash = f("","#variable_conflict error\nDECLARE q1 bigint:=7; x bigint; BEGIN SELECT q1 INTO x FROM int8_tbl; RETURN x; END","bigint")
        native(pg,"DROP FUNCTION IF EXISTS f()")
        report(path,clash,"invalid","postgresql.42702")
        native(pg,clash+"; SELECT f()","42702")
        for body,state,code in [
            ("DECLARE a ALIAS FOR missing; BEGIN RETURN 1; END","42704","postgresql.42704"),
            ("DECLARE v CONSTANT int:=1; a ALIAS FOR v; BEGIN a:=2; RETURN v; END","22005","plpgsql_constant")]:
            src=f("",body)
            native(pg,"DROP FUNCTION IF EXISTS f()")
            report(path,src,"invalid",code)
            native(pg,src,state)
        # In a specialized data trigger, aliased NEW has the firing table's fixed row type.
        trigger=f("","DECLARE image ALIAS FOR NEW; BEGIN image.f1:=image.f1+8; RETURN image; END","trigger")
        meta={"schema":"public","table":"foo","operation":"insert","timing":"before","rowLevel":True}
        path.write_text(json.dumps({"tables":tables,"triggerInvocation":meta}))
        for sql in [trigger,canonical(trigger)]:
            report(path,sql)
            assert native(pg,"BEGIN;"+sql+";CREATE TRIGGER tg BEFORE INSERT ON foo FOR EACH ROW EXECUTE FUNCTION f();"
                          "INSERT INTO foo VALUES(1,'x') RETURNING f1;ROLLBACK")=="9"
        print(f"Passed four exact compiler-directive sources and canonical pairs, {len(cases)} alias and directive pairs, "
              f"trigger alias mutation and diagnostic controls on PostgreSQL {version}.")


if __name__=="__main__":
    main()
