#!/usr/bin/env python3
"""Compare implicit SELECT tails in PL/pgSQL assignment and IF expressions with PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import tempfile

from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args=parser.parse_args()
    sources={i:sql for i,_,sql in statements(SOURCE.read_text())}
    with connection(args) as pg, tempfile.TemporaryDirectory() as folder:
        assert int(native(pg,"SHOW server_version_num"))//10000==16
        path=Path(folder)/"catalog.json"
        def table(name,cols):
            return {"name":name,"schema":"public","exposeUnqualified":True,"columns":[
                {"name":n,"type":t,"nullable":True} for n,t in cols]}
        tables=[table("room",[("roomno","int")]),table("wslot",[("roomno","int")])]
        native(pg,"CREATE TABLE room(roomno int); CREATE TABLE wslot(roomno int); INSERT INTO room VALUES(2),(4)")
        path.write_text(json.dumps({"tables":tables}))
        scalar=function("n int","int","DECLARE x int; BEGIN x := roomno FROM room ORDER BY roomno LIMIT n;RETURN x;END")
        qualified=function("n int","int","<<outer_block>> DECLARE x int; BEGIN outer_block.x := roomno FROM room "
                           "WHERE roomno=n; RETURN x; END outer_block")
        branch=function("n int","int","BEGIN IF roomno>2 FROM room WHERE roomno=n THEN RETURN 1; "
                        "ELSIF count(*)=0 FROM room WHERE roomno=n THEN RETURN 2; ELSE RETURN 3; END IF; END")
        for source,call,expected in [
            (scalar,"f(0) IS NULL,f(1)","t|2"),
            (qualified,"f(2),f(7) IS NULL","2|t"),
            (branch,"f(2),f(4),f(9)","3|1|2")]:
            for ddl in (source,canonical(source)):
                report(path,ddl)
                assert native(pg,"BEGIN;"+ddl+"; SELECT "+call+";ROLLBACK") == expected
        for ddl in (scalar, canonical(scalar)):
            native(pg,"BEGIN;"+ddl+"; SELECT f(2)","21000")
        many=function("","int","BEGIN IF roomno>1 FROM room THEN RETURN 1; ELSE RETURN 0; END IF; END")
        for ddl in (many,canonical(many)):
            report(path,ddl)
            native(pg,"BEGIN;"+ddl+"; SELECT f()","21000")
        path.write_text(json.dumps({"tables":tables,"triggerInvocation":{
            "schema":"public","table":"wslot","operation":"insert","timing":"before","rowLevel":True}}))
        for ddl in (sources[26],canonical(sources[26])):
            assert report(path,ddl)["triggerInvocationChecked"]
            setup="BEGIN;"+ddl+"; CREATE TRIGGER validate_room BEFORE INSERT ON wslot FOR EACH ROW EXECUTE FUNCTION tg_wslot_biu();"
            assert native(pg,setup+"INSERT INTO wslot VALUES(4) RETURNING roomno;ROLLBACK")=="4"
            native(pg,setup+"INSERT INTO wslot VALUES(3)","P0001")
        native(pg,"CREATE TABLE pslot(slotname text, slotlink text);CREATE TABLE hub(name text,comment text);"
                  "CREATE TABLE hslot(slotname text,hubname text,slotno int);"
                  "INSERT INTO pslot VALUES('out','HS.a');INSERT INTO hub VALUES('h','line');"
                  "INSERT INTO hslot VALUES('HS.a','h',8)")
        for ddl in (sources[91],canonical(sources[91])):
            assert native(pg,"BEGIN;"+ddl+";SELECT pslot_slotlink_view('out'::bpchar);ROLLBACK")=="line slot 8"
    print("PL query values matched zero/one/multiple rows, original IF trigger firings and the original FROM-assignment routine")


if __name__ == "__main__":
    main()
