#!/usr/bin/env python3
"""Compare PL/pgSQL data and event trigger contexts with actual PostgreSQL 16 firings."""
import argparse
import json
from pathlib import Path
import tempfile

from check_plpgsql_query_cli import report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def definition(body, kind="trigger", args=""):
    return f"CREATE FUNCTION f({args}) RETURNS {kind} LANGUAGE plpgsql AS $$ {body} $$"


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    with connection(ap.parse_args()) as pg, tempfile.TemporaryDirectory() as folder:
        version=int(native(pg,"SHOW server_version_num"))
        assert version//10000==16
        path=Path(folder)/"schema.json"
        tables=[{"schema":"public","name":"samples","exposeUnqualified":True,"columns":[
                {"name":"id","type":"int","nullable":False},{"name":"v","type":"int","nullable":True}]},
                {"schema":"public","name":"audit","exposeUnqualified":True,"columns":[
                {"name":"note","type":"text","nullable":True}]}]
        def site(op,timing="before",row=True,**extra):
            return {"schema":"public","table":"samples","operation":op,"timing":timing,"rowLevel":row,**extra}
        def metadata(ctx=None):
            path.write_text(json.dumps({"tables":tables,**({"triggerInvocation":ctx} if ctx else {})}))
        native(pg,"CREATE TABLE samples(id int NOT NULL,v int);CREATE TABLE audit(note text); INSERT INTO samples VALUES(1,10)")
        modify="BEGIN ASSERT TG_OP='INSERT' AND TG_WHEN='BEFORE' AND TG_LEVEL='ROW'; NEW.v:=NEW.id+1; RETURN NEW; END"
        cases=[
            (modify,site("insert"),"BEFORE INSERT ON samples FOR EACH ROW","INSERT INTO samples VALUES(5,0) RETURNING v","6"),
            ("BEGIN RETURN NULL; END",site("insert"),"BEFORE INSERT ON samples FOR EACH ROW",
             "INSERT INTO samples VALUES(6,1); SELECT count(*) FROM samples","1"),
            ("BEGIN NEW.v:=OLD.v+NEW.id; RETURN NEW; END",site("update"),"BEFORE UPDATE ON samples FOR EACH ROW",
             "UPDATE samples SET v=0 RETURNING v","11"),
            ("BEGIN INSERT INTO audit VALUES(TG_OP); RETURN OLD; END",site("delete"),"BEFORE DELETE ON samples FOR EACH ROW",
             "DELETE FROM samples RETURNING v;SELECT note FROM audit","10\nDELETE"),
            ("BEGIN ASSERT OLD.id IS NULL; NEW.v:=99; RETURN NEW; END",site("insert","after"),
             "AFTER INSERT ON samples FOR EACH ROW","INSERT INTO samples VALUES(2,3); SELECT v FROM samples WHERE id=2","3"),
            ("DECLARE n int; BEGIN SELECT v INTO n FROM new_rows; INSERT INTO audit VALUES(n::text); RETURN NULL; END",
             site("insert","after",False,newTable="new_rows"),
             "AFTER INSERT ON samples REFERENCING NEW TABLE AS new_rows FOR EACH STATEMENT",
             "INSERT INTO samples VALUES(2,62); SELECT note FROM audit","62"),
            ("DECLARE n int; old_v int; BEGIN SELECT v INTO n FROM new_rows; SELECT v INTO old_v FROM old_rows;"
             "INSERT INTO audit VALUES((n-old_v)::text); RETURN NULL; END",site("update","after",False,oldTable="old_rows",newTable="new_rows"),
             "AFTER UPDATE ON samples REFERENCING OLD TABLE AS old_rows NEW TABLE AS new_rows FOR EACH STATEMENT",
             "UPDATE samples SET v=19; SELECT note FROM audit","9"),
            ("BEGIN ASSERT TG_NARGS=1 AND TG_ARGV[0]='first'; RETURN NEW; END",site("insert"),"BEFORE INSERT ON samples FOR EACH ROW",
             "INSERT INTO samples VALUES(9,77) RETURNING id","9"),
            ("BEGIN ASSERT TG_OP='TRUNCATE' AND TG_LEVEL='STATEMENT'; RETURN NULL; END",site("truncate","after",False),
             "AFTER TRUNCATE ON samples FOR EACH STATEMENT","TRUNCATE samples; SELECT count(*) FROM samples","0"),
        ]
        for body,ctx,registration,call,result in cases:
            sql=definition(body);metadata(ctx)
            for spelling in (sql,canonical(sql)):
                assert report(path,spelling)["triggerInvocationChecked"]
                ddl="CREATE TRIGGER tg "+registration+" EXECUTE FUNCTION f('first')"
                assert native(pg,"BEGIN;"+spelling+";"+ddl+";"+call+";ROLLBACK")==result,(sql,result)
        metadata()
        for sql in [definition("BEGIN RETURN NULL; END"),definition("BEGIN RETURN OLD; END"),definition("BEGIN RETURN NEW; END")]:
            report(path,sql)
            native(pg,"BEGIN;"+sql+";SELECT f()","0A000")
        event=definition("BEGIN INSERT INTO audit VALUES(TG_EVENT || '/' || TG_TAG); END","event_trigger")
        for spelling in (event,canonical(event)):
            report(path,spelling)
            assert native(pg,"BEGIN;"+spelling+";CREATE EVENT TRIGGER et ON ddl_command_start EXECUTE FUNCTION f();"
                          "CREATE TABLE test_ddl(x int); SELECT note FROM audit;ROLLBACK")=="ddl_command_start/CREATE TABLE"
            native(pg,"BEGIN;"+spelling+";SELECT f()","0A000")
        for kind in ["trigger","event_trigger"]:
            bad=definition("BEGIN RETURN; END",kind,"x int")
            report(path,bad,"invalid","postgresql.42P13")
            native(pg,bad,"42P13")
        for body,kind,reason,state in [("BEGIN RETURN; END","trigger","plpgsql_return","42601"),
                                      ("BEGIN RETURN 1; END","event_trigger","plpgsql_return","42804")]:
            bad=definition(body,kind)
            report(path,bad,"invalid",reason)
            native(pg,bad,state)
        no_return=definition("BEGIN END")
        report(path,no_return,"unsupported","routine_plpgsql_fallthrough")
        native(pg,"BEGIN;"+no_return+";CREATE TRIGGER tg BEFORE INSERT ON samples FOR EACH ROW EXECUTE FUNCTION f();"
               "INSERT INTO samples VALUES(3,3)","2F005")
        metadata(site("insert"))
        missing=definition("BEGIN NEW.missing:=1; RETURN NEW; END")
        report(path,missing,"invalid","postgresql.42703")
        native(pg,"BEGIN;"+missing+";CREATE TRIGGER tg BEFORE INSERT ON samples FOR EACH ROW EXECUTE FUNCTION f();"
               "INSERT INTO samples VALUES(3,3)","42703")
        metadata(site("insert",newTable="new_rows"))
        report(path,definition("BEGIN RETURN NULL; END"),"unsupported","trigger_invocation_context")
        native(pg,"BEGIN;"+definition("BEGIN RETURN NULL; END")+";CREATE TRIGGER tg BEFORE INSERT ON samples "
               "REFERENCING NEW TABLE AS new_rows FOR EACH STATEMENT EXECUTE FUNCTION f()","42P17")
        print(f"Passed {len(cases)} original/canonical trigger firings, event trigger DDL-tag observation, "
              f"generic record returns, direct-call errors, signature, field and missing-return controls on PostgreSQL {version}.")


if __name__=="__main__":
    main()
