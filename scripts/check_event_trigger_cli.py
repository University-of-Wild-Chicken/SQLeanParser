#!/usr/bin/env python3
"""Verify PG16 command-tag admissibility and event trigger catalog transitions."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection, run, sql_literal

PROFILE="sqlean-pg16-event-trigger-v0.1"
HEADER=ROOT/"fixtures/postgresql_event_triggers/cmdtaglist.h"
SHA="a14f43f4c58a641da9458c5be1af87fd7e271764e6e284b7dc699d2abb939095"
EVENTS=("ddl_command_start","table_rewrite")
SETUP="""CREATE ROLE observer; CREATE SCHEMA events;
CREATE FUNCTION events.h() RETURNS event_trigger LANGUAGE plpgsql AS 'BEGIN END';
CREATE FUNCTION events.i() RETURNS integer LANGUAGE SQL RETURN 0;
CREATE FUNCTION public.h() RETURNS integer LANGUAGE SQL RETURN 3"""
BOOT="sqlean_test"
CASES=[
    (BOOT, "CREATE EVENT TRIGGER watcher ON ddl_command_end WHEN TAG IN ('alter table','CREATE TYPE','ALTER TABLE') EXECUTE FUNCTION events.h()",None),
    (BOOT, "ALTER EVENT TRIGGER watcher ENABLE REPLICA",None),
    (BOOT, "ALTER EVENT TRIGGER watcher ENABLE ALWAYS",None),
    (BOOT, "ALTER EVENT TRIGGER watcher DISABLE",None),
    (BOOT, "ALTER EVENT TRIGGER watcher ENABLE",None),
    (BOOT, "CREATE EVENT TRIGGER watcher ON sql_drop EXECUTE PROCEDURE events.h()", "42710"),
    (BOOT, "CREATE EVENT TRIGGER bad ON sql_drop EXECUTE PROCEDURE h()", "42P17"),
    (BOOT, "CREATE EVENT TRIGGER bad ON sql_drop EXECUTE PROCEDURE missing()", "42883"),
    (BOOT, "CREATE EVENT TRIGGER bad ON login EXECUTE FUNCTION events.h()", "42601"),
    (BOOT, "CREATE EVENT TRIGGER bad ON sql_drop WHEN TAG IN ('CREATE TABLE') AND tag IN ('DROP TABLE') EXECUTE FUNCTION events.h()", "42601"),
    (BOOT, "CREATE EVENT TRIGGER bad ON sql_drop WHEN other IN ('CREATE TABLE') EXECUTE FUNCTION events.h()", "42601"),
    ("observer","CREATE EVENT TRIGGER denied ON sql_drop EXECUTE FUNCTION events.h()","42501"),
    ("observer","ALTER EVENT TRIGGER watcher DISABLE","42501"),
    (BOOT,"ALTER EVENT TRIGGER absent DISABLE","42704"),
]


def registry(psql,actor):
    functions=json.loads(native(psql,"""SELECT json_agg(json_build_object('schema',nspname,'name',proname,
      'eventResult',prorettype='event_trigger'::regtype) ORDER BY nspname,proname) FROM pg_proc JOIN pg_namespace n
      ON pronamespace=n.oid WHERE nspname IN ('events','public') AND pronargs=0 AND proname IN ('h','i')"""))
    triggers=json.loads(native(psql,"""SELECT coalesce(json_agg(json_build_object('name',evtname,'owner',pg_get_userbyid(evtowner),
      'event',evtevent,'filters',coalesce(evttags,'{}'),'function',json_build_object('schema',nspname,'name',proname,
      'eventResult',prorettype='event_trigger'::regtype),'mode',CASE evtenabled WHEN 'O' THEN 'origin' WHEN 'R' THEN 'replica'
      WHEN 'A' THEN 'always' ELSE 'disabled' END) ORDER BY evtname),'[]') FROM pg_event_trigger JOIN pg_proc p ON p.oid=evtfoid
      JOIN pg_namespace n ON n.oid=p.pronamespace"""))
    return {"actor":actor,"superuser":actor==BOOT,"searchPath":["pg_catalog","public"],
            "usableSchemas":["pg_catalog","public","events"],"functions":functions,"triggers":triggers}


def cert(path,sql,status,sqlstate=None):
    proc=invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
    report=json.loads(proc.stdout)
    assert (proc.returncode,report["status"],report["profile"])==(EXIT_CODES[status],status,PROFILE),(sql,report)
    if sqlstate: assert report["diagnostic"]["code"]=="postgresql."+sqlstate,(sql,report)
    return report


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--local-bin",required=True);args=ap.parse_args()
    assert hashlib.sha256(HEADER.read_bytes()).hexdigest()==SHA
    entries=re.findall(r'^PG_CMDTAG\(\w+, "([^"]+)", (true|false), (true|false), (?:true|false)\)',HEADER.read_text(),re.M)
    assert len(entries)==192
    src=[json.loads(x) for x in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    sqls=[r["sql"] for r in src if r["grammar_family"] in {"CreateEventTrigStmt","AlterEventTrigStmt"}]
    for sql in sqls:
        rendered=canonical(sql)
        assert canonical(rendered)==rendered,sql
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"catalog.json"
        for render in (False,True):
            with connection(args) as psql:
                native(psql,SETUP)
                for actor,sql,error in CASES:
                    before=registry(psql,actor)
                    path.write_text(json.dumps({"tables":[],"eventTriggerState":before}))
                    text=canonical(sql) if render else sql
                    report=cert(path,text,"invalid" if error else "valid",error)
                    native(psql,"SET ROLE "+actor+"; "+text,error)
                    if not error: assert report["outputEventTriggerState"]==registry(psql,actor),(sql,report)
                if render: continue
                path.write_text(json.dumps({"tables":[],"eventTriggerState":registry(psql,BOOT)}))
                commands=["""CREATE FUNCTION pg_temp.test_tag(cmd text) RETURNS text LANGUAGE plpgsql AS $$
                    BEGIN EXECUTE cmd; EXECUTE 'DROP EVENT TRIGGER probe'; RETURN '00000';
                    EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;"""]
                expected=[]
                for tag,ddl,rewrite in entries:
                    for event,flag in zip(EVENTS,(ddl,rewrite)):
                        error=None if flag=="true" else ("42601" if tag=="???" and event!= "table_rewrite" else "0A000")
                        sql=f"CREATE EVENT TRIGGER probe ON {event} WHEN tag IN ({sql_literal(tag.lower())}) EXECUTE FUNCTION events.h()"
                        cert(path,sql,"invalid" if error else "valid",error)
                        commands.append("SELECT pg_temp.test_tag("+sql_literal(sql)+");")
                        expected.append(error or "00000")
                actual=run([*psql,"-XAtq","-v","ON_ERROR_STOP=1"],input="\n".join(commands)).stdout.splitlines()
                assert actual==expected,[(i,x,y) for i,(x,y) in enumerate(zip(actual,expected)) if x!=y][:5]
    print(f"PASS: {len(sqls)} event trigger sources, {2*len(CASES)} original/canonical catalog checks, {2*len(entries)} native command-tag checks")


if __name__=="__main__": main()
