#!/usr/bin/env python3
"""Compare certified rewrite rules with pg_rewrite, relation dependencies and rewritten DML."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import ROOT, connection

PROFILE="sqlean-pg16-rule-v0.1"
PATH="SET search_path=app,pg_catalog,public;"
SETUP="""CREATE SCHEMA app; SET search_path=app,pg_catalog,public; CREATE ROLE reader; GRANT USAGE ON SCHEMA app TO reader;
 CREATE TABLE t(id integer, v integer); CREATE TABLE audit(a int,b int); CREATE VIEW v AS SELECT id,v FROM t;
 CREATE TABLE dest(id integer,v integer); CREATE SEQUENCE seq;"""
TARGETS="""SELECT json_agg(json_build_object('schema',n.nspname,'name',c.relname,'kind',c.relkind,
 'owned',pg_has_role(c.relowner,'USAGE'),'systemProtected',false,'droppedAttributes',
 EXISTS(SELECT 1 FROM pg_attribute WHERE attrelid=c.oid AND attisdropped)) ORDER BY c.relname)
 FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace WHERE n.nspname='app'"""
RULES="""SELECT coalesce(json_agg(json_build_object('schema',n.nspname,'relation',c.relname,'name',r.rulename,
 'event',CASE r.ev_type WHEN '1' THEN 'SELECT' WHEN '2' THEN 'UPDATE' WHEN '3' THEN 'INSERT' WHEN '4' THEN 'DELETE' END,
 'instead',r.is_instead,'qualified',r.ev_qual::text<>'<>','enabled',r.ev_enabled) ORDER BY c.relname,r.rulename),'[]')
 FROM pg_rewrite r JOIN pg_class c ON c.oid=r.ev_class JOIN pg_namespace n ON n.oid=c.relnamespace WHERE n.nspname='app'"""
OIDS="""SELECT coalesce(json_agg(json_build_array(c.relname,r.rulename,r.oid::bigint) ORDER BY c.relname,r.rulename),'[]')
 FROM pg_rewrite r JOIN pg_class c ON c.oid=r.ev_class WHERE c.relnamespace='app'::regnamespace"""
CASES=[
 ("CREATE RULE suppress AS ON INSERT TO t WHERE new.id < 0 DO INSTEAD NOTHING",None),
 ("CREATE RULE suppress AS ON INSERT TO t DO NOTHING","42710"),
 ("CREATE OR REPLACE RULE suppress AS ON INSERT TO t WHERE id < 1 DO INSTEAD NOTHING",None),
 ("CREATE RULE audit_w AS ON UPDATE TO t WHERE new.v <> old.v DO ALSO INSERT INTO audit VALUES(old.v,new.v)",None),
 ("CREATE RULE log_pair AS ON INSERT TO dest DO ALSO (; INSERT INTO audit(a,b) VALUES(NEW.id,NEW.v); NOTIFY changed, 'dest row';)",None),
 ("CREATE RULE sign AS ON DELETE TO t DO ALSO NOTIFY deleted",None),
 ("CREATE RULE nothing AS ON INSERT TO audit DO ALSO NOTHING",None),
 ("CREATE RULE push AS ON INSERT TO v DO INSTEAD INSERT INTO t(id,v) VALUES(new.id,new.v)",None),
 ("CREATE RULE bad AS ON UPDATE TO t WHERE new.id <> old.id DO ALSO NOTIFY chan","42P17"),
 ("CREATE RULE bad AS ON SELECT TO t DO INSTEAD SELECT id,v FROM dest","42809"),
 ('CREATE RULE "_RETURN" AS ON SELECT TO v DO INSTEAD SELECT id,v FROM dest',"55000"),
 ('CREATE OR REPLACE RULE "_RETURN" AS ON SELECT TO v DO INSTEAD SELECT id,v FROM dest',None),
 ('CREATE OR REPLACE RULE "_RETURN" AS ON SELECT TO v DO INSTEAD SELECT id,v AS wrong FROM dest',"42P17"),
 ('CREATE OR REPLACE RULE "_RETURN" AS ON SELECT TO v DO INSTEAD SELECT id FROM dest',"42P17"),
 ('CREATE OR REPLACE RULE "_RETURN" AS ON SELECT TO v DO INSTEAD SELECT id::bigint AS id,v FROM dest',"42P17"),
 ('CREATE OR REPLACE RULE "_RETURN" AS ON SELECT TO v DO INSTEAD (SELECT id,v FROM dest; SELECT id,v FROM t)',"0A000"),
 ('CREATE OR REPLACE RULE "_RETURN" AS ON SELECT TO v DO INSTEAD NOTHING',"0A000"),
 ('CREATE OR REPLACE RULE "_RETURN" AS ON SELECT TO v DO ALSO SELECT id,v FROM dest',"0A000"),
 ('CREATE RULE "_RETURN" AS ON UPDATE TO t DO INSTEAD NOTHING',"42P17"),
 ("CREATE RULE bad AS ON SELECT TO seq DO INSTEAD SELECT 1","42809"),
 ("CREATE RULE simple AS ON DELETE TO dest DO ALSO UPDATE audit SET b=9 WHERE a=12",None),
 ("CREATE RULE returning_bad AS ON INSERT TO dest DO ALSO INSERT INTO t VALUES(4,2) RETURNING id,v","0A000"),
 ("CREATE RULE returning_bad AS ON INSERT TO dest DO INSTEAD INSERT INTO t VALUES(4,2) RETURNING id","42P17"),
 ("CREATE RULE guard AS ON INSERT TO t DO NOTHING","42501"),
]
COLUMNS={"t":["id","v"],"dest":["id","v"],"v":["id","v"],"audit":["a","b"],"seq":["last_value","log_cnt","is_called"]}


def run(psql,d,render):
    native(psql,SETUP)
    for i,(sql,error) in enumerate(CASES):
        pre=PATH+("SET ROLE reader;" if i==len(CASES)-1 else "")
        snap=lambda q:json.loads(native(psql,pre+q))
        state={"database":native(psql,"SELECT current_database()"),"searchPath":["app","pg_catalog","public"],
               "usableSchemas":["app","pg_catalog","public"],"targets":snap(TARGETS),"rules":snap(RULES)}
        tables=[{"schema":"app","name":t,"exposeUnqualified":True,"columns":[{"name":n,"type":"integer" if t!="seq" else
                 ("boolean" if n=="is_called" else "bigint")} for n in cols]} for t,cols in COLUMNS.items()]
        path=Path(d)/"schema.json"
        path.write_text(json.dumps({"tables":tables,"ruleState":state}))
        before=snap(OIDS)
        cmd=render(sql)
        proc=invoke(["--assurance","contract","--schema",str(path)],stdin=cmd)
        assert proc.stdout,(sql,proc.stderr)
        r=json.loads(proc.stdout)
        status="invalid" if error else "valid"
        assert (r["status"],r["profile"],proc.returncode)==(status,PROFILE,EXIT_CODES[status]),(sql,r)
        if error:
            assert r["diagnostic"]["code"]=="postgresql."+error,(sql,r)
        native(psql,pre+cmd,error)
        actual=snap(RULES)
        expected=state["rules"] if error else r["outputRules"]
        key=lambda row:(row["relation"],row["name"])
        assert sorted(actual,key=key)==sorted(expected,key=key),(sql,actual,expected)
        after=snap(OIDS)
        assert all(row in after for row in before),(sql,before,after)
        if error:
            assert before==after
        if i==0:
            native(psql,"ALTER TABLE app.t ENABLE ALWAYS RULE suppress")
    native(psql,PATH+"INSERT INTO t VALUES (-1,8),(1,2); UPDATE t SET v=5 WHERE id=1; INSERT INTO dest VALUES(7,11); INSERT INTO v VALUES(8,15)")
    for table, fields, order, expected_rows in [
            ("t","id,v","id",[[1,5],[8,15]]),("audit","a,b","a",[[2,5],[7,11]]),("v","id,v","id",[[7,11]])]:
        result=json.loads(native(psql,PATH+f"SELECT json_agg(ARRAY[{fields}] ORDER BY {order}) FROM {table}"))
        assert result==expected_rows,(table,result,expected_rows)
    deps=native(psql,PATH+"""SELECT array_agg(DISTINCT c.relname ORDER BY c.relname) FROM pg_rewrite r JOIN pg_depend d
      ON d.classid='pg_rewrite'::regclass AND d.objid=r.oid AND d.refclassid='pg_class'::regclass
      JOIN pg_class c ON c.oid=d.refobjid WHERE r.rulename='audit_w'""")
    assert deps=="{audit,t}",deps


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    rows=[r["sql"] for r in map(json.loads,(ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines())
          if r["grammar_family"]=="RuleStmt"]
    accepted=0
    for sql in rows:
        proc=invoke(["--postgres"],stdin=sql)
        if proc.returncode:
            continue
        rendered=proc.stdout.strip()
        assert canonical(rendered)==rendered,sql
        accepted+=1
    assert len(rows)==50 and accepted>=37,(len(rows),accepted)
    for render in (lambda s:s,canonical):
        with connection(args) as psql, TemporaryDirectory() as d:
            run(psql,d,render)
    print(f"PASS: {accepted}/{len(rows)} pinned rules round-trip; {2*len(CASES)} native rule SQLSTATE/catalog "
          "comparisons and two firing sequences verified row rewrites, view output and dependencies")


if __name__=="__main__":
    main()
