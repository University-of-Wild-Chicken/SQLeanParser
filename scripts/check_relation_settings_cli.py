#!/usr/bin/env python3
"""Compare ALTER relation settings with PG16 physical attributes, index flags and rule/trigger modes."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import ROOT, connection

PROFILE="sqlean-pg16-relation-settings-v0.1"
PATH="SET search_path=app,pg_catalog,public;"
SETUP="""CREATE SCHEMA app; SET search_path=app,pg_catalog,public;
 CREATE ROLE limited; GRANT USAGE ON SCHEMA app TO limited;
 CREATE TABLE t (id int PRIMARY KEY, txt text NOT NULL, v int);
 CREATE TABLE plain(i int); CREATE UNIQUE INDEX txt_idx ON t(txt) INCLUDE(v);
 CREATE INDEX expr_idx ON t ((v+1)); CREATE UNIQUE INDEX nul_idx ON t(v); CREATE INDEX nonunique ON t(v);
 CREATE VIEW vw AS SELECT id FROM t; CREATE RULE signal AS ON DELETE TO t DO ALSO NOTIFY sig;
 CREATE FUNCTION trig() RETURNS trigger AS $$ BEGIN RETURN NEW; END $$ LANGUAGE plpgsql;
 CREATE TRIGGER user_event BEFORE INSERT ON t FOR EACH ROW EXECUTE FUNCTION trig();
 CREATE TABLE child(ref int REFERENCES t(id)); CREATE TABLE published(i int); CREATE PUBLICATION pub FOR TABLE published;
 ALTER TABLE plain OWNER TO limited;"""
SNAP="""SELECT json_agg(json_build_object(
 'schema',n.nspname,'name',r.relname,'kind',r.relkind,'owned',pg_has_role(r.relowner,'USAGE'),
 'systemProtected',false,'hasChildren',EXISTS(SELECT FROM pg_inherits WHERE inhparent=r.oid),
 'hasOwnedSequences',EXISTS(SELECT FROM pg_depend d JOIN pg_class seq ON seq.oid=d.objid AND seq.relkind='S'
 WHERE d.refobjid=r.oid AND d.classid='pg_class'::regclass AND d.refclassid=d.classid AND d.deptype IN ('i','a')),
 'published',EXISTS(SELECT FROM pg_publication_rel WHERE prrelid=r.oid),
 'referencesUnlogged',EXISTS(SELECT FROM pg_constraint c JOIN pg_class o ON o.oid=c.confrelid WHERE c.contype='f'
 AND c.conrelid=r.oid AND o.oid<>r.oid AND o.relpersistence='u'),
 'referencedByLogged',EXISTS(SELECT FROM pg_constraint c JOIN pg_class o ON o.oid=c.conrelid WHERE c.contype='f'
 AND c.confrelid=r.oid AND o.oid<>r.oid AND o.relpersistence='p'),
 'persistence',r.relpersistence,'rowSecurity',r.relrowsecurity,'forceSecurity',r.relforcerowsecurity,'identity',r.relreplident,
 'columns',(SELECT coalesce(json_agg(json_build_object('name',a.attname,'ordinal',a.attnum,'statistics',a.attstattarget,
 'defaultStorage',t.typstorage,'storage',a.attstorage,'compression',a.attcompression::text,
 'indexExpression',coalesce(i.indkey[a.attnum-1]=0 AND a.attnum<=i.indnkeyatts,false)) ORDER BY a.attnum),'[]')
 FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid LEFT JOIN pg_index i ON i.indexrelid=a.attrelid
 WHERE a.attrelid=r.oid AND a.attnum>0 AND NOT a.attisdropped),
 'indexes',(SELECT coalesce(json_agg(json_build_object('name',ic.relname,'keys',i.indkey::smallint[],
 'unique',i.indisunique,'immediate',i.indimmediate,'expressions',i.indexprs IS NOT NULL,'isPartial',i.indpred IS NOT NULL,
 'notNull',NOT EXISTS(SELECT FROM unnest(i.indkey) WITH ORDINALITY k(num,pos)
 JOIN pg_attribute a ON a.attnum=k.num AND a.attrelid=r.oid WHERE pos<=i.indnkeyatts AND NOT a.attnotnull),
 'replica',i.indisreplident) ORDER BY ic.relname),'[]') FROM pg_index i JOIN pg_class ic ON ic.oid=i.indexrelid WHERE i.indrelid=r.oid),
 'triggers',(SELECT coalesce(json_agg(json_build_object('name',tgname,'internal',tgisinternal,'mode',tgenabled)
 ORDER BY tgname),'[]') FROM pg_trigger WHERE tgrelid=r.oid),
 'rules',(SELECT coalesce(json_agg(json_build_object('name',rulename,'internal',false,'mode',ev_enabled)
 ORDER BY rulename),'[]') FROM pg_rewrite WHERE ev_class=r.oid)) ORDER BY r.relname)
 FROM pg_class r JOIN pg_namespace n ON n.oid=r.relnamespace WHERE n.nspname='app'"""
CASES=[
 ("ALTER TABLE t ENABLE ROW LEVEL SECURITY, FORCE ROW LEVEL SECURITY",None),
 ("ALTER TABLE ONLY t NO FORCE ROW LEVEL SECURITY, DISABLE ROW LEVEL SECURITY",None),
 ("ALTER TABLE t ENABLE ALWAYS TRIGGER user_event, ENABLE REPLICA RULE signal",None),
 ("ALTER TABLE t DISABLE TRIGGER ALL, DISABLE RULE signal",None),
 ("ALTER TABLE t ENABLE TRIGGER USER, ENABLE ALWAYS RULE signal",None),
 ("ALTER TABLE t ENABLE TRIGGER ALL, ENABLE RULE signal",None),
 ("ALTER TABLE t DISABLE TRIGGER missing","42704"),("ALTER TABLE t DISABLE RULE missing","42704"),
 ("ALTER TABLE IF EXISTS gone ENABLE ROW LEVEL SECURITY",None),
 ("ALTER TABLE gone ENABLE ROW LEVEL SECURITY","42P01"),
 ("ALTER VIEW vw FORCE ROW LEVEL SECURITY","42809"),
 ("ALTER VIEW t FORCE ROW LEVEL SECURITY","42809"),
 ("ALTER TABLE t REPLICA IDENTITY FULL",None),("ALTER TABLE t REPLICA IDENTITY USING INDEX txt_idx",None),
 ("ALTER TABLE t REPLICA IDENTITY NOTHING",None),("ALTER TABLE t REPLICA IDENTITY DEFAULT",None),
 ("ALTER TABLE t REPLICA IDENTITY USING INDEX nul_idx","42809"),
 ("ALTER TABLE t REPLICA IDENTITY USING INDEX nonunique","42809"),
 ("ALTER TABLE t ALTER txt SET STATISTICS 10001, ALTER v SET STATISTICS -1",None),
 ("ALTER TABLE t ALTER 1 SET STATISTICS 100","0A000"),("ALTER TABLE t ALTER txt SET STATISTICS -2","22023"),
 ("ALTER TABLE t ALTER missing SET STATISTICS 0","42703"),
 ("ALTER INDEX expr_idx ALTER 1 SET STATISTICS 150",None),("ALTER INDEX txt_idx ALTER 2 SET STATISTICS 10","0A000"),
 ("ALTER TABLE t ALTER txt SET STORAGE EXTERNAL, ALTER txt SET COMPRESSION pglz",None),
 ("ALTER TABLE t ALTER txt SET STORAGE MAIN, ALTER txt SET COMPRESSION lz4",None),
 ("ALTER TABLE t ALTER txt SET STORAGE DEFAULT, ALTER txt SET COMPRESSION DEFAULT",None),
 ("ALTER TABLE t ALTER id SET COMPRESSION lz4","0A000"),("ALTER TABLE t ALTER id SET STORAGE EXTENDED","0A000"),
 ("ALTER TABLE t ALTER txt SET STORAGE bad","22023"),("ALTER TABLE t ALTER txt SET COMPRESSION bad","22023"),
 ("ALTER TABLE t SET WITHOUT OIDS",None),("ALTER TABLE plain SET UNLOGGED",None),("ALTER TABLE plain SET LOGGED",None),
 ("ALTER TABLE plain SET UNLOGGED, SET LOGGED","0A000"),("ALTER TABLE published SET UNLOGGED","55000"),
 ("ALTER TABLE t SET UNLOGGED","42P16"),("ALTER TABLE t DISABLE TRIGGER USER","42501"),
 ("ALTER TABLE plain ENABLE ROW LEVEL SECURITY",None)
]


def run(psql,path,render):
    native(psql,SETUP)
    for i,(sql,error) in enumerate(CASES):
        prefix=PATH+("SET ROLE limited;" if i>=len(CASES)-2 else "")
        relations=json.loads(native(psql,prefix+SNAP))
        state=dict(database=native(psql,"SELECT current_database()"),searchPath=["app","pg_catalog","public"],
                   usableSchemas=["app","pg_catalog","public"],superuser=i<len(CASES)-2,lz4=True,
                   closedNames=["gone"]+[r["name"] for r in relations],relations=relations)
        path.write_text(json.dumps({"tables":[],"relationSettings":state}))
        cmd=render(sql)
        proc=invoke(["--assurance","contract","--schema",str(path)],stdin=cmd)
        assert proc.stdout,(sql,proc.stderr)
        r=json.loads(proc.stdout)
        status="invalid" if error else "valid"
        assert (r["status"],r["profile"],proc.returncode)==(status,PROFILE,EXIT_CODES[status]),(sql,r)
        if error:
            assert r["diagnostic"]["code"]=="postgresql."+error,(sql,r)
        native(psql,prefix+cmd,error)
        actual=json.loads(native(psql,PATH+("SET ROLE limited;" if i>=len(CASES)-2 else "")+SNAP))
        expected=relations if error else r["outputRelationSettings"]["relations"]
        assert actual==expected,(sql,[(a['name'],{k:(v,b[k]) for k,v in a.items() if v!=b[k]})
                     for a,b in zip(actual,expected) if a!=b])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    for render in (lambda s:s,canonical):
        with connection(args) as psql, TemporaryDirectory() as d:
            run(psql,Path(d)/"settings.json",render)
    print(f"PASS: {2*len(CASES)} native ALTER relation catalog/SQLSTATE comparisons, including atomic changes, "
          "trigger and rewrite firing modes, RLS, persistence, replica identity, attribute and index storage")


if __name__=="__main__":
    main()
