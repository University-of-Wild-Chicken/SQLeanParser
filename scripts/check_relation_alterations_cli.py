#!/usr/bin/env python3
"""Cross-check ALTER relation forms against PostgreSQL 16 and project their catalog transitions."""
import argparse
from collections import Counter
import json
import os
import re
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_create_schema_cli import native
from check_foreign_definitions_cli import render
from check_postgresql_cli import ROOT, connection, run, sql_literal

PROFILE = "sqlean-pg16-relation-alterations-v0.1"
CONTROLS = [
    ("ALTER TABLE tab ALTER x DROP EXPRESSION", "55000"),
    ("ALTER TABLE tab ALTER x DROP EXPRESSION IF EXISTS", "00000"),
    ("ALTER TABLE tab ALTER z DROP EXPRESSION IF EXISTS", "42703"),
    ("ALTER TABLE tab ALTER z DROP IDENTITY IF EXISTS", "42703"),
    ("ALTER TABLE tab ALTER x DROP IDENTITY", "55000"),
    ("ALTER TABLE tab ALTER x DROP IDENTITY IF EXISTS", "00000"),
    ("ALTER TABLE tab ALTER x ADD GENERATED ALWAYS AS IDENTITY", "55000"),
    ("ALTER TABLE tab ALTER z RESTART", "42703"),
    ("ALTER TABLE tab ALTER x RESTART", "55000"),
    ("ALTER TABLE tab ALTER x OPTIONS (DROP opt)", "42809"),
    ("ALTER FOREIGN TABLE tab OPTIONS (DROP opt)", "42809"),
    ("ALTER VIEW tab SET (check_option=local)", "42809"),
    ("ALTER TABLE tab ADD CHECK(DEFAULT)", "42601"),
    ("ALTER TABLE tab ALTER CONSTRAINT unknown NOT DEFERRABLE", "42704"),
    ("ALTER TABLE tab SET (parallel_workers=2048)", "22023"),
    ("ALTER TABLE tab SET (parallel_workers=4)", "00000"),
    ("ALTER TABLE tab SET (vacuum_index_cleanup=false,toast.vacuum_index_cleanup=on)", "00000"),
    ("ALTER TABLE tab RESET (parallel_workers)", "00000"),
    ("ALTER TABLE tab ALTER z SET (n_distinct=0)", "42703"),
    ("ALTER TABLE tab ALTER x SET (n_distinct=4)", "00000"),
    ("ALTER TABLE tab ALTER x RESET (foo)", "00000"),
    ("ALTER TABLE tab VALIDATE CONSTRAINT unknown", "42704"),
    ("ALTER TABLE tab VALIDATE CONSTRAINT ck", "00000"),
    ("ALTER TABLE tab ALTER x DROP EXPRESSION IF EXISTS", "00000"),
    ("ALTER TABLE tab ALTER gen DROP EXPRESSION", "00000"),
    ("ALTER TABLE tab SET ACCESS METHOD missing_am", "42704"),
    ("ALTER TABLE tab SET TABLESPACE missing_ts", "42704"),
    ("ALTER INDEX idx ATTACH PARTITION missing", "42809"),
    ("ALTER TABLE tab DETACH PARTITION absent", "42P17"),
    ("ALTER TABLE tab ATTACH PARTITION missing DEFAULT", "42P17"),
    ("ALTER TABLE ALL IN TABLESPACE pg_default SET TABLESPACE pg_default", "00000"),
    ("ALTER TABLE ONLY tab ADD COLUMN IF NOT EXISTS extra integer", "00000"),
    ("ALTER TABLE tab ADD extra SETOF int", "00000"),
    ("ALTER TABLE tab ADD extra SETOF int ARRAY[1]", "00000"),
    ("ALTER TABLE ONLY tab ADD COLUMN IF NOT EXISTS x int", "00000"),
    ("ALTER FOREIGN TABLE ft OPTIONS (ADD tag 'one')", "00000"),
    ("ALTER FOREIGN TABLE ft OPTIONS (DROP missing)", "42704"),
    ("ALTER FOREIGN TABLE ft OPTIONS (ADD keep 'again')", "42710"),
    ("ALTER FOREIGN TABLE ft ALTER x OPTIONS (ADD tag 'column')", "00000"),
    ("ALTER FOREIGN TABLE ft ALTER x OPTIONS (DROP absent)", "42704"),
]

# Use relation OIDs to read local, TOAST, index and foreign option storage separately.
RELS = """SELECT coalesce(jsonb_agg(jsonb_build_object('id',jsonb_build_object('schema',nspname,'name',relname),
 'kind',relkind,'owned',pg_has_role(relowner,'USAGE'),'systemProtected',false,'hasChildren',relhassubclass,
 'empty',true,'physicalSlots',relnatts,'columns',coalesce((SELECT jsonb_agg(jsonb_build_object(
 'name',a.attname,'type',t.typname,'ordinal',a.attnum,'notNull',a.attnotnull,'identity',a.attidentity,
 'generated',a.attgenerated,'defaultSql',pg_get_expr(d.adbin,d.adrelid),'options',public.sqlean_opts(a.attoptions),
 'foreignOptions',public.sqlean_opts(a.attfdwoptions)) ORDER BY a.attnum) FROM pg_attribute a
 JOIN pg_type t ON t.oid=a.atttypid LEFT JOIN pg_attrdef d ON adrelid=a.attrelid AND adnum=a.attnum
 WHERE a.attrelid=c.oid AND a.attnum>0 AND NOT a.attisdropped),'[]'::jsonb),
 'constraints',coalesce((SELECT jsonb_agg(jsonb_build_object('name',conname,'kind',contype,'validated',convalidated,
 'deferrable',condeferrable,'deferred',condeferred,'independent',true) ORDER BY conname) FROM pg_constraint WHERE conrelid=c.oid),'[]'::jsonb),
 'options',public.sqlean_opts(reloptions),'toastOptions',(SELECT public.sqlean_opts(reloptions) FROM pg_class WHERE oid=c.reltoastrelid),
 'foreignOptions',public.sqlean_opts(ftoptions),'foreignValidatorAbsent',coalesce((SELECT fdwvalidator=0 FROM pg_foreign_data_wrapper w
 JOIN pg_foreign_server sv ON sv.srvfdw=w.oid WHERE sv.oid=ftserver),false),'tablespace',coalesce(ts.spcname,dt.spcname),
 'accessMethod',amname) ORDER BY nspname COLLATE "C",relname COLLATE "C"),'[]'::jsonb) FROM pg_class c JOIN pg_namespace n ON n.oid=relnamespace
 LEFT JOIN pg_foreign_table f ON f.ftrelid=c.oid LEFT JOIN pg_am am ON am.oid=relam
 LEFT JOIN pg_tablespace ts ON ts.oid=reltablespace JOIN pg_database db ON datname=current_database() JOIN pg_tablespace dt ON dt.oid=dattablespace
 WHERE nspname='public' AND relname IN ('tab','idx','ft')"""

SETUP = """CREATE FUNCTION public.sqlean_opts(opts text[]) RETURNS jsonb LANGUAGE sql IMMUTABLE
 AS $$ SELECT coalesce(jsonb_agg(jsonb_build_array(option_name,option_value) ORDER BY option_name COLLATE "C"),'[]'::jsonb)
 FROM pg_options_to_table(opts) $$;
 CREATE TABLE tab(x int, s text, gen int GENERATED ALWAYS AS (x+1) STORED, CONSTRAINT ck CHECK (x>0)) WITH (parallel_workers=1);
 CREATE INDEX idx ON tab(x);
 CREATE FOREIGN DATA WRAPPER bare NO HANDLER NO VALIDATOR;
 CREATE SERVER bound FOREIGN DATA WRAPPER bare;
 CREATE FOREIGN TABLE ft(x int) SERVER bound OPTIONS (keep 'original');"""

def cases():
    generated = [r for r in json.loads((ROOT / "fixtures/postgresql_grammar/synthetic.json").read_text()) if r["grammar_family"] == "AlterTableStmt"]
    upstream = [r for r in map(json.loads,(ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()) if r["grammar_family"] == "AlterTableStmt"]
    assert len(generated) == len(upstream) == 50
    return [(r["sql"],"corpus",None) for r in generated + upstream] + [(s,"control",c) for s,c in CONTROLS]

def snapshot(pg,sqls):
    state = json.loads(native(pg,"""SELECT json_build_object('database',current_database(),'schemas',ARRAY(SELECT nspname FROM pg_namespace),
      'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
      'searchPath',current_schemas(true),'tablespaces',ARRAY(SELECT spcname FROM pg_tablespace),
      'writableSpaces',ARRAY(SELECT spcname FROM pg_tablespace WHERE has_tablespace_privilege(oid,'CREATE')),
      'defaultSpace',(SELECT spcname FROM pg_database JOIN pg_tablespace ON dattablespace=pg_tablespace.oid WHERE datname=current_database()),
      'methods',ARRAY(SELECT amname FROM pg_am WHERE amtype='t'),'superuser',rolsuper) FROM pg_roles WHERE rolname=current_user"""))
    state["closedNames"] = sorted({n.lower() for sql,_,_ in sqls for n in re.findall(r"[a-zA-Z_][a-zA-Z0-9_]*",sql)})
    state["relations"] = json.loads(native(pg,RELS))
    return state

def normalize(rels):
    for r in rels:
        for field in ("options","foreignOptions","toastOptions"):
            if r[field] is not None: r[field].sort()
        for c in r["columns"]:
            c["options"].sort()
            c["foreignOptions"].sort()
    return rels

def refute(lean_root,path,rejections):
    cases_path = path.with_name("rejected.json")
    cases_path.write_text(json.dumps(rejections))
    code = """import Tests.RelationAlterations
#eval show IO Nat from do
  let some s ← IO.getEnv "SQLEAN_ALTER_SCHEMA" | throw (IO.userError "missing catalog")
  let some f ← IO.getEnv "SQLEAN_ALTER_CASES" | throw (IO.userError "missing cases")
  SQLean.Tests.checkRelationAlterationRefutations s f
"""
    env={**os.environ,"SQLEAN_ALTER_SCHEMA":str(path),"SQLEAN_ALTER_CASES":str(cases_path)}
    p=subprocess.run(["lake","env","lean","--stdin"],input=code,text=True,capture_output=True,cwd=lean_root,env=env,timeout=120)
    assert p.returncode==0 and p.stdout.strip()==str(len(rejections)),(p.stdout,p.stderr)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--binary",type=Path,default=ROOT/".lake/build/bin/sqlean")
    ap.add_argument("--lean-root",type=Path,default=ROOT)
    ap.add_argument("--local-bin",required=True)
    args=ap.parse_args()
    rows=cases()
    counts=Counter()
    rejected=[]
    with connection(args) as pg,TemporaryDirectory() as tmp:
        native(pg,SETUP)
        path=Path(tmp)/"schema.json"
        path.write_text(json.dumps({"tables":[],"relationAlterState":snapshot(pg,rows)}))
        observe="""CREATE FUNCTION pg_temp.alter_probe(q text) RETURNS jsonb LANGUAGE plpgsql AS $$ DECLARE data jsonb;
        BEGIN EXECUTE q; data:=("""+RELS+"""); RAISE EXCEPTION USING ERRCODE='ZX001';
        EXCEPTION WHEN SQLSTATE 'ZX001' THEN RETURN jsonb_build_array('00000',data);
        WHEN OTHERS THEN RETURN jsonb_build_array(SQLSTATE,NULL); END $$;"""
        forms=[]
        for sql,group,expected in rows:
            raw=subprocess.run([args.binary,"--postgres"],input=sql,text=True,capture_output=True,timeout=20)
            if raw.returncode:
                assert sql=="ALTER TABLE witness_1 . * SET LOGGED;" and group=="corpus", (sql,raw.stderr)
                forms.append((sql,"raw rejection","42601"))
                continue
            pretty=raw.stdout.strip()
            assert render(args.binary,pretty)==pretty,sql
            forms.extend([(sql,group,expected),(pretty,group,expected)])
        batch=observe+"\n"+"\n".join("SELECT pg_temp.alter_probe("+sql_literal(q)+");" for q,_,_ in forms)
        outcomes=list(map(json.loads,run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input=batch).stdout.splitlines()))
        i=0
        while i<len(forms):
            sql,group,expected=forms[i]
            if group=="raw rejection":
                assert outcomes[i][0]==expected
                i+=1
                continue
            assert outcomes[i]==outcomes[i+1],(sql,outcomes[i],outcomes[i+1])
            for j in (i,i+1):
                code,rels=outcomes[j]
                written=forms[j][0]
                if expected: assert expected==code,(written,expected,code)
                proc=subprocess.run([args.binary,"--assurance","contract","--schema",path],input=written,text=True,capture_output=True,timeout=25)
                response=json.loads(proc.stdout)
                if response.get("profile")!=PROFILE:
                    assert group=="corpus",(written,response)
                    counts["legacy"]+=1
                    continue
                counts[group,code]+=1
                assert response["status"]==("valid" if code=="00000" else "invalid"),(written,code,response)
                if code=="00000":
                    assert normalize(response["outputRelationAlterState"]["relations"])==rels,(written,response["outputRelationAlterState"]["relations"],rels)
                else:
                    assert response["diagnostic"]["code"]=="postgresql."+code,(written,code,response)
                    rejected.append((written,code))
            i+=2
        assert counts["legacy"]<=90,counts
        refute(args.lean_root,path,rejected)
    print(f"PASS: {len(forms)} PostgreSQL source/canonical outcomes, {len(rejected)} Lean refutations, {dict(counts)}")

if __name__=="__main__":
    main()
