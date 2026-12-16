#!/usr/bin/env python3
"""Compare SECURITY LABEL with stock PostgreSQL 16 and its upstream dummy provider."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import ROOT, connection

PROFILE="sqlean-pg16-security-label-v0.1"
SOURCE=ROOT/"fixtures/security_label/dummy_seclabel.c"
SOURCE_SHA="9d0cadbd3cd345d45e25df3d9926f21fa5af93d29baf4b43c7d4274d3e553b19"
SETUP="""CREATE SCHEMA app; CREATE ROLE reader; CREATE ROLE outsider;
 GRANT USAGE ON SCHEMA app TO reader,outsider; CREATE TABLE app.t(a int, b text);
 ALTER TABLE app.t OWNER TO reader; CREATE VIEW app.v AS SELECT a FROM app.t;
 CREATE TABLE app."between"(x int); CREATE FUNCTION app."authorization"() RETURNS int LANGUAGE SQL RETURN 1;
 CREATE INDEX ix ON app.t(a); CREATE DOMAIN app.grade AS integer;
 CREATE FUNCTION app.f(i int) RETURNS int AS 'SELECT $1' LANGUAGE SQL;
 CREATE FUNCTION app.mod_f(numeric) RETURNS numeric RETURN $1;
 CREATE PROCEDURE app.p(text) AS 'SELECT 1' LANGUAGE SQL;
 CREATE PUBLICATION label_pub; SELECT lo_create(120001);"""
# Build the object catalog by identity. Labels are queried independently, including shared objects.
OBJECTS="""WITH o(cl,id,ns,n,k,owner,args,arr,cols) AS (
 SELECT 'pg_class',c.oid,'app',c.relname,c.relkind::text,c.relowner,'{}'::oid[],NULL::oid,
 (SELECT coalesce(json_agg(json_build_array(attname,attnum) ORDER BY attnum),'[]')
 FROM pg_attribute WHERE attrelid=c.oid AND attnum>0 AND NOT attisdropped) FROM pg_class c
 WHERE c.relnamespace='app'::regnamespace
 UNION ALL SELECT 'pg_proc',oid,'app',proname,prokind::text,proowner,proargtypes::oid[],NULL,'[]'::json
 FROM pg_proc WHERE pronamespace='app'::regnamespace
 UNION ALL SELECT 'pg_type',t.oid,n.nspname,t.typname,t.typtype::text,t.typowner,'{}',nullif(t.typarray,0),'[]'::json
 FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace WHERE t.oid IN ('integer'::regtype,'int[]'::regtype,'text'::regtype,'app.grade'::regtype,
 'numeric'::regtype,'numeric[]'::regtype)
 UNION ALL SELECT 'pg_namespace',oid,NULL,nspname,'',nspowner,'{}',NULL,'[]'::json FROM pg_namespace WHERE nspname='app'
 UNION ALL SELECT 'pg_database',oid,NULL,datname,'',datdba,'{}',NULL,'[]'::json FROM pg_database WHERE datname=current_database()
 UNION ALL SELECT 'pg_publication',oid,NULL,pubname,'',pubowner,'{}',NULL,'[]'::json FROM pg_publication
 UNION ALL SELECT 'pg_language',oid,NULL,lanname,'',lanowner,'{}',NULL,'[]'::json FROM pg_language WHERE lanname='plpgsql'
 UNION ALL SELECT 'pg_authid',oid,NULL,rolname,'',NULL,'{}',NULL,'[]'::json FROM pg_roles WHERE rolname='reader'
 UNION ALL SELECT 'pg_largeobject',oid,NULL,oid::text,'',lomowner,'{}',NULL,'[]'::json FROM pg_largeobject_metadata)
 SELECT json_agg(json_build_object('catalog',cl,'oid',id::bigint,'schema',ns,'name',n,'kind',k,
 'owned',coalesce(pg_has_role(owner,'USAGE'),false),'args',array(SELECT a::bigint FROM unnest(args) AS a),
 'arrayOid',arr::bigint,'columns',cols) ORDER BY cl,id) FROM o"""
LABELS="""SELECT coalesce(json_agg(json_build_object('address',json_build_object('catalog',classoid::regclass::text,
 'oid',objoid::bigint,'subId',objsubid),'provider',provider,'label',label) ORDER BY classoid,objoid,objsubid),'[]')
 FROM (SELECT * FROM pg_seclabel UNION ALL SELECT objoid,classoid,0,provider,label FROM pg_shseclabel) l"""
CASES=[
    ("SECURITY LABEL FOR 'unknown' ON TABLE t IS 'classified'","22023"),
    ("SECURITY LABEL ON TABLE t IS 'unclassified'",None),
    ("SECURITY LABEL FOR dummy ON COLUMN app.t.b IS 'classified'",None),
    ("SECURITY LABEL ON TABLE t IS 'secret'",None),
    ("SECURITY LABEL FOR dummy ON COLUMN t.b IS NULL",None),
    ("SECURITY LABEL ON SCHEMA app IS 'top secret'",None),
    ("SECURITY LABEL ON VIEW app.v IS 'classified'",None),
    ("SECURITY LABEL ON TYPE app.grade IS 'classified'",None),
    ("SECURITY LABEL ON TYPE numeric(5,'2') IS 'classified'",None),
    ("SECURITY LABEL ON TYPE numeric(5,2) IS NULL",None),
    ("SECURITY LABEL ON TYPE SETOF numeric(5,'2') ARRAY[1] IS 'secret'",None),
    ("SECURITY LABEL ON TYPE numeric(5,1+1) IS NULL","42601"),
    ("SECURITY LABEL ON TYPE numeric(0,'2') IS NULL","22023"),
    ("SECURITY LABEL ON DOMAIN numeric(5,'2') IS NULL","42809"),
    ("SECURITY LABEL ON DOMAIN app.grade IS NULL",None),
    ("SECURITY LABEL ON FUNCTION app.f(int) IS 'classified'",None),
    ("SECURITY LABEL ON FUNCTION app.mod_f(numeric(5,'2')) IS 'classified'",None),
    ("SECURITY LABEL ON ROUTINE mod_f(IN numeric(5,'2')) IS NULL",None),
    ("SECURITY LABEL ON FUNCTION app.mod_f(numeric(5,1+1)) IS NULL","42601"),
    ("SECURITY LABEL ON ROUTINE f IS NULL",None),
    ("SECURITY LABEL ON PROCEDURE p(text) IS 'top secret'",None),
    ("SECURITY LABEL ON ROLE reader IS 'classified'",None),
    ("SECURITY LABEL ON PUBLICATION label_pub IS 'classified'",None),
    ("SECURITY LABEL ON PROCEDURAL LANGUAGE plpgsql IS 'secret'",None),
    ("SECURITY LABEL ON LARGE OBJECT 120001 IS 'classified'",None),
    ("SECURITY LABEL ON TYPE SETOF INT IS 'classified'",None),
    ("SECURITY LABEL ON TYPE INT ARRAY [1] IS NULL",None),
    ("SECURITY LABEL ON TYPE SETOF INT ARRAY IS 'classified'",None),
    ("SECURITY LABEL ON TYPE SETOF INT ARRAY [2] IS NULL",None),
    ("SECURITY LABEL ON FUNCTION AUTHORIZATION IS 'unclassified'",None),
    ("SECURITY LABEL ON TABLE BETWEEN IS 'classified'",None),
    ("SECURITY LABEL ON LARGE OBJECT 1.25 IS NULL","22P02"),
    ("SECURITY LABEL ON LARGE OBJECT -2147483649 IS NULL","22003"),
    ("SECURITY LABEL ON INDEX app.ix IS 'classified'","42809"),
    ("SECURITY LABEL ON CONVERSION q IS NULL","42809"),
    ("SECURITY LABEL ON TABLE app.v IS 'classified'","42809"),
    ("SECURITY LABEL ON TABLE t IS 'other'","42602"),
    ("SECURITY LABEL ON TABLE t IS ''","42602"),
]
LIMITED=[
    ("reader","SECURITY LABEL ON TABLE t IS 'classified'",None),
    ("reader","SECURITY LABEL ON TABLE t IS 'secret'","42501"),
    ("outsider","SECURITY LABEL ON TABLE t IS 'classified'","42501"),
    ("reader","SECURITY LABEL ON COLUMN t.a IS NULL",None),
]


def build_provider(pg_bin, directory):
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==SOURCE_SHA
    inc=Path(pg_bin).resolve().parents[3]/"include/postgresql/16/server"
    if not (inc/"postgres.h").is_file():
        inc=Path(subprocess.check_output([str(Path(pg_bin)/"pg_config"),"--includedir-server"],text=True).strip())
    output=directory/"dummy_seclabel.so"
    subprocess.run(["cc","-fPIC","-shared","-I",str(inc),str(SOURCE),"-o",str(output)],check=True)
    return output


def run(psql,path,lib,render):
    native(psql,SETUP)
    database=native(psql,"SELECT current_database()")
    cases=[(False,None,"SECURITY LABEL ON TABLE t IS 'classified'","22023")]
    cases.extend((True,None,sql,error) for sql,error in CASES)
    cases.append((True,None,'SECURITY LABEL ON DATABASE "'+database+'" IS \'classified\'',None))
    cases.extend((True,*c) for c in LIMITED)
    for loaded,actor,sql,error in cases:
        prefix=("LOAD '"+str(lib).replace("'","''")+"';" if loaded else "")+"SET search_path=app,pg_catalog,public;"
        prefix+=("SET ROLE "+actor+";" if actor else "")
        labels=json.loads(native(psql,LABELS))
        state=dict(database=database,superuser=not actor,searchPath=["app","pg_catalog","public"],
                   usableSchemas=["app","pg_catalog","public"],providers=["dummy"] if loaded else [],stockDummy=loaded,
                   objects=json.loads(native(psql,prefix+OBJECTS)),labels=labels)
        path.write_text(json.dumps({"tables":[],"securityLabelState":state}))
        text=render(sql)
        proc=invoke(["--assurance","contract","--schema",str(path)],stdin=text)
        assert proc.stdout,(sql,proc.stderr)
        r=json.loads(proc.stdout)
        status="invalid" if error else "valid"
        assert (r["status"],r["profile"],proc.returncode)==(status,PROFILE,EXIT_CODES[status]),(sql,r)
        if error:
            assert r["diagnostic"]["code"]=="postgresql."+error,(sql,r)
        native(psql,prefix+text,error)
        actual=json.loads(native(psql,LABELS))
        expected=labels if error else r["outputSecurityLabels"]
        key=lambda l:(l["address"]["catalog"],l["address"]["oid"],l["address"]["subId"],l["provider"])
        assert sorted(actual,key=key)==sorted(expected,key=key),(sql,actual,expected)
        if not error and " IS NULL" not in sql:
            assert any(l["address"]==r["labelAddress"] for l in actual),sql


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    rows=[r["sql"] for r in map(json.loads,(ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines())
          if r["grammar_family"]=="SecLabelStmt"]
    assert len(rows)==50
    generated=json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text())
    rows.extend(r["sql"] for r in generated if r["grammar_family"]=="SecLabelStmt")
    for sql in rows:
        rendered=canonical(sql)
        assert canonical(rendered)==rendered,sql
    with TemporaryDirectory() as d:
        path=Path(d)
        lib=build_provider(args.local_bin,path)
        for render in (lambda s:s,canonical):
            with connection(args) as psql:
                run(psql,path/"state.json",lib,render)
    print(f"PASS: {len(rows)} pinned SECURITY LABEL statements round-trip; {2*(2+len(CASES)+len(LIMITED))} "
          "native provider, ownership, SQLSTATE and shared/local catalog comparisons")


if __name__=="__main__":
    main()
