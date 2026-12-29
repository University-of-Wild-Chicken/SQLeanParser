#!/usr/bin/env python3
"""Replay cast and transform registration against PostgreSQL 16 and the shipped hstore PL/Python adapters."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE="sqlean-pg16-conversion-ddl-v0.1"
BASE="TRANSFORM FOR public.hstore LANGUAGE plpython3u"
FROM="FROM SQL WITH FUNCTION public.hstore_to_plpython3(internal)"
TO="TO SQL WITH FUNCTION public.plpython3_to_hstore(internal)"
CAST="(app.shade AS text)"
CASES=[
 ("unrelated","CREATE CAST "+CAST+" WITH INOUT","invalid","42501"),
 ("owner_type","CREATE CAST "+CAST+" WITHOUT FUNCTION","invalid","42501"),
 (None,"CREATE CAST "+CAST+" WITHOUT FUNCTION","invalid","42P17"),
 ("owner_type","CREATE CAST (app.shade AS app.shade) WITH INOUT","invalid","42P17"),
 (None,"CREATE CAST (void AS app.shade) WITH INOUT","invalid","42809"),
 ("owner_type","DROP CAST IF EXISTS "+CAST,"valid",None),
 ("owner_type","CREATE CAST "+CAST+" WITH INOUT AS ASSIGNMENT","valid",None),
 ("owner_type","CREATE CAST "+CAST+" WITH INOUT","invalid","42710"),
 ("unrelated","DROP CAST "+CAST,"invalid","42501"),
 ("owner_type","DROP CAST "+CAST+" RESTRICT","valid",None),
 ("owner_type","CREATE CAST "+CAST+" WITH FUNCTION app.shades(app.shade)","invalid","42P17"),
 ("owner_type","CREATE CAST "+CAST+" WITH FUNCTION app.conv(app.shade, text)","invalid","42P17"),
 ("owner_type","CREATE CAST "+CAST+" WITH FUNCTION app.conv(app.shade) AS IMPLICIT","valid",None),
 ("owner_type","DROP CAST "+CAST+" CASCADE","valid",None),
 ("owner_type","DROP CAST "+CAST,"invalid","42704"),
 ("owner_type","CREATE CAST (app.shade AS app.shade) WITH FUNCTION app.resize(app.shade, integer, boolean)","valid",None),
 ("owner_type","DROP CAST (app.shade AS app.shade)","valid",None),
 (None,"DROP "+BASE,"invalid","2BP01"),
 (None,"CREATE "+BASE+" ("+FROM+")","invalid","42710"),
 (None,"DROP "+BASE,"valid",None),
 (None,"DROP TRANSFORM IF EXISTS FOR public.hstore LANGUAGE plpython3u","valid",None),
 ("unrelated","CREATE "+BASE+" ("+FROM+")","invalid","42501"),
 (None,"CREATE TRANSFORM FOR app.d LANGUAGE plpython3u ("+FROM+")","invalid","42809"),
 (None,"CREATE "+BASE+" (FROM SQL WITH FUNCTION public.plpython3_to_hstore(internal))","invalid","42P17"),
 (None,"CREATE "+BASE+" (TO SQL WITH FUNCTION public.hstore_to_plpython3(internal))","invalid","42P17"),
 (None,"CREATE "+BASE+" ("+FROM+")","valid",None),
 (None,"CREATE OR REPLACE "+BASE+" ("+TO+", "+FROM+")","valid",None),
 (None,"DROP "+BASE+" RESTRICT","invalid","2BP01"),
 (None,"DROP "+BASE+" CASCADE","unsupported",None),
 (None,"DROP "+BASE+" RESTRICT","valid",None),
 # Both types are genuine OID representations, as witnessed by the two stock binary casts through oid.
 (None,"CREATE CAST (regclass AS regtype) WITHOUT FUNCTION","valid",None),
 (None,"DROP CAST (regclass AS regtype)","valid",None),
 ("owner_type","DROP CAST IF EXISTS (app.missing_type AS text)","valid",None),
 ("owner_type","DROP TRANSFORM IF EXISTS FOR app.missing_type LANGUAGE plpython3u","valid",None),
 ("owner_type","DROP TRANSFORM IF EXISTS FOR public.hstore LANGUAGE missing_language","valid",None),
 (None,"CREATE TRANSFORM FOR SETOF public.hstore LANGUAGE plpython3u (TO SQL WITH FUNCTION public.plpython3_to_hstore(OUT ignored public.absent, IN x internal), FROM SQL WITH FUNCTION public.hstore_to_plpython3)","valid",None),
 (None,"DROP TRANSFORM FOR SETOF public.hstore LANGUAGE plpython3u","valid",None),
 # Reattach the registration to its extension, then retain that dependency
 # while replacing the outgoing handlers and an incoming function remains.
 (None,"CREATE "+BASE+" ("+FROM+", "+TO+")","valid",None),
 (None,"DROP "+BASE+" CASCADE","invalid","2BP01"),
 (None,"CREATE OR REPLACE "+BASE+" ("+TO+")","valid",None),
 (None,"CREATE OR REPLACE "+BASE+" ("+FROM+")","valid",None),
 (None,"CREATE OR REPLACE "+BASE+" ("+FROM+", "+TO+")","valid",None),
 (None,"DROP "+BASE+" RESTRICT","invalid","2BP01"),
]
TYPE_NAMES=["int2","int4","int8","text","bool","internal","void","hstore","shade","d","regclass","regtype","missing_type"]
ROUTINE_NAMES=["hstore_to_plpython3","plpython3_to_hstore","conv","shades","resize"]
def quoted(names):return "("+",".join("'"+x+"'" for x in names)+")"
def snapshot(db,role,*,type_names=TYPE_NAMES,routine_names=ROUTINE_NAMES):
    pre=(f"SET ROLE {role}; " if role else "")+"SET search_path=pg_catalog,app,public; "
    def q(sql):return json.loads(native(db,pre+sql))
    return snapshot_query(q, type_names, routine_names)


def snapshot_query(q, type_names, routine_names):
    state=q("""SELECT json_build_object('superuser',rolsuper,'searchPath',current_schemas(true),
       'usableSchemas',(SELECT json_agg(nspname ORDER BY nspname) FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')))
       FROM pg_roles WHERE rolname=current_user""")
    state.update(closedTypes=type_names,closedFunctions=routine_names)
    state["types"]=q(f"""SELECT json_agg(json_build_object('oid',t.oid::bigint,'schema',nspname,'name',typname,'kind',typtype,
      'owned',pg_has_role(typowner,'USAGE'),'usage',has_type_privilege(t.oid,'USAGE'),'defined',typisdefined,'pinned',t.oid<12000,
      'arrayOid',nullif(typarray,0)::bigint,'isArray',typsubscript='array_subscript_handler'::regproc AND typelem<>0,
      'length',typlen,'byValue',typbyval,'alignment',typalign) ORDER BY t.oid) FROM pg_type t JOIN pg_namespace n ON n.oid=typnamespace
      WHERE typname IN {quoted(type_names)} AND nspname IN ('pg_catalog','app','public')""")
    state["functions"]=q(f"""SELECT json_agg(json_build_object('oid',p.oid::bigint,'schema',nspname,'name',proname,
      'args',array(SELECT a::bigint FROM unnest(proargtypes) a),'result',prorettype::bigint,'kind',prokind,'setResult',proretset,
      'volatility',provolatile,'owned',pg_has_role(proowner,'USAGE'),'executable',has_function_privilege(p.oid,'EXECUTE'),
      'pinned',p.oid<12000) ORDER BY p.oid) FROM pg_proc p JOIN pg_namespace n ON n.oid=pronamespace WHERE proname IN {quoted(routine_names)}""")
    state["functions"] = state["functions"] or []
    state["languages"]=q("""SELECT json_agg(json_build_object('name',lanname,'oid',oid::bigint,'usage',has_language_privilege(oid,'USAGE'),
      'pinned',oid<12000) ORDER BY oid) FROM pg_language""")
    type_ids="("+",".join(str(t["oid"]) for t in state["types"])+")"
    def details(cl):
        return f"""'dependencies',coalesce((SELECT json_agg(json_build_object('catalog',refclassid::regclass::text,'oid',refobjid::bigint)
          ORDER BY refclassid,refobjid) FROM pg_depend d WHERE classid='{cl}'::regclass AND objid=c.oid AND deptype='n'),'[]'),
          'pinned',c.oid<12000,'extension',EXISTS(SELECT FROM pg_depend WHERE classid='{cl}'::regclass AND objid=c.oid AND deptype='e'),
          'dependents',EXISTS(SELECT FROM pg_depend WHERE refclassid='{cl}'::regclass AND refobjid=c.oid)"""
    state["casts"]=q(f"""SELECT coalesce(json_agg(json_build_object('source',castsource::bigint,'target',casttarget::bigint,
      'method',castmethod,'context',castcontext,'function',nullif(castfunc,0)::bigint,{details('pg_cast')}) ORDER BY castsource,casttarget),'[]')
      FROM pg_cast c WHERE castsource IN {type_ids} AND casttarget IN {type_ids}""")
    state["transforms"]=q(f"""SELECT coalesce(json_agg(json_build_object('type',trftype::bigint,'language',trflang::bigint,
      'fromSql',nullif(trffromsql,0)::bigint,'toSql',nullif(trftosql,0)::bigint,{details('pg_transform')}) ORDER BY trftype,trflang),'[]')
      FROM pg_transform c WHERE trftype IN {type_ids}""")
    return state

def normalized(s):
    for key,identity in [("casts",("source","target")),("transforms",("type","language"))]:
        s[key].sort(key=lambda row:tuple(row[k] for k in identity))
        for row in s[key]:row["dependencies"].sort(key=lambda d:(d["catalog"],d["oid"]))
    return s

def bootstrap(db):
    native(db,"""CREATE EXTENSION hstore_plpython3u CASCADE; CREATE ROLE owner_type; CREATE ROLE unrelated;
    CREATE SCHEMA app AUTHORIZATION owner_type; GRANT USAGE ON SCHEMA app TO PUBLIC;
    SET ROLE owner_type; CREATE TYPE app.shade AS ENUM ('blue','red'); CREATE DOMAIN app.d AS integer; RESET ROLE;
    CREATE FUNCTION app.conv(app.shade) RETURNS text LANGUAGE sql AS $$ SELECT 'checked'::text $$;
    CREATE FUNCTION app.conv(app.shade,text) RETURNS text LANGUAGE sql AS $$ SELECT $2 $$;
    CREATE FUNCTION app.shades(app.shade) RETURNS SETOF text LANGUAGE sql AS $$ SELECT 'x'::text $$;
    CREATE FUNCTION app.resize(app.shade,integer,boolean) RETURNS app.shade LANGUAGE sql AS $$ SELECT $1 $$;
    REVOKE ALL ON FUNCTION app.conv(app.shade) FROM PUBLIC""")

def setup_case(db,i):
    if i==19:native(db,"ALTER EXTENSION hstore_plpython3u DROP TRANSFORM FOR public.hstore LANGUAGE plpython3u")
    if i==38:native(db,"ALTER EXTENSION hstore_plpython3u ADD TRANSFORM FOR public.hstore LANGUAGE plpython3u")
    if i in (27,38):
        native(db,"""CREATE FUNCTION app.read_hstore(public.hstore) RETURNS text LANGUAGE plpython3u TRANSFORM FOR TYPE public.hstore
          AS $$return args[0].get('x')$$""")
        assert native(db,"SELECT app.read_hstore('x=>verified'::hstore)")=="verified"
    if i==29:native(db,"DROP FUNCTION app.read_hstore(public.hstore)")

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--local-bin",required=True);args=parser.parse_args()
    count=0
    with TemporaryDirectory() as tmp:
      path=Path(tmp)/"schema.json"
      for pretty in (False,True):
        with connection(args) as db:
            ver=int(native(db,"SHOW server_version_num"));assert 160000<=ver<170000
            bootstrap(db)
            for i,(role,sql,status,state) in enumerate(CASES):
                setup_case(db,i)
                before=snapshot(db,role);path.write_text(json.dumps({"tables":[],"conversionState":before}))
                source=canonical(sql) if pretty else sql
                proc=invoke(["--assurance","contract","--schema",str(path)],stdin=source)
                assert proc.stdout,(source,proc.stderr)
                report=json.loads(proc.stdout)
                assert (report["profile"],report["status"],proc.returncode)==(PROFILE,status,EXIT_CODES[status]),(source,report)
                if status=="invalid":
                    assert report["diagnostic"]["code"]=="postgresql."+state,(source,state,report)
                pre=(f"SET ROLE {role};" if role else "")+"SET search_path=pg_catalog,app,public;"
                native(db,pre+("BEGIN;" if status=="unsupported" else "")+source+(";ROLLBACK" if status=="unsupported" else ""),state)
                expected=normalized(report["outputConversionState"] if status=="valid" else before)
                after=normalized(snapshot(db,role))
                for k in expected:assert expected[k]==after[k],(source,k,expected[k],after[k])
                count+=1
    print(f"PASS: {len(CASES)} cast/transform forms, {count} original/canonical signatures, catalogs, dependencies or SQLSTATEs on PostgreSQL {ver}")

if __name__=="__main__": main()
