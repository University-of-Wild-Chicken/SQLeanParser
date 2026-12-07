#!/usr/bin/env python3
"""Check PostgreSQL handler lookup, registration and dependencies for languages, AMs and conversions."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import native, canonical
from check_postgresql_cli import ROOT, connection

PROFILE="sqlean-pg16-handler-ddl-v0.1"
PATH="SET search_path=app,pg_catalog,public;"
NAMES=["alt_handler","alt_inline","alt_validator","plpgsql_call_handler","plpgsql_inline_handler","plpgsql_validator",
       "bthandler","gisthandler","heap_tableam_handler","int4in","version","missing","iso8859_1_to_utf8",
       "utf8_to_iso8859_1","wrong_result"]
SQL_FUNCS="""SELECT json_agg(json_build_object('oid',p.oid::bigint,'schema',n.nspname,'name',p.proname,'kind',p.prokind,
 'args',array(SELECT a::bigint FROM unnest(p.proargtypes) a),'result',p.prorettype::bigint,'setResult',p.proretset,
 'volatility',p.provolatile,'owned',pg_has_role(p.proowner,'USAGE'),'executable',has_function_privilege(p.oid,'EXECUTE'),
 'pinned',p.oid < 12000) ORDER BY p.oid) FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace WHERE p.proname
 IN ("""+",".join("'"+n+"'" for n in NAMES)+")"
SQL_LANG="""SELECT json_agg(json_build_object('name',lanname,'owner',pg_get_userbyid(lanowner),'procedural',lanispl,
 'trusted',lanpltrusted,'call',lanplcallfoid::oid::bigint,'validator',lanvalidator::oid::bigint,
 'inlineFn',laninline::oid::bigint,'acl',lanacl::text[]) ORDER BY lanname) FROM pg_language"""
SQL_AM="""SELECT json_agg(json_build_object('name',amname,'table',amtype='t','handler',amhandler::oid::bigint)
 ORDER BY amname) FROM pg_am"""
SQL_CONV="""SELECT json_agg(json_build_object('schema',n.nspname,'name',conname,'source',conforencoding,
 'target',contoencoding,'handler',conproc::oid::bigint,'preferred',condefault,'owner',pg_get_userbyid(conowner))
 ORDER BY n.nspname,conname) FROM pg_conversion JOIN pg_namespace n ON n.oid=connamespace"""
ROLES="""SELECT json_build_object('database',current_database(),'actor',current_user,'superuser',rolsuper,
 'searchPath',current_schemas(true),'creationSchema',current_schema(),'createSchemas',
 (SELECT coalesce(json_agg(s), '[]') FROM unnest(current_schemas(true)) AS s WHERE has_schema_privilege(s,'CREATE')))
 FROM pg_roles WHERE rolname=current_user"""
SETUP="""CREATE SCHEMA app; CREATE ROLE reader; GRANT USAGE ON SCHEMA app TO reader;
 CREATE FUNCTION app.alt_handler() RETURNS language_handler AS '$libdir/plpgsql','plpgsql_call_handler' LANGUAGE C;
 CREATE FUNCTION app.alt_inline(internal) RETURNS void AS '$libdir/plpgsql','plpgsql_inline_handler' LANGUAGE C;
 CREATE FUNCTION app.alt_validator(oid) RETURNS void AS '$libdir/plpgsql','plpgsql_validator' LANGUAGE C"""
CASES=[
 ("CREATE TRUSTED PROCEDURAL LANGUAGE my_lang HANDLER alt_handler INLINE alt_inline VALIDATOR alt_validator",None),
 ("CREATE LANGUAGE my_lang HANDLER alt_handler","42710"),
 ("CREATE OR REPLACE LANGUAGE my_lang HANDLER plpgsql_call_handler NO VALIDATOR",None),
 ("CREATE OR REPLACE TRUSTED LANGUAGE my_lang HANDLER alt_handler INLINE alt_inline VALIDATOR plpgsql_validator",None),
 ("CREATE LANGUAGE reject HANDLER version","42809"),("CREATE LANGUAGE reject HANDLER missing","42883"),
 ("CREATE LANGUAGE reject HANDLER alt_handler INLINE int4in","42883"),
 ("CREATE LANGUAGE other HANDLER plpgsql_call_handler VALIDATOR alt_validator",None),
 ("CREATE ACCESS METHOD gist2 TYPE INDEX HANDLER gisthandler",None),
 ("CREATE ACCESS METHOD heap2 TYPE TABLE HANDLER heap_tableam_handler",None),
 ("CREATE ACCESS METHOD heap2 TYPE TABLE HANDLER missing","42710"),
 ("CREATE ACCESS METHOD bad TYPE INDEX HANDLER heap_tableam_handler","42809"),
 ("CREATE ACCESS METHOD bad TYPE TABLE HANDLER gisthandler","42809"),
 ("CREATE ACCESS METHOD bad TYPE INDEX HANDLER int4in","42883"),
 ("CREATE CONVERSION conv FOR 'LATIN1' TO 'UT_F-8' FROM iso8859_1_to_utf8",None),
 ("CREATE DEFAULT CONVERSION app.defaultc FOR 'iso_8859-1' TO 'unicode' FROM pg_catalog.iso8859_1_to_utf8",None),
 ("CREATE DEFAULT CONVERSION def2 FOR 'latin1' TO 'utf8' FROM iso8859_1_to_utf8","42710"),
 ("CREATE CONVERSION conv FOR 'utf8' TO 'latin1' FROM utf8_to_iso8859_1","42710"),
 ("CREATE CONVERSION bad FOR 'SQL_ASCII' TO 'utf8' FROM missing","42P17"),
 ("CREATE CONVERSION bad FOR 'utf8' TO 'bogus' FROM missing","42704"),
 ("CREATE CONVERSION bad FOR 'utf8' TO 'latin1' FROM missing","42883"),
]
LIMITED=[
 ("CREATE LANGUAGE bad HANDLER alt_handler","42501"),
 ("CREATE ACCESS METHOD bad TYPE TABLE HANDLER heap_tableam_handler","42501"),
 ("CREATE CONVERSION bad FOR 'latin1' TO 'utf8' FROM iso8859_1_to_utf8","42501"),
]


def snap(psql,actor):
    pre=PATH+"SET ROLE "+actor+";"
    def query(sql):
        return json.loads(native(psql,pre+sql))
    state=query(ROLES)
    state.update(closedFunctions=NAMES,functions=query(SQL_FUNCS),languages=query(SQL_LANG),
                 methods=query(SQL_AM),conversions=query(SQL_CONV))
    return state


def normalize(state):
    for k in ["languages","methods","conversions"]:
        state[k].sort(key=lambda r:(r.get("schema",""), r["name"]))
    return state


def dependencies(psql, state):
    entry=next((r for r in state["languages"] if r["name"]=="my_lang"),None)
    if not entry:
        return
    expected={n for n in (entry["call"],entry["inlineFn"],entry["validator"]) if n>=12000}
    seen=native(psql,"""SELECT coalesce(json_agg(DISTINCT refobjid::bigint),'[]') FROM pg_depend
      WHERE classid='pg_language'::regclass AND objid=(SELECT oid FROM pg_language WHERE lanname='my_lang')
      AND refclassid='pg_proc'::regclass AND deptype='n'""")
    assert expected==set(json.loads(seen)),(entry,seen)


def check_encoding_names(psql):
    import re
    source=(ROOT/"SQLean/PostgresEncoding.lean").read_text()
    rows=re.findall(r'^  \("([A-Z0-9_]+)",(\[.*?\])\)',source,re.M)
    aliases=[(alias,i,name) for i,(name,options) in enumerate(rows) for alias in json.loads(options)]
    values=",".join(f"('{alias}',{i},'{name}')" for alias,i,name in aliases)
    sql="SELECT bool_and(pg_char_to_encoding(alias)=i AND pg_encoding_to_char(i)=name) FROM (VALUES "+values+") x(alias,i,name)"
    assert len(rows)==42 and len(aliases)==81 and native(psql,sql)=="t",(len(rows),len(aliases))
    conversion_rows=re.findall(r"\((\d+), (\d+), (\d+)\)",source.split("def builtinConversions",1)[1])
    registered={tuple(map(int,row)) for row in conversion_rows}
    actual=json.loads(native(psql,"""SELECT json_agg(json_build_array(conproc::oid::bigint,conforencoding,contoencoding))
      FROM pg_conversion WHERE connamespace='pg_catalog'::regnamespace AND condefault"""))
    assert len(registered)==128 and registered==set(map(tuple,actual)),(registered,set(map(tuple,actual)))


def run(psql,directory,render):
    check_encoding_names(psql)
    native(psql,SETUP)
    path=Path(directory)/"schema.json"
    for i,(actor,sql,code) in enumerate([("sqlean_test",sql,c) for sql,c in CASES]+[("reader",sql,c) for sql,c in LIMITED]):
        if i==1:
            native(psql,"GRANT USAGE ON LANGUAGE my_lang TO reader; ALTER LANGUAGE my_lang OWNER TO reader")
        before=snap(psql,actor)
        path.write_text(json.dumps({"tables":[],"handlerState":before}))
        cmd=render(sql)
        proc=invoke(["--assurance","contract","--schema",str(path)],stdin=cmd)
        assert proc.stdout,(cmd,proc.stderr)
        r=json.loads(proc.stdout)
        status="invalid" if code else "valid"
        assert (r["status"],r["profile"],proc.returncode)==(status,PROFILE,EXIT_CODES[status]),(sql,r)
        if code:
            assert r["diagnostic"]["code"]=="postgresql."+code,(sql,r)
        native(psql,PATH+"SET ROLE "+actor+";"+cmd,code)
        actual=snap(psql,actor)
        expected=before if code else r["outputHandlerState"]
        assert normalize(actual)==normalize(expected),(sql,[k for k in actual if actual[k]!=expected[k]])
        dependencies(psql,actual)
    native(psql,"DO LANGUAGE my_lang 'BEGIN ASSERT 1=1; END'; CREATE TABLE app.real_heap(i int) USING heap2")
    native(psql,"INSERT INTO app.real_heap VALUES (1)")
    assert native(psql,"SELECT pg_indexam_has_property(oid,'can_order') IS FALSE FROM pg_am WHERE amname='gist2'")=="t"
    assert native(psql,"SELECT count(*) FROM app.real_heap")=="1"


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin",required=True)
    args=ap.parse_args()
    family={"CreatePLangStmt","CreateAmStmt","CreateConversionStmt"}
    rows=[r["sql"] for r in map(json.loads,(ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines())
          if r["grammar_family"] in family]
    for sql in rows:
        rendered=canonical(sql)
        assert canonical(rendered)==rendered,sql
    assert len(rows)==16
    for render in (lambda s:s,canonical):
        with connection(args) as psql, TemporaryDirectory() as d:
            run(psql,d,render)
    print(f"PASS: {len(rows)} pinned handler declarations round-trip; {2*(len(CASES)+len(LIMITED))} native "
          "language, access method, and encoding conversion catalog/SQLSTATE comparisons plus live method and language invocation")


if __name__=="__main__":
    main()
