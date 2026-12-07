#!/usr/bin/env python3
"""Compare external routine declarations and DO dispatch with stock PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT
from check_create_schema_cli import native
from check_postgresql_cli import connection

LIBRARY = "$libdir/fuzzystrmatch"
MISSING_LIBRARY = "$libdir/sqlean_nonexistent_native_library"
MISSING_SYMBOL = "sqlean_nonexistent_native_symbol"
SEARCH = "SET LOCAL search_path=lang_fixture,pg_catalog,public;"
SETUP = """
CREATE EXTENSION fuzzystrmatch;
CREATE ROLE lang_guest;
CREATE TRUSTED LANGUAGE lang_no_validator HANDLER plpgsql_call_handler;
CREATE TRUSTED LANGUAGE lang_inline HANDLER plpgsql_call_handler INLINE plpgsql_inline_handler;
CREATE TRUSTED LANGUAGE lang_restricted HANDLER plpgsql_call_handler;
REVOKE USAGE ON LANGUAGE lang_restricted FROM PUBLIC;
CREATE SCHEMA lang_fixture;
CREATE SCHEMA lang_locked;
GRANT USAGE, CREATE ON SCHEMA lang_fixture TO lang_guest;
GRANT USAGE ON SCHEMA lang_locked TO lang_guest;
CREATE FUNCTION lang_fixture.duplicate(integer) RETURNS integer LANGUAGE internal AS 'int4abs';
"""

# Each executable C and internal declaration has the symbol's real PostgreSQL ABI.
# Native execution comparisons use functions with no external effects.
POSITIVE = [
    ("abs_copy", "CREATE FUNCTION abs_copy(integer) RETURNS integer LANGUAGE internal AS 'int4abs'",
     "SELECT abs_copy(-12)", "12"),
    ("int4abs","CREATE FUNCTION int4abs(integer) RETURNS integer AS '' LANGUAGE internal STRICT IMMUTABLE",
     "SELECT lang_fixture.int4abs(-13)","13"),
    ("series_copy","CREATE FUNCTION series_copy(int,int) RETURNS SETOF integer AS 'generate_series_int4' "
     "LANGUAGE internal STABLE STRICT PARALLEL SAFE COST 5 ROWS 17",
     "SELECT array_agg(n) FROM series_copy(2,4) n","{2,3,4}"),
    ("sound","CREATE FUNCTION sound(text) RETURNS text LANGUAGE c AS '$libdir/fuzzystrmatch','soundex'",
     "SELECT sound('Robert')","R163"),
    ("soundex","CREATE FUNCTION soundex(text) RETURNS text AS '$libdir/fuzzystrmatch' LANGUAGE c "
     "IMMUTABLE STRICT SECURITY DEFINER PARALLEL SAFE COST 2",
     "SELECT lang_fixture.soundex('Robert')","R163"),
    ("soundex","CREATE FUNCTION soundex(text) RETURNS text LANGUAGE c AS '$libdir/fuzzystrmatch','-'",
     "SELECT lang_fixture.soundex('Robert')","R163"),
    ("later","CREATE FUNCTION later() RETURNS integer LANGUAGE lang_no_validator AS 'BEGIN RETURN 17; END'",
     "SELECT later()","17"),
    ("deferred_error","CREATE FUNCTION deferred_error() RETURNS integer LANGUAGE lang_no_validator AS 'not_valid_plpgsql'",
     "SELECT deferred_error()",None),
    ("p_unlock","CREATE PROCEDURE p_unlock() LANGUAGE internal AS 'pg_advisory_unlock_all' SECURITY INVOKER",
     "CALL p_unlock()",""),
    ("unlock_fn","CREATE FUNCTION unlock_fn() RETURNS void LANGUAGE internal AS 'pg_advisory_unlock_all'",
     "SELECT unlock_fn()",""),
]
NEGATIVE = [
    ("CREATE FUNCTION no_body(int) RETURNS int LANGUAGE internal","42P13"),
    ("CREATE FUNCTION no_lang(int) RETURNS int AS 'int4abs'","42P13"),
    ("CREATE FUNCTION no_result(integer) LANGUAGE internal AS 'int4abs'","42P13"),
    ("CREATE FUNCTION alien(int) RETURNS int LANGUAGE sqlean_absent_language AS 'input'","42704"),
    (f"CREATE FUNCTION missing(int) RETURNS int LANGUAGE internal AS '{MISSING_SYMBOL}'","42883"),
    (f"CREATE FUNCTION missing(text) RETURNS text LANGUAGE c AS '{MISSING_LIBRARY}','soundex'","58P01"),
    (f"CREATE FUNCTION missing(text) RETURNS text LANGUAGE c AS '{LIBRARY}','{MISSING_SYMBOL}'","42883"),
    (f"CREATE FUNCTION missing(text) RETURNS text LANGUAGE c AS '{LIBRARY}',''","42883"),
    ("CREATE FUNCTION extra(int) RETURNS int LANGUAGE internal AS 'int4abs','int4abs'","42P13"),
    ("CREATE FUNCTION bad_cost(int) RETURNS int LANGUAGE internal AS 'int4abs' COST 0","22023"),
    ("CREATE FUNCTION bad_rows(int) RETURNS int LANGUAGE internal AS 'int4abs' ROWS 10","22023"),
    ("CREATE FUNCTION dup_attr(int) RETURNS int LANGUAGE internal AS 'int4abs' IMMUTABLE VOLATILE","42601"),
    ("CREATE PROCEDURE bad_proc() LANGUAGE internal AS 'pg_advisory_unlock_all' STRICT","42P13"),
    ("CREATE FUNCTION duplicate(int) RETURNS int LANGUAGE internal AS 'int4abs'","42723"),
    ('CREATE FUNCTION "current_user"() RETURNS name AS $$broken$$ LANGUAGE sql STABLE PARALLEL SAFE STRICT', "42601"),
    ("CREATE FUNCTION test1(int) RETURNS int LANGUAGE sql AS 'not even SQL'", "42601"),
    ("CREATE FUNCTION test1() RETURNS int LANGUAGE sql AS $$SELECT 'unclosed$$", "42601"),
    ("CREATE FUNCTION test1() RETURNS int LANGUAGE sql AS $$SELECT ROW(1) OVERLAPS ROW(2,3)$$", "42601"),
    ("CREATE FUNCTION test1() RETURNS void LANGUAGE sql AS $$CREATE EXTENSION e FROM 'old'$$", "0A000"),
    ("CREATE FUNCTION test1(int) RETURNS int LANGUAGE sql AS 'a','b'", "42P13"),
    ("DO LANGUAGE sql 'SELECT 1'","0A000"),("DO LANGUAGE internal 'int4abs'","0A000"),
    ("DO LANGUAGE c 'nothing'","0A000"),("DO LANGUAGE sqlean_absent_language 'input'","42704"),
    ("DO LANGUAGE plpgsql","42601"),("DO 'one' 'two'","42601"),
    ("DO LANGUAGE plpgsql LANGUAGE sql 'input'","42601"),("DO 'not_a_block'","42601"),
]
GUEST = [
    ("CREATE FUNCTION no_rights(int) RETURNS int LANGUAGE internal AS 'int4abs'","42501"),
    ("CREATE FUNCTION no_rights(text) RETURNS text LANGUAGE c AS '$libdir/fuzzystrmatch','soundex'","42501"),
    ("CREATE FUNCTION lang_locked.denied() RETURNS int LANGUAGE lang_no_validator AS 'BEGIN RETURN 1; END'","42501"),
    ("CREATE FUNCTION no_usage() RETURNS int LANGUAGE lang_restricted AS 'BEGIN RETURN 1; END'","42501"),
    ("DO LANGUAGE lang_restricted 'BEGIN END'","42501"),
    ("DO LANGUAGE c 'anything'","42501"),("DO LANGUAGE internal 'anything'","42501"),
    ("DO LANGUAGE sql 'SELECT 1'","0A000")
]

ROW = """SELECT json_build_object(
    'schema',n.nspname,'name',p.proname,'owner',pg_get_userbyid(p.proowner),'kind',p.prokind,
    'language',p.prolang::bigint,'args',p.proargtypes::oid[]::bigint[],'result',p.prorettype::bigint,
    'setResult',p.proretset,'source',p.prosrc,'binary',p.probin,'volatility',p.provolatile,
    'strict',p.proisstrict,'securityDefiner',p.prosecdef,'leakproof',p.proleakproof,
    'parallelSafety',p.proparallel,'cost',p.procost,'rows',p.prorows)::jsonb ||
  CASE WHEN p.proargnames IS NULL THEN '{}'::jsonb ELSE jsonb_build_object('argumentNames',p.proargnames) END
  FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace WHERE n.nspname='lang_fixture' AND p.proname="""

SNAPSHOT = """SELECT json_build_object(
  'checkFunctionBodies',current_setting('check_function_bodies')::boolean,
  'plpgsqlValidator','pg_catalog.plpgsql_validator(oid)'::regprocedure::oid::bigint,
  'actor',current_user, 'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),
  'creationSchema',current_schema(),'schemas',ARRAY(SELECT nspname FROM pg_namespace),
  'createSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(current_user,oid,'CREATE')),
  'searchPath',current_schemas(true),
  'types',(SELECT json_agg(json_build_object('oid',t.oid::bigint,'schema',n.nspname,'name',t.typname,
    'usage',has_type_privilege(current_user,t.oid,'USAGE'),'ordinary',t.typtype<>'p','arrayOid',NULLIF(t.typarray,0)::bigint))
    FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
    WHERE n.nspname='pg_catalog' AND t.typname IN ('int4','_int4','text','_text','void','bool','_bool','name','_name')),
  'languages',(SELECT json_agg(json_build_object('name',lanname,'oid',oid::bigint,'trusted',lanpltrusted,
    'usage',has_language_privilege(current_user,oid,'USAGE'),'validator',lanvalidator::oid::bigint,
    'inlineHandler',laninline::oid::bigint)) FROM pg_language),
  'existing',(SELECT coalesce(json_agg(json_build_object('schema',n.nspname,'name',p.proname,
    'args',p.proargtypes::oid[]::bigint[])),'[]') FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
    WHERE n.nspname='lang_fixture'),
  'internalSymbols',(SELECT json_agg(DISTINCT prosrc) FROM pg_proc WHERE prolang=
    (SELECT oid FROM pg_language WHERE lanname='internal') AND prosrc IN ('int4abs','generate_series_int4','pg_advisory_unlock_all')),
  'libraries',(SELECT json_agg(json_build_object('spelling',lib,'symbols',syms,
    'absentSymbols',ARRAY['','sqlean_nonexistent_native_symbol'])) FROM
    (SELECT probin AS lib,array_agg(DISTINCT prosrc) AS syms FROM pg_proc WHERE probin='$libdir/fuzzystrmatch' GROUP BY probin) libs)
)"""


def invoke(exe, args, sql):
    return subprocess.run([exe,*args],input=sql,capture_output=True,text=True,timeout=30)


def snapshot(pg, actor):
    pre = SEARCH + "SET LOCAL ROLE " + actor + ";"
    state = json.loads(native(pg,"BEGIN;"+pre+SNAPSHOT+";ROLLBACK"))
    state["closedLanguages"] = [x["name"] for x in state["languages"]] + ["sqlean_absent_language"]
    state["closedRoutines"] = sorted({"current_user", *re.findall(r"CREATE (?:FUNCTION|PROCEDURE) ([a-z_0-9]+)\(",
        " ".join(sql for _,sql,_,_ in POSITIVE) + " " + " ".join(sql for sql,_ in NEGATIVE+GUEST))})
    state["absentInternal"] = [MISSING_SYMBOL]
    state["absentLibraries"] = [MISSING_LIBRARY]
    state["transformTypeIds"] = []
    state["transforms"] = []
    state["closedTransforms"] = False
    return pre,state


def render(exe, source):
    proc = invoke(exe,["--postgres"],source)
    assert proc.returncode==0,(source,proc.stderr)
    return proc.stdout.strip().rstrip(";")


def report(exe,path,sql,tier,status,profile="sqlean-pg16-language-routines-v0.1"):
    proc=invoke(exe,["--schema",str(path),"--assurance",tier],sql)
    out=json.loads(proc.stdout)
    assert (proc.returncode,out["status"])==(EXIT_CODES[status],status),(sql,tier,status,out,proc.stderr)
    if profile is not None:
        assert out["profile"]==profile,(sql,tier,profile,out)
    return out


def check_quoted_sql(pg, exe, directory):
    pre, state = snapshot(pg, "sqlean_test")
    state["closedRoutines"].append("script_body")
    path = Path(directory) / "quoted-sql.json"
    path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
    cases = [
        ("CREATE VIEW v AS SELECT 'x;雪' AS value; SELECT 7", ["view", "query"],
         "SELECT v.value FROM v", "7\nx;雪", None),
        ("CREATE VIEW v AS SELECT missing FROM absent; SELECT 7", ["view", "query"],
         "", None, "42P01"),
        ("CREATE FUNCTION g() RETURNS int LANGUAGE sql AS 'SELECT 6'; SELECT 7", ["routine", "query"],
         "SELECT g()", "7\n6", None),
        ("CREATE FUNCTION g() RETURNS int LANGUAGE sql AS $n$CREATE VIEW v AS SELECT 9 AS x; SELECT 6$n$; SELECT 7",
         ["quotedRoutine", "query"], "SELECT g(); SELECT x FROM v", "7\n6\n9", None),
        ("COMMENT ON TABLE absent IS 'missing'; SELECT 7", ["commentOn", "query"], "", None, "42P01"),
    ]
    for body, kinds, after, value, code in cases:
        sql = "CREATE FUNCTION script_body() RETURNS int LANGUAGE sql AS $outer$" + body + "$outer$"
        for source in (sql, render(exe, sql)):
            item, = json.loads(invoke(exe, ["--postgres-typed"], source).stdout)["statements"]
            children = item["ast"]["quotedRoutine"]["commands"]
            assert [next(iter(child)) for child in children] == kinds, (source, children)
            if kinds[0] == "quotedRoutine":
                inner = children[0]["quotedRoutine"]["commands"]
                assert [next(iter(child)) for child in inner] == ["view", "query"]
            phase = item["definitionBody"]
            assert (phase["stage"], phase["statementCount"], phase["deferredUtilityCount"]) == ("definition-analysis", 2, 1)
            create = "BEGIN;" + source.rstrip(";") + ";"
            native(pg, create + "ROLLBACK")
            stored = json.loads(native(pg, "BEGIN;" + pre + source.rstrip(";") + ";" + ROW + "'script_body';ROLLBACK"))
            for tier, success in (("contract", "valid"), ("checked", "checked")):
                approved = report(exe, path, source, tier, success)
                assert approved["outputRoutine"] == stored, (source, approved, stored)
            observed = native(pg, create + "SELECT script_body();" + after + ";ROLLBACK", code)
            if code is None:
                assert observed == value, (source, value, observed)
    named = "CREATE FUNCTION script_body(int, x int) RETURNS int LANGUAGE sql AS $$CREATE VIEW v AS SELECT 1; SELECT x$$"
    for source in (named, render(exe, named)):
        cert = report(exe, path, source, "contract", "valid")
        start = "BEGIN;" + pre + source.rstrip(";") + ";"
        stored = json.loads(native(pg, start + ROW + "'script_body';ROLLBACK"))
        assert cert["outputRoutine"] == stored and stored["argumentNames"] == ["", "x"]
        assert native(pg, start + "SELECT script_body(4,9);ROLLBACK") == "9"
    duplicate = named.replace("(int, x int)", "(x int, x int)")
    result = report(exe, path, duplicate, "contract", "invalid")
    assert result["diagnostic"]["code"] == "postgresql.42P13"
    native(pg, "BEGIN;" + pre + duplicate, "42P13")
    # Body analysis sees the definition-time relation catalog. Executing an
    # earlier utility cannot create a table or view for a later SELECT to bind.
    bad = "CREATE FUNCTION script_body() RETURNS int LANGUAGE sql AS $$CREATE VIEW v AS SELECT 1 AS x; SELECT x FROM v$$"
    for source in (bad, render(exe, bad)):
        item, = json.loads(invoke(exe, ["--postgres-typed"], source).stdout)["statements"]
        assert "definitionBody" not in item
        native(pg, "BEGIN;" + source.rstrip(";") + ";ROLLBACK", "42P01")



def check_pl_definition(pg, exe, directory):
    pre, state = snapshot(pg, "sqlean_test")
    state["closedRoutines"].append("pl_probe")
    path = Path(directory) / "pl-definition.json"
    path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
    # Keep the creation snapshot constant. Each native invocation then observes
    # the absence or presence of the same named relation in its own transaction.
    cases = [
        ("FUNCTION pl_probe() RETURNS int", "BEGIN RETURN 7; END", "SELECT pl_probe()", "7", None),
        ("FUNCTION pl_probe(x int) RETURNS int", "BEGIN /* 雪; */ PERFORM 'a;b' FROM missing_table; RETURN 7; END",
         "SELECT pl_probe(1)", None, "42P01"),
        ("PROCEDURE pl_probe()", "BEGIN PERFORM 1 FROM missing_table; RETURN; END", "CALL pl_probe()", None, "42P01"),
        ("FUNCTION pl_probe() RETURNS int", "BEGIN NULL; END", "SELECT pl_probe()", None, "2F005"),
    ]
    comparisons = 0
    for signature, body, call, value, error in cases:
        command = "CREATE " + signature + " LANGUAGE plpgsql AS $body$" + body + "$body$"
        for form in (command, render(exe, command)):
            start = "BEGIN;" + pre + form.rstrip(";") + ";"
            stored = json.loads(native(pg, start + ROW + "'pl_probe';ROLLBACK"))
            if form == command:
                assert stored["source"] == body, stored
            for tier, expected in [("contract", "valid"), ("checked", "checked")]:
                certified = report(exe, path, form, tier, expected)
                assert certified["outputRoutine"] == stored and certified["stage"] == "plpgsql-creation"
                if error is None:
                    assert certified["bodyAssurance"]["status"] == expected
                elif error == "42P01":
                    assert certified["bodyAssurance"]["status"] == ("invalid" if tier == "contract" else "rejected")
                comparisons += 1
            script = json.loads(invoke(exe, ["--postgres-typed", "--schema", str(path)], form).stdout)
            assert script["statements"][0]["static"]["outputRoutine"] == stored
            observed = native(pg, start + call + ";ROLLBACK", error)
            if error is None:
                assert observed == value, observed
            if error == "42P01":
                late = native(pg, start + "CREATE TABLE missing_table(n int);" + call + ";ROLLBACK")
                if call.startswith("SELECT"):
                    assert late == "7", late
    bad_forms = [
        ("PROCEDURE pl_probe()", "BEGIN RETURN 1; END", "42601"),
        ("FUNCTION pl_probe() RETURNS void", "BEGIN RETURN 1; END", "42804"),
        ("FUNCTION pl_probe() RETURNS int", "BEGIN RETURN; END", "42601"),
        ("FUNCTION pl_probe(x int, x int) RETURNS int", "BEGIN RETURN 1; END", "42P13"),
    ]
    for signature, body, code in bad_forms:
        command = "CREATE " + signature + " LANGUAGE plpgsql AS $body$" + body + "$body$"
        for form in (command, render(exe, command)):
            native(pg, "BEGIN;" + pre + form, code)
            for tier, expected in [("contract", "invalid"), ("checked", "rejected")]:
                refused = report(exe, path, form, tier, expected)
                assert refused["diagnostic"]["code"] == "postgresql." + code, refused
                comparisons += 1
    outside = "CREATE FUNCTION pl_probe() RETURNS int LANGUAGE plpgsql AS 'DECLARE n int; BEGIN RETURN 7; END'"
    for form in (outside, render(exe, outside)):
        native(pg, "BEGIN;" + pre + form.rstrip(";") + ";ROLLBACK")
        limited = report(exe, path, form, "contract", "unsupported")
        assert limited["bodyAssurance"]["status"] == "valid", limited
    # A catalog with an unknown validator cannot attest the stock compiler's behavior.
    del state["plpgsqlValidator"]
    path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
    report(exe, path, "CREATE FUNCTION pl_probe() RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN 1; END'",
           "contract", "unsupported")
    return comparisons

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    parser.add_argument("--sqlean",type=Path,default=ROOT/".lake/build/bin/sqlean")
    args=parser.parse_args()
    exe=str(args.sqlean.resolve())
    with connection(args) as pg,TemporaryDirectory() as temp:
        version=int(native(pg,"SHOW server_version_num"))
        assert 160000<=version<170000
        native(pg,SETUP)
        check_quoted_sql(pg, exe, temp)
        pl_comparisons = check_pl_definition(pg, exe, temp)
        verified=0
        for actor in ("sqlean_test","lang_guest"):
            pre,state=snapshot(pg,actor)
            path=Path(temp)/"programs.json"
            path.write_text(json.dumps({"tables":[],"languageRoutineState":state}))
            if actor=="sqlean_test":
                for name,sql,call,answer in POSITIVE:
                    canonical=render(exe,sql)
                    assert render(exe,canonical)==canonical,(sql,canonical)
                    for src in (sql,canonical):
                        out=report(exe,path,src,"contract","valid")
                        check=report(exe,path,src,"checked","checked")
                        assert out["outputColumns"]==[] and check["outputColumns"]==[]
                        start="BEGIN;"+pre+src+";"
                        stored=json.loads(native(pg,start+ROW+"'"+name+"';ROLLBACK;"))
                        assert out["outputRoutine"]==stored,(src,out["outputRoutine"],stored)
                        if answer is None:
                            native(pg,start+call,"42601")
                        else:
                            assert native(pg,start+call+";ROLLBACK;")==answer,(src,call)
                        verified+=1
            for sql in ("DO LANGUAGE lang_inline 'BEGIN NULL; END'","DO 'BEGIN NULL; END' LANGUAGE lang_inline"):
                for src in (sql,render(exe,sql)):
                    doc=report(exe,path,src,"contract","valid")
                    assert doc["outputColumns"]==[]
                    native(pg,"BEGIN;"+pre+src+";ROLLBACK")
                    verified+=1
            for sql,code in (NEGATIVE if actor=="sqlean_test" else GUEST):
                canonical=render(exe,sql)
                assert render(exe,canonical)==canonical,(sql,canonical)
                for src in (sql,canonical):
                    out=report(exe,path,src,"contract","invalid")
                    assert out["diagnostic"]["code"]=="postgresql."+code,(src,out)
                    native(pg,"BEGIN;"+pre+src+";",code)
                    verified+=1
        # Disabling SQL/PL body checking does not bypass lookup of C or internal symbols.
        for src,code in [(NEGATIVE[4][0],"42883"),(NEGATIVE[5][0],"58P01")]:
            native(pg,"BEGIN;"+SEARCH+"SET LOCAL check_function_bodies=off;"+src,code)
        pre, state = snapshot(pg, "sqlean_test")
        state["checkFunctionBodies"] = False
        state["closedRoutines"].append("deferred")
        path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
        for language, body, error in [
            ("sql", "SELECT FROM", "42601"),
            ("sql", "SELECT n FROM missing_table", "42P01"),
            ("plpgsql", "not_a_block", "42601"),
            ("plpgsql", "BEGIN RETURN 7; END", None),
        ]:
            declaration = f"CREATE FUNCTION deferred() RETURNS int AS $b${body}$b$ LANGUAGE {language}"
            for src in (declaration, render(exe, declaration)):
                out = report(exe, path, src, "contract", "valid")
                report(exe, path, src, "checked", "checked")
                start = "BEGIN;" + pre + "SET LOCAL check_function_bodies=off;" + src + ";"
                stored = json.loads(native(pg, start + ROW + "'deferred';ROLLBACK"))
                assert stored == out["outputRoutine"], (src, stored, out)
                answer = native(pg, start + "SELECT deferred();ROLLBACK", error)
                if error is None:
                    assert answer == "7", (src, answer)
                verified += 1
        direct = "DO $$BEGIN NULL; END$$"
        for granted in (True,False):
            if not granted:
                native(pg,"REVOKE USAGE ON LANGUAGE sql, plpgsql FROM PUBLIC")
            pre,state=snapshot(pg,"lang_guest")
            path.write_text(json.dumps({"tables":[],"languageRoutineState":state}))
            for sql,default_error in [(direct,None),("DO LANGUAGE plpgsql 'not_a_block'","42601"),
                                      ("DO LANGUAGE sql 'SELECT 1'","0A000")]:
                error=default_error if granted else "42501"
                for src in (sql,render(exe,sql)):
                    for tier in ("contract","checked"):
                        status=("invalid" if tier=="contract" else "rejected") if error else (
                            "valid" if tier=="contract" else "checked")
                        doc=report(exe,path,src,tier,status,profile=None)
                        if error:
                            assert doc["diagnostic"]["code"]=="postgresql."+error,(src,doc)
                    native(pg,"BEGIN;"+pre+src+";ROLLBACK",error)
                    verified+=1
        path.write_text(json.dumps({"tables":[]}))
        for sql in ["DO LANGUAGE c 'x'","DO LANGUAGE sql 'x'","DO LANGUAGE plpgsql 'not_a_block'"]:
            report(exe,path,sql,"contract","unsupported")
        for sql in ["DO LANGUAGE plpgsql","DO LANGUAGE plpgsql LANGUAGE sql 'x'","DO 'x' 'y'"]:
            out=report(exe,path,sql,"contract","invalid")
            assert out["diagnostic"]["code"]=="postgresql.42601",(sql,out)
    print(f"PASS: {pl_comparisons} PL/pgSQL creation-tier comparisons with stored source and invocation checks")
    print(f"PASS: {verified} source/canonical external declaration and DO comparisons with real pg_proc fields, "
          f"safe native calls and SQLSTATEs on PostgreSQL {version}")


if __name__=="__main__":
    main()
