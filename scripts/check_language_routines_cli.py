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
    ("CREATE FUNCTION no_rights() RETURNS int LEAKPROOF LANGUAGE plpgsql AS 'BEGIN RETURN 1; END'","42501"),
    ("CREATE FUNCTION no_rights(int) RETURNS int LANGUAGE internal AS 'int4abs'","42501"),
    ("CREATE FUNCTION no_rights(text) RETURNS text LANGUAGE c AS '$libdir/fuzzystrmatch','soundex'","42501"),
    ("CREATE FUNCTION lang_locked.denied() RETURNS int LANGUAGE lang_no_validator AS 'BEGIN RETURN 1; END'","42501"),
    ("CREATE FUNCTION no_usage() RETURNS int LANGUAGE lang_restricted AS 'BEGIN RETURN 1; END'","42501"),
    ("DO LANGUAGE lang_restricted 'BEGIN END'","42501"),
    ("DO LANGUAGE c 'anything'","42501"),("DO LANGUAGE internal 'anything'","42501"),
    ("DO LANGUAGE sql 'SELECT 1'","0A000")
]

PROC_ROW = """SELECT json_build_object(
    'schema',n.nspname,'name',p.proname,'owner',pg_get_userbyid(p.proowner),'kind',p.prokind,
    'language',p.prolang::bigint,'args',p.proargtypes::oid[]::bigint[],'result',p.prorettype::bigint,
    'setResult',p.proretset,'source',p.prosrc,'binary',p.probin,'volatility',p.provolatile,
    'strict',p.proisstrict,'securityDefiner',p.prosecdef,'leakproof',p.proleakproof,
    'parallelSafety',p.proparallel,'cost',p.procost,'rows',p.prorows)::jsonb ||
  CASE WHEN p.proargnames IS NULL THEN '{}'::jsonb ELSE jsonb_build_object('argumentNames',p.proargnames) END ||
  CASE WHEN p.proconfig IS NULL THEN '{}'::jsonb ELSE jsonb_build_object('configuration',p.proconfig) END ||
  CASE WHEN p.proargmodes IS NULL THEN '{}'::jsonb ELSE jsonb_build_object('parameterLayout',jsonb_build_object(
    'allTypes',p.proallargtypes::bigint[],'modes',p.proargmodes,'variadic',p.provariadic::bigint)) END
  FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace"""
ROW = PROC_ROW + " WHERE n.nspname='lang_fixture' AND p.proname="

SNAPSHOT_SQL = """SELECT json_build_object(
  'checkFunctionBodies',current_setting('check_function_bodies')::boolean,
  'plpgsqlValidator','pg_catalog.plpgsql_validator(oid)'::regprocedure::oid::bigint,
  'actor',current_user, 'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),
  'creationSchema',current_schema(),'schemas',ARRAY(SELECT nspname FROM pg_namespace),
  'temporarySchema',(SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()),
  'createSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(current_user,oid,'CREATE')),
  'searchPath',current_schemas(true),
  'types',(WITH RECURSIVE row_types(oid) AS (
      SELECT oid FROM pg_type WHERE typtype='c' OR oid='pg_catalog.record'::regtype
      UNION ALL
      SELECT d.oid FROM pg_type d JOIN row_types r ON d.typbasetype=r.oid WHERE d.typtype='d')
    SELECT json_agg(json_build_object('oid',t.oid::bigint,'schema',n.nspname,'name',t.typname,
    'composite',t.oid IN (SELECT oid FROM row_types),
    'usage',has_type_privilege(current_user,t.oid,'USAGE'),'ordinary',t.typtype<>'p' AND t.typisdefined,'arrayOid',NULLIF(t.typarray,0)::bigint))
    FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
    WHERE n.nspname = ANY(current_schemas(true))),
  'closedTypes', true,
  'configurationRoles', ARRAY(SELECT rolname FROM pg_roles),
  'textSearchConfigs', ARRAY(SELECT cfgname FROM pg_ts_config c JOIN pg_namespace n
    ON n.oid=c.cfgnamespace WHERE n.nspname = ANY(current_schemas(true))),
  'closedTransforms', true,
  'transforms', (SELECT coalesce(json_agg(json_build_array(trftype::bigint,trflang::bigint)), '[]') FROM pg_transform),
  'transformTypeIds', (SELECT json_agg(json_build_array(oid::bigint,oid::bigint)) FROM pg_type
    WHERE typnamespace = 'pg_catalog'::regnamespace AND typtype='b' AND typelem=0),
  'visibleRelations',(SELECT coalesce(json_agg(json_build_array(n.nspname,c.relname)),'[]')
    FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
    WHERE n.nspname = ANY(current_schemas(true))),
  'languages',(SELECT json_agg(json_build_object('name',lanname,'oid',oid::bigint,'trusted',lanpltrusted,
    'usage',has_language_privilege(current_user,oid,'USAGE'),'validator',lanvalidator::oid::bigint,
    'inlineHandler',laninline::oid::bigint)) FROM pg_language),
  'existing',(SELECT coalesce(json_agg(json_build_object('schema',n.nspname,'name',p.proname,
    'args',p.proargtypes::oid[]::bigint[])),'[]') FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
    WHERE {existing}),
  'internalSymbols',(SELECT json_agg(DISTINCT prosrc) FROM pg_proc WHERE prolang=
    (SELECT oid FROM pg_language WHERE lanname='internal') AND prosrc IN ('int4abs','generate_series_int4','pg_advisory_unlock_all')),
  'libraries',(SELECT json_agg(json_build_object('spelling',lib,'symbols',syms,
    'absentSymbols',ARRAY['','sqlean_nonexistent_native_symbol'])) FROM
    (SELECT probin AS lib,array_agg(DISTINCT prosrc) AS syms FROM pg_proc WHERE probin='$libdir/fuzzystrmatch' GROUP BY probin) libs)
)"""


SNAPSHOT = SNAPSHOT_SQL.format(existing="n.nspname='lang_fixture'")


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


def domain_return_state(pg, state):
    """Reuse domainState for the actual nominal type that shadows VOID."""
    # The check-free int4 domain and its array companion are all local to
    # this fixture. Keep the observed type OIDs in the language registry.
    data = json.loads(native(pg, """SELECT json_build_object(
        'database',current_database(),'owner',pg_get_userbyid(d.typowner),
        'oid',d.oid::bigint,'base',d.typbasetype::bigint,'modifier',d.typtypmod,
        'dimensions',d.typndims,'notNull',d.typnotnull,'defaultValue',d.typdefault,
        'collation',d.typcollation::bigint,
        'checks',(SELECT count(*) FROM pg_constraint WHERE contypid=d.oid))
        FROM pg_type d WHERE d.oid='lang_fixture.void'::regtype AND d.typtype='d'"""))
    assert data["base"] == 23 and data["checks"] == data["collation"] == 0
    ids = {t["oid"]: dict(schema=t["schema"], name=t["name"]) for t in state["types"]}
    assert ids[data["oid"]] == dict(schema="lang_fixture", name="void")
    assert ids[23] == dict(schema="pg_catalog", name="int4")
    by_oid = {t["oid"]: t for t in state["types"]}
    info = []
    for oid, kind in [(data["oid"], "d"), (23, "b")]:
        entry = by_oid[oid]
        array = by_oid[entry["arrayOid"]]
        info.extend([dict(id=ids[oid], kind=kind, array=ids[array["oid"]], collation=None, usable=entry["usage"]),
                     dict(id=ids[array["oid"]], kind="b", array=None, collation=None, usable=array["usage"])])
    domain = dict(id=ids[data["oid"]], owner=data["owner"], base=ids[23], modifier=data["modifier"],
                  dimensions=data["dimensions"], collation=None, defaultValue=data["defaultValue"],
                  notNull=data["notNull"], constraints=[], expressionChecks=[], values=None)
    registry = {k: state[k] for k in ("actor", "superuser", "schemas", "searchPath", "createSchemas",
                                      "creationSchema", "temporarySchema")}
    return dict(registry, database=data["database"], ownedRoles=[state["actor"]], usableSchemas=state["searchPath"],
                closedNames=[], closedRoutines=[], routines=[], stockScalars=True, types=info, collations=[],
                domains=[domain])


def temporary_registration(pg, pre, state, form):
    # Observe the resolved backend namespace in the very same transaction
    # that creates the test routine. An unbound pg_temp alias remains open.
    start = "BEGIN;" + pre + "CREATE TEMP TABLE temp_anchor(i int);" + SNAPSHOT + ";"
    row = PROC_ROW + " WHERE n.oid=pg_my_temp_schema() AND p.proname='pl_probe'"
    raw, proc, value = native(pg, start + form.rstrip(";") + ";" + row +
                              ";SELECT pg_temp.pl_probe();ROLLBACK").splitlines()
    resolved = json.loads(raw)
    result = json.loads(proc)
    assert result["schema"] == resolved["temporarySchema"] and value == "1"
    for key in ("closedRoutines", "closedLanguages", "absentInternal", "absentLibraries",
                "transformTypeIds", "transforms", "closedTransforms"):
        resolved[key] = state[key]
    return resolved, result


def check_binding_failure(doc, code, status):
    nested = doc["bodyAssurance"]
    assert nested["status"] == status and nested["diagnostic"]["code"] == "postgresql." + code, doc
    assert nested["bindingRule"] == "declaration-failure" and nested["invocationReached"] is False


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
            public_row = PROC_ROW + " WHERE n.nspname='public' AND p.proname='script_body'"
            initial = json.loads(native(pg, create + public_row + ";ROLLBACK"))
            assert item["static"]["status"] == "valid" and item["static"]["stage"] == "sql-creation"
            assert item["static"]["outputRoutine"] == initial
            for tier, status in (("contract", "valid"), ("checked", "checked")):
                response = json.loads(invoke(exe, ["--assurance", tier], source).stdout)
                assert response["status"] == status and response["outputRoutine"] == initial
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
    # Even several deferred utilities cannot make the view visible to the
    # final SELECT at definition. This precedes all invocation-time effects.
    first = ("CREATE FUNCTION g() RETURNS int LANGUAGE sql AS 'SELECT 6'; "
             "CREATE VIEW v AS SELECT 9 AS x; ")
    for final, code in (("SELECT 7", None), ("SELECT x FROM v", "42P01")):
        command = "CREATE FUNCTION scripted() RETURNS int LANGUAGE sql AS $$" + first + final + "$$"
        for source in (command, render(exe, command)):
            item, = json.loads(invoke(exe, ["--postgres-typed"], source).stdout)["statements"]
            start = "BEGIN;" + source.rstrip(";") + ";"
            native(pg, start + "ROLLBACK", code)
            if code:
                assert item["static"]["status"] == "invalid"
                assert item["static"]["diagnostic"]["code"] == "postgresql." + code
            else:
                assert item["static"]["status"] == "valid"
                assert item["definitionBody"]["deferredUtilityCount"] == 2
                assert native(pg, start + "SELECT scripted();SELECT g(),x FROM v;ROLLBACK") == "7\n6|9"



def check_pl_definition(pg, exe, directory):
    pre, state = snapshot(pg, "sqlean_test")
    state["closedRoutines"].append("pl_probe")
    path = Path(directory) / "pl-definition.json"
    path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
    # Keep the creation snapshot constant. Each native invocation then observes
    # the absence or presence of the same named relation in its own transaction.
    cases = [
        ("FUNCTION pl_probe() RETURNS int", "DECLARE n int; BEGIN RETURN 7; END", "SELECT pl_probe()", "7", None),
        ("FUNCTION pl_probe() RETURNS int", "BEGIN RETURN 7; END", "SELECT pl_probe()", "7", None),
        ("FUNCTION pl_probe(x int) RETURNS int", "BEGIN /* 雪; */ PERFORM 'a;b' FROM missing_table; RETURN 7; END",
         "SELECT pl_probe(1)", None, "42P01"),
        ("PROCEDURE pl_probe()", "BEGIN PERFORM 1 FROM missing_table; RETURN; END", "CALL pl_probe()", None, "42P01"),
        ("FUNCTION pl_probe() RETURNS int", "BEGIN NULL; END", "SELECT pl_probe()", None, "2F005"),
        ("FUNCTION pl_probe(x int) RETURNS int", "BEGIN ASSERT x IS NOT NULL; RETURN x + 2; END",
         "SELECT pl_probe(3)", "5", None),
        ("FUNCTION pl_probe(x int) RETURNS SETOF int", "BEGIN RETURN NEXT x; RETURN QUERY SELECT x + 1; END",
         "SELECT array_agg(v) FROM pl_probe(3) v", "{3,4}", None),
        ("FUNCTION pl_probe(x int) RETURNS int", "BEGIN ASSERT x > 0, format('wrong: %s', x); "
         "RAISE NOTICE '%% -> %, %', abs(x), greatest(1,x); RETURN abs(x); END", "SELECT pl_probe(3)", "3", None),
        ("PROCEDURE pl_probe(x text)", "BEGIN EXECUTE x; END", "CALL pl_probe('SELECT 1')", "", None),
        ("FUNCTION pl_probe(x text) RETURNS SETOF int", "BEGIN RETURN QUERY EXECUTE x; END",
         "SELECT * FROM pl_probe('SELECT 4')", "4", None),
        ("FUNCTION pl_probe(x int) RETURNS int", "BEGIN IF x > 2 THEN RETURN 3; ELSIF x > 1 THEN RETURN 2; "
         "ELSEIF x > 0 THEN RETURN 1; ELSE RETURN 0; END IF; END",
         "SELECT pl_probe(3), pl_probe(2), pl_probe(1), pl_probe(0)", "3|2|1|0", None),
        ("FUNCTION pl_probe(x int) RETURNS int", "BEGIN IF x > 0 THEN x := x + 1; ELSE x := x - 1; END IF; RETURN x; END",
         "SELECT pl_probe(2), pl_probe(-2)", "3|-3", None),
        ("FUNCTION pl_probe(x int) RETURNS int", "BEGIN IF x > 0 THEN IF x > 1 THEN RETURN 2; END IF; "
         "ELSE RETURN 5; END IF; RETURN 1; END", "SELECT pl_probe(2), pl_probe(1), pl_probe(0)", "2|1|5", None),
        ("FUNCTION pl_probe() RETURNS int", "BEGIN INSERT INTO missing_table VALUES (7); RETURN 7; END",
         "SELECT pl_probe()", None, "42P01"),
        ("FUNCTION pl_probe() RETURNS int", "BEGIN RETURN unbound_name; END", "SELECT pl_probe()", None, "42703"),
        ("FUNCTION pl_probe() RETURNS SETOF int", "BEGIN RETURN QUERY SELECT n FROM missing_table; END",
         "SELECT * FROM pl_probe()", None, "42P01"),
        ("PROCEDURE pl_probe()", "BEGIN CALL missing_proc(); END", "CALL pl_probe()", None, "42883"),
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
                assert certified["bodyAssurance"]["stage"] == "plpgsql-body"
                if "EXECUTE x;" in body:
                    assert certified["bodyAssurance"]["status"] == "unsupported", certified
                    assert certified["bodyAssurance"]["diagnostic"]["code"] == "plpgsql_dynamic_sql"
                elif error is None:
                    assert certified["bodyAssurance"]["status"] == expected, certified
                elif error == "42P01":
                    assert certified["bodyAssurance"]["status"] == ("invalid" if tier == "contract" else "rejected")
                comparisons += 1
            script = json.loads(invoke(exe, ["--postgres-typed", "--schema", str(path)], form).stdout)
            assert script["statements"][0]["static"]["outputRoutine"] == stored
            observed = native(pg, start + call + ";ROLLBACK", error)
            if error is None:
                assert observed == value, observed
            if error == "42P01":
                late = native(pg, start + "CREATE TABLE missing_table(n int); INSERT INTO missing_table VALUES (7);" +
                              call + ";ROLLBACK")
                if call.startswith("SELECT"):
                    assert late == "7", late
    bad_forms = [
        ("PROCEDURE pl_probe()", "BEGIN RETURN 1; END", "42601"),
        ("FUNCTION pl_probe() RETURNS void", "BEGIN RETURN 1; END", "42804"),
        ("FUNCTION pl_probe() RETURNS int", "BEGIN RETURN; END", "42601"),
        ("FUNCTION pl_probe(x int, x int) RETURNS int", "BEGIN RETURN 1; END", "42P13"),
        ('FUNCTION pl_probe("$1" int) RETURNS int', "BEGIN RETURN 1; END", "42P13"),
        ('FUNCTION pl_probe("$2" int, int) RETURNS int', "BEGIN RETURN 1; END", "42P13"),
        ("FUNCTION pl_probe() RETURNS int", "BEGIN RETURN NEXT 4; END", "42804"),
        ("FUNCTION pl_probe() RETURNS int", "BEGIN RETURN QUERY SELECT 4; END", "42804"),
        ("FUNCTION pl_probe() RETURNS int", "BEGIN IF false THEN RETURN; END IF; RETURN 1; END", "42601"),
        ("FUNCTION pl_probe() RETURNS void", "BEGIN RAISE NOTICE 'missing %'; END", "42601"),
        ("FUNCTION pl_probe(x int) RETURNS trigger", "BEGIN RETURN NEW; END", "42P13"),
        ("FUNCTION pl_probe(x int) RETURNS event_trigger", "BEGIN RETURN; END", "42P13"),
        ("FUNCTION pl_probe() RETURNS event_trigger", "BEGIN RETURN 1; END", "42804"),
    ]
    for signature, body, code in bad_forms:
        command = "CREATE " + signature + " LANGUAGE plpgsql AS $body$" + body + "$body$"
        for form in (command, render(exe, command)):
            native(pg, "BEGIN;" + pre + form, code)
            for tier, expected in [("contract", "invalid"), ("checked", "rejected")]:
                refused = report(exe, path, form, tier, expected)
                assert refused["diagnostic"]["code"] == "postgresql." + code, refused
                if signature.startswith(('FUNCTION pl_probe(x int, x int)', 'FUNCTION pl_probe("$')):
                    check_binding_failure(refused, code, expected)
                comparisons += 1
    # Only the exact positional aliases actually installed in this signature
    # collide. The names "$2" and "$01" are distinct from the sole "$1".
    for name, expression in [('"$2"', '$1'), ('"$01"', '"$01"')]:
        command = (f"CREATE FUNCTION pl_probe({name} int) RETURNS int LANGUAGE plpgsql "
                   f"AS 'BEGIN RETURN {expression}; END'")
        for form in (command, render(exe, command)):
            start = "BEGIN;" + pre + form + ";"
            stored = json.loads(native(pg, start + ROW + "'pl_probe';ROLLBACK"))
            assert native(pg, start + "SELECT pl_probe(7);ROLLBACK") == "7"
            for tier, status in [("contract", "valid"), ("checked", "checked")]:
                result = report(exe, path, form, tier, status)
                assert result["outputRoutine"] == stored
                nested = result["bodyAssurance"]
                assert nested["status"] == status and nested["bindingRule"] == "same-input-oid"
                assert nested["resultOid"] == stored["result"] == 23
    # Catalog lookup completes before the PL validator installs aliases.
    priority = ('CREATE FUNCTION pl_probe("$1" int, y missing_typename) RETURNS int '
                "LANGUAGE plpgsql AS 'BEGIN RETURN 1; END'")
    for form in (priority, render(exe, priority)):
        native(pg, "BEGIN;" + pre + form, "42704")
        result = report(exe, path, form, "contract", "invalid")
        check_binding_failure(result, "42704", "invalid")
    # FOUND is a special variable even if a boolean input has that name.
    for expression, value in [("found", "f"), ("$1", "t")]:
        command = ("CREATE FUNCTION pl_probe(found boolean) RETURNS boolean LANGUAGE plpgsql "
                   f"AS 'BEGIN RETURN {expression}; END'")
        for form in (command, render(exe, command)):
            assert native(pg, "BEGIN;" + pre + form + ";SELECT pl_probe(true);ROLLBACK") == value
            nested = report(exe, path, form, "contract", "valid")["bodyAssurance"]
            assert nested["status"] == "valid" and "bindingRule" not in nested
    for result, body in [("trigger", "RETURN NEW;"), ("event_trigger", "RETURN;")]:
        command = f"CREATE FUNCTION pl_probe() RETURNS {result} AS 'BEGIN {body} END' LANGUAGE plpgsql"
        for form in (command, render(exe, command)):
            stored = json.loads(native(pg, "BEGIN;" + pre + form.rstrip(";") + ";" + ROW + "'pl_probe';ROLLBACK"))
            certified = report(exe, path, form, "contract", "valid")
            assert certified["outputRoutine"] == stored
            comparisons += 1
    trigger = ("CREATE FUNCTION pl_probe() RETURNS trigger LANGUAGE plpgsql AS "
               "'BEGIN IF NEW.a IS NULL THEN NEW.a := 7; END IF; RETURN NEW; END'")
    for form in (trigger, render(exe, trigger)):
        start = "BEGIN;" + pre + form.rstrip(";") + ";"
        stored = json.loads(native(pg, start + ROW + "'pl_probe';ROLLBACK"))
        assert report(exe, path, form, "contract", "valid")["outputRoutine"] == stored
        assert native(pg, start + "CREATE TEMP TABLE rows_to_check(a int);"
                      "CREATE TRIGGER tr BEFORE INSERT ON rows_to_check FOR EACH ROW EXECUTE FUNCTION pl_probe();"
                      "INSERT INTO rows_to_check VALUES (NULL),(2) RETURNING a;ROLLBACK") == "7\n2"
        comparisons += 1
    ordinary = trigger.replace("RETURNS trigger", "RETURNS int")
    native(pg, "BEGIN;" + pre + ordinary, "42601")
    diagnosed = report(exe, path, ordinary, "contract", "invalid")
    assert diagnosed["diagnostic"]["code"] == "postgresql.42601", diagnosed
    temporary = "CREATE FUNCTION pg_temp.pl_probe() RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN 1; END'"
    native(pg, "BEGIN;" + pre + temporary + ";ROLLBACK")
    limited = report(exe, path, temporary, "contract", "unsupported")
    assert "temporary namespace" in limited["diagnostic"]["message"]
    for form in (temporary, render(exe, temporary)):
        namespace, stored = temporary_registration(pg, pre, state, form)
        path.write_text(json.dumps({"tables": [], "languageRoutineState": namespace}))
        for tier, expected in (("contract", "valid"), ("checked", "checked")):
            registered = report(exe, path, form, tier, expected)
            assert registered["outputRoutine"] == stored and registered["bodyAssurance"]["status"] == expected
    # A catalog with an unknown validator cannot attest the stock compiler's behavior.
    del state["plpgsqlValidator"]
    path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
    report(exe, path, "CREATE FUNCTION pl_probe() RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN 1; END'",
           "contract", "unsupported")
    return comparisons


def check_pl_signatures(pg, exe, directory):
    """Compare input identity, output shape, variadic elements and missing-type evidence."""
    pre, state = snapshot(pg, "sqlean_test")
    state["closedRoutines"].append("sig_probe")
    path = Path(directory) / "pl-signature.json"
    path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
    cases = [
        ("(x anyarray) RETURNS anyelement", "RETURN x[1];", None),
        ("(x anyrange) RETURNS anymultirange", "RETURN multirange(x);", None),
        ("(x anycompatible, y anycompatiblearray) RETURNS anycompatible", "RETURN x;", None),
        ("(x anyelement) RETURNS anyenum", "RETURN x;", None),
        ("(x anyelement) RETURNS anyrange", "RETURN x;", "42P13"),
        ("(x anyelement) RETURNS anycompatible", "RETURN x;", "42P13"),
        ("(x anycompatible) RETURNS anycompatiblerange", "RETURN x;", "42P13"),
        ("(x anycompatiblemultirange) RETURNS int", "RETURN 0;", "0A000"),
        ("(x anyarray, OUT y anycompatible)", "RETURN;", "42P13"),
        ("(x int, x int, y missing_typename) RETURNS int", "RETURN 1;", "42P13"),
        ("(x int, OUT y int)", "y := x; RETURN;", None),
        ("(INOUT x int)", "x := x+1;", None),
        ("(x int, OUT y int, OUT z text) RETURNS record", "y := x; z := 'str'; RETURN;", None),
        ("(x int, OUT y int) RETURNS text", "RETURN;", "42P13"),
        ("(x int, OUT y int) RETURNS int", "RETURN x;", "42804"),
        ("(x int, OUT x int) RETURNS int", "RETURN;", "42P13"),
        ("(x int) RETURNS TABLE (y int)", "RETURN QUERY SELECT x;", None),
        ("(x int) RETURNS TABLE (y int, z text)", "RETURN QUERY SELECT x, 'str';", None),
        ("(VARIADIC a int[]) RETURNS int", "RETURN a[1];", None),
        ("(VARIADIC a anyarray) RETURNS anyelement", "RETURN a[1];", None),
        ("(VARIADIC a int) RETURNS int", "RETURN a;", "42P13"),
        ("(VARIADIC a int[], x int) RETURNS int", "RETURN x;", "42P13"),
        ("(x missing_type_name) RETURNS int", "RETURN 1;", "42704"),
        ("() RETURNS missing_type_name", "RETURN 1;", "42704"),
        ("(x missing_table.col%TYPE) RETURNS int", "RETURN 1;", "42P01"),
        ("() RETURNS SETOF missing_table.col%TYPE", "RETURN;", "42P01"),
        ("() RETURNS int COST 0.0000001", "RETURN 1;", None),
        ("() RETURNS SETOF int COST 0.125 ROWS 1.75", "RETURN NEXT 1;", None),
        ("() RETURNS int COST 0.0", "RETURN 1;", "22023"),
        ("() RETURNS int SET transaction_read_only = on", "RETURN 1;", "0A000"),
        ("() RETURNS int SET role = absent_role", "RETURN 1;", "22023"),
        ("() RETURNS int SET default_text_search_config = absent_configuration", "RETURN 1;", "22023"),
        ("() RETURNS int SET client_min_messages = ERROR", "RETURN 1;", None),
        ("() RETURNS int SET work_mem = '1MB' SET client_min_messages = 'DEBUG1' SET work_mem = '2MB'",
         "RETURN 1;", None),
        ("(x real[]) RETURNS real[]", "RETURN x;", None),
        ("(x numeric(5,2)) RETURNS decimal(3,1)", "RETURN x;", None),
        ("(x numeric(3,-2)[]) RETURNS numeric(4,-1)[]", "RETURN x;", None),
        ("(x bit varying(5)) RETURNS varbit(6)", "RETURN x;", None),
        ("(x time(4) with time zone) RETURNS timetz(1)", "RETURN x;", None),
        ("(x timestamp(9)) RETURNS timestamp(6)", "RETURN x;", None),
        ("(x interval day to second(2)) RETURNS interval(1)", "RETURN x;", None),
        ("(x pg_catalog.numeric(5,2)) RETURNS pg_catalog.numeric(5,2)", "RETURN x;", None),
        ("(x numeric(0)) RETURNS int", "RETURN 1;", "22023"),
        ("(x numeric(1001)) RETURNS int", "RETURN 1;", "22023"),
        ("(x numeric(10,1100)) RETURNS int", "RETURN 1;", "22023"),
        ("(x numeric(10,-1100)) RETURNS int", "RETURN 1;", "22023"),
        ("(x varchar(0)) RETURNS int", "RETURN 1;", "22023"),
        ("(x char(0)) RETURNS int", "RETURN 1;", "22023"),
        ("(x bit(0)) RETURNS int", "RETURN 1;", "22023"),
        ("(x date(3)) RETURNS int", "RETURN 1;", "42601"),
        ("(x missing_type_name, y numeric(0)) RETURNS int", "RETURN 1;", "42704"),
        ("(a int, a int) RETURNS int ROWS 3", "RETURN 1;", "42P13"),
        ("(a int, a int) RETURNS int ROWS 0", "RETURN 1;", "22023"),
        ("(a int) RETURNS missing_type_name ROWS 3", "RETURN 1;", "42704"),
        ("(a int) RETURNS anyelement ROWS 3", "RETURN 1;", "22023"),
        ("(a int) RETURNS anyelement SET role = absent_role", "RETURN 1;", "42P13"),
        ("(a int, a int) RETURNS int SET transaction_read_only = on", "RETURN 1;", "42P13"),
    ]
    count = 0
    for declaration, body, error in cases:
        sql = "CREATE FUNCTION sig_probe" + declaration + " LANGUAGE plpgsql AS $$BEGIN " + body + " END$$"
        for form in (sql, render(exe, sql)):
            start = "BEGIN;" + pre + form + ";"
            if error:
                native(pg, start + "ROLLBACK", error)
                result = report(exe, path, form, "contract", "invalid")
                assert result["diagnostic"]["code"] == "postgresql." + error, (form, result)
                if declaration.startswith(("(x int, x int, y missing_typename)", "(x missing_type_name)",
                                           "() RETURNS missing_type_name", "(x numeric(0)", "(x numeric(1001)",
                                           "(x numeric(10,1100)", "(x varchar(0)",
                                           "(x char(0)", "(x bit(0)", "(x date(3)", "(x missing_type_name,")):
                    check_binding_failure(result, error, "invalid")
            else:
                stored = json.loads(native(pg, start + ROW + "'sig_probe';ROLLBACK"))
                result = report(exe, path, form, "contract", "valid")
                assert result["outputRoutine"] == stored, (form, result, stored)
                if declaration.startswith("() RETURNS int SET ") and body == "RETURN 1;":
                    evidence = result["bodyAssurance"]
                    assert evidence["stage"] == "plpgsql-body" and evidence["status"] == "valid", evidence
                    assert evidence["routineSettings"]["proconfig"] == stored["configuration"], evidence
                    assert evidence["routineSettings"]["registered"] is True, evidence
                    assert native(pg, start + "SELECT sig_probe();ROLLBACK") == "1"
            count += 1
            if not error and declaration.startswith(("(x timestamp(9)", "(x pg_catalog.numeric(")):
                nested = result["bodyAssurance"]
                assert nested["status"] == "valid" and nested["bindingRule"] == "same-input-oid"
                assert nested["resultOid"] == stored["result"] == stored["args"][0]
    state.pop("closedTypes")
    state.pop("visibleRelations")
    state.pop("configurationRoles")
    state.pop("textSearchConfigs")
    path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
    for typ in ("missing_type_name", "missing_table.col%TYPE"):
        sql = f"CREATE FUNCTION sig_probe(x {typ}) RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN 1; END'"
        report(exe, path, sql, "contract", "unsupported")
    for setting in ("role=absent_role", "default_text_search_config=absent_configuration"):
        sql = f"CREATE FUNCTION sig_probe() RETURNS int LANGUAGE plpgsql SET {setting} AS 'BEGIN RETURN 1; END'"
        report(exe, path, sql, "contract", "unsupported")
    return count


def check_shadow_types(pg, exe, directory):
    # The path explicitly places lang_fixture before pg_catalog. Compare the
    # actual parameter and result OIDs, including a system-type control.
    names = ("text", "name", "date", "uuid", "json", "jsonb", "bytea", "int4", "timetz", "timestamptz")
    shadows = (*names, "void", "time", "timestamp")
    native(pg, "".join(f'CREATE DOMAIN lang_fixture."{n}" AS pg_catalog.int4;' for n in shadows))
    native(pg, """CREATE TYPE lang_fixture.test_comp AS (v int);
        CREATE DOMAIN lang_fixture.test_dom AS lang_fixture.test_comp;
        CREATE DOMAIN lang_fixture.test_dom_dom AS lang_fixture.test_dom;""")
    pre, state = snapshot(pg, "sqlean_test")
    kinds = {(t["schema"], t["name"]): t["composite"] for t in state["types"]}
    assert kinds["pg_catalog", "record"] and kinds["pg_catalog", "pg_class"]
    assert not kinds["pg_catalog", "_record"] and not kinds["lang_fixture", "text"]
    for name in ("test_comp", "test_dom", "test_dom_dom"):
        assert kinds["lang_fixture", name] and not kinds["lang_fixture", "_" + name]
    state["closedRoutines"].append("pl_shadow")
    path = Path(directory) / "pl-shadow.json"
    path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
    ids = {(t["schema"], t["name"]): t["oid"] for t in state["types"]}
    arrays = {(t["schema"], t["name"]): t["arrayOid"] for t in state["types"]}
    comparisons = 0
    cases = [(n, ids["lang_fixture", n]) for n in names]
    cases.extend([("integer", ids["pg_catalog", "int4"]), ("pg_catalog.text", ids["pg_catalog", "text"]),
                  ("text[]", arrays["lang_fixture", "text"]),
                  ("time", ids["pg_catalog", "time"]), ("timestamp", ids["pg_catalog", "timestamp"]),
                  ("time with time zone", ids["pg_catalog", "timetz"]),
                  ("timestamp with time zone", ids["pg_catalog", "timestamptz"]),
                  ('"time"', ids["lang_fixture", "time"]), ('"timestamp"', ids["lang_fixture", "timestamp"])])
    for typ, oid in cases:
        sql = f"CREATE FUNCTION pl_shadow(x {typ}) RETURNS {typ} LANGUAGE plpgsql AS 'BEGIN RETURN x; END'"
        for form in (sql, render(exe, sql)):
            # Read the row under pg_catalog so the observer uses the built-in jsonb.
            stored = json.loads(native(pg, "BEGIN;" + pre + form + ";SET LOCAL search_path=pg_catalog;" +
                                       ROW + "'pl_shadow';ROLLBACK"))
            assert stored["result"] == oid and stored["args"] == [oid], (form, stored)
            observed = report(exe, path, form, "contract", "valid")
            assert observed["outputRoutine"] == stored
            if typ in (*names, "text[]", "pg_catalog.text", '"time"', '"timestamp"'):
                nested = observed["bodyAssurance"]
                assert nested["status"] == "valid" and nested["bindingRule"] == "same-input-oid"
                assert nested["resultOid"] == oid
                assert native(pg, "BEGIN;" + pre + form + ";SELECT pg_typeof(pl_shadow(NULL::" + typ +
                              "))::oid;ROLLBACK") == str(oid)
            if typ in ("pg_catalog.text", '"time"', '"timestamp"'):
                assert native(pg, "BEGIN;" + pre + form + ";SELECT pl_shadow(12::pg_catalog.int4::" + typ +
                              ");ROLLBACK") == "12"
            comparisons += 1
    # The same typname does not imply the input and result OIDs agree.
    # A value that needs a different domain conversion can fail at invocation.
    mismatch = "CREATE FUNCTION pl_shadow(x pg_catalog.text) RETURNS text LANGUAGE plpgsql AS 'BEGIN RETURN x; END'"
    for form in (mismatch, render(exe, mismatch)):
        answer = report(exe, path, form, "contract", "valid")
        stored = answer["outputRoutine"]
        assert stored["args"] == [25] and stored["result"] == ids["lang_fixture", "text"]
        assert answer["bodyAssurance"]["status"] == "unsupported"
        assert answer["bodyAssurance"]["diagnostic"]["code"] == "routine_signature"
        assert "bindingRule" not in answer["bodyAssurance"]
        start = "BEGIN;" + pre + form + ";"
        assert native(pg, start + "SELECT pl_shadow('12'::pg_catalog.text);ROLLBACK") == "12"
        native(pg, start + "SELECT pl_shadow('bad'::pg_catalog.text);ROLLBACK", "22P02")
    # Unqualified VOID is a GenericType. A shadowing domain changes the
    # compile-time RETURN rule and cannot use the built-in void evidence.
    shadow = "CREATE FUNCTION pl_shadow() RETURNS void LANGUAGE plpgsql AS 'BEGIN RETURN 1; END'"
    for form in (shadow, render(exe, shadow)):
        stored = json.loads(native(pg, "BEGIN;" + pre + form + ";SET LOCAL search_path=pg_catalog;" +
                                   ROW + "'pl_shadow';ROLLBACK"))
        assert stored["result"] == ids["lang_fixture", "void"], stored
        minimal = dict(tables=[], languageRoutineState=state)
        path.write_text(json.dumps(minimal))
        declaration = report(exe, path, form, "contract", "valid")
        assert declaration["outputRoutine"] == stored
        assert declaration["bodyAssurance"]["status"] == "unsupported"
        assert declaration["bodyAssurance"]["diagnostic"]["code"] == "routine_domain_assignment"
        complete = dict(minimal, domainState=domain_return_state(pg, state))
        path.write_text(json.dumps(complete))
        for tier, status in (("contract", "valid"), ("checked", "checked")):
            doc = report(exe, path, form, tier, status)
            assert doc["outputRoutine"] == stored
            nested = doc["bodyAssurance"]
            assert nested["status"] == status and nested["bindingRule"] == "int4-domain"
            assert nested["resultOid"] == stored["result"]
        assert native(pg, "BEGIN;" + pre + form + ";SELECT pl_shadow();ROLLBACK") == "1"
        # Disagree only in the domain snapshot. The language snapshot
        # must still resolve the declared result to lang_fixture.void.
        complete["domainState"]["searchPath"] = list(reversed(state["searchPath"]))
        assert complete["domainState"]["searchPath"] != complete["languageRoutineState"]["searchPath"]
        path.write_text(json.dumps(complete))
        pending = report(exe, path, form, "contract", "valid")["bodyAssurance"]
        assert pending["status"] == "unsupported" and pending["diagnostic"]["code"] == "routine_domain_assignment"
        # Changing the declaration path too resolves the built-in void.
        alternate = dict(state, searchPath=complete["domainState"]["searchPath"], creationSchema="public")
        assert alternate["searchPath"] == ["public", "pg_catalog", "lang_fixture"]
        path.write_text(json.dumps(dict(tables=[], languageRoutineState=alternate)))
        native(pg, "BEGIN; SET LOCAL search_path=public,pg_catalog,lang_fixture;" + form, "42804")
        assert report(exe, path, form, "contract", "invalid")["diagnostic"]["code"] == "postgresql.42804"
        path.write_text(json.dumps(minimal))
    for form in (shadow.replace("RETURN 1", "RETURN"), render(exe, shadow.replace("RETURN 1", "RETURN"))):
        native(pg, "BEGIN;" + pre + form, "42601")
        assert report(exe, path, form, "contract", "invalid")["diagnostic"]["code"] == "postgresql.42601"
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
                legacy = json.loads(path.read_text())
                for binding in legacy["languageRoutineState"]["types"]:
                    del binding["composite"]
                old_path = Path(temp) / "legacy.json"
                old_path.write_text(json.dumps(legacy))
                assert (report(exe, old_path, POSITIVE[0][1], "contract", "valid") ==
                        report(exe, path, POSITIVE[0][1], "contract", "valid"))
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
            ("plpgsql", "BEGIN RETURN; END", "42601"),
        ]:
            declaration = f"CREATE FUNCTION deferred() RETURNS int AS $b${body}$b$ LANGUAGE {language}"
            for src in (declaration, render(exe, declaration)):
                out = report(exe, path, src, "contract", "valid")
                report(exe, path, src, "checked", "checked")
                start = "BEGIN;" + pre + "SET LOCAL check_function_bodies=off;" + src + ";"
                stored = json.loads(native(pg, start + ROW + "'deferred';ROLLBACK"))
                assert stored == out["outputRoutine"], (src, stored, out)
                if language == "plpgsql" and body.startswith("BEGIN"):
                    assert out["stage"] == "plpgsql-creation" and out["checkFunctionBodies"] is False
                    assert "bodyAssurance" not in out
                    script = json.loads(invoke(exe, ["--postgres-typed", "--schema", str(path)], src).stdout)
                    assert script["statements"][0]["static"] == out
                answer = native(pg, start + "SELECT deferred();ROLLBACK", error)
                if error is None:
                    assert answer == "7", (src, answer)
                verified += 1
        aliases = 'CREATE FUNCTION deferred("$1" int) RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN 1; END$$'
        start = "BEGIN;" + pre + "SET LOCAL check_function_bodies=off;" + aliases + ";"
        stored = json.loads(native(pg, start + ROW + "'deferred';ROLLBACK"))
        assert report(exe, path, aliases, "contract", "valid")["outputRoutine"] == stored
        native(pg, start + "SELECT deferred(1)", "42P13")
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
        # An explicit language inventory determines the first native error.
        pre, superuser = snapshot(pg, "sqlean_test")
        path.write_text(json.dumps({"tables": [], "languageRoutineState": superuser}))
        for sql, code in [("DO LANGUAGE c 'x'", "0A000"), ("DO LANGUAGE sql 'x'", "0A000"),
                          ("DO LANGUAGE plpgsql 'not_a_block'", "42601")]:
            for form in (sql, render(exe, sql)):
                native(pg, "BEGIN;" + pre + form + ";ROLLBACK", code)
                assert report(exe, path, form, "contract", "invalid")["diagnostic"]["code"] == "postgresql." + code
        path.write_text(json.dumps({"tables":[]}))
        for sql in ["DO LANGUAGE c 'x'", "DO LANGUAGE sql 'x'"]:
            doc = report(exe, path, sql, "contract", "invalid")
            assert doc["diagnostic"]["code"] == "postgresql.0A000" and doc["externalConditions"], doc
            assert doc["bodyLookup"]["priorDiagnostic"]["code"] == "language_routine.catalog"
        # No inventory is needed to exclude this body under the built-in
        # handler. Permission checks may still precede the block error.
        malformed = "DO LANGUAGE plpgsql 'not_a_block'"
        for form in (malformed, render(exe, malformed)):
            for tier, status in [("contract", "invalid"), ("checked", "rejected")]:
                doc = report(exe, path, form, tier, status)
                assert doc["diagnostic"]["code"] == "language_routine.block", doc
                assert doc["refutation"] == "builtin-plpgsql-inline", doc
        for sql in ["DO LANGUAGE plpgsql","DO LANGUAGE plpgsql LANGUAGE sql 'x'","DO 'x' 'y'"]:
            out=report(exe,path,sql,"contract","invalid")
            assert out["diagnostic"]["code"]=="postgresql.42601",(sql,out)
        pl_comparisons += check_pl_signatures(pg, exe, temp)
        pl_comparisons += check_shadow_types(pg, exe, temp)
    print(f"PASS: {pl_comparisons} PL/pgSQL creation-tier comparisons with stored source and invocation checks")
    print(f"PASS: {verified} source/canonical external declaration and DO comparisons with real pg_proc fields, "
          f"safe native calls and SQLSTATEs on PostgreSQL {version}")


if __name__=="__main__":
    main()
