#!/usr/bin/env python3
"""Check 12 polymorphic SQL definitions and one temporary PL/pgSQL initializer."""
import argparse
import ast
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_sql_polymorphic_frames_cli import check_frames
from check_sql_polymorphic_projection_cli import check_projection
from check_assurance_cli import EXE, ROOT
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from extract_statement_corpus import statement_spans
from sql_family_context import invocation


# Only these statements are extracted. No surrounding setup commands or
# Python fixtures run. Pin the declaration pairs before any native replay.
POLY = "check_polymorphic_routine_bodies_cli.py"
SOURCES = {
    "least": ("check_callable_definitions_cli.py","app.least_accum("),
    "temporary": ("check_conversion_identities_cli.py","pg_temp.try_conversion("),
    "element": (POLY,"test(x anyelement) RETURNS anyelement LANGUAGE SQL AS"),
    "compatible": (POLY,"test(x anycompatible,y"),
    "multi": (POLY,"mr(x anymultirange)"),
    "common": (POLY,"mr(x anycompatiblemultirange,"),
    "first": (POLY,"packed(VARIADIC anyarray)"),
    "leading": (POLY,"packed(anyelement,VARIADIC"),
    "text": (POLY,"greeting(anyelement DEFAULT"),
    "set": (POLY,"est(anyelement)"),
    "indexed": (POLY,"pairs(anyarray)"),
    "missing": ("check_sql_source_bodies.py","sqlean_poly(anyelement)"),
    "project": ("check_written_aggregate_drops_cli.py","app.least_trans("),
}
MATRIX = {"integer":("3","5"), "bigint":("3","5"), "numeric":("3","5"),
          "boolean":("FALSE","TRUE"), "text":("'a'","'b'"), "json":("'3'","'5'"),
          "date":("'2000-01-01'","'2000-01-02'")}
PAIRS_SHA = "48036e30810a4581aba6515d0f12e83254bfc79f791d3b786904de2b0cd626ec"
HELPER = "CREATE FUNCTION pg_temp.catalog_image() RETURNS jsonb LANGUAGE SQL AS 'SELECT NULL::jsonb'"
SUPPLIED = {"tables":[], "plpgsqlCommandText":"SELECT 3 AS a", "plpgsqlTemporaryRoutine":HELPER}


def source(file, header):
    prefix = "CREATE FUNCTION "+header
    found = set()
    for node in ast.walk(ast.parse((ROOT/"scripts"/file).read_text())):
        if not isinstance(node,ast.Constant) or not isinstance(node.value,str) or prefix not in node.value:
            continue
        raw = node.value+";"
        for start,end in statement_spans(raw):
            text = raw[start:end-1].strip()
            if text.startswith(prefix):
                found.add(text)
    require(len(found)==1, (file,header,found))
    return found.pop()


def declarations(binary):
    pairs,items = {},{}
    for name,where in SOURCES.items():
        src = source(*where)
        original = typed(binary,src)
        rendered = typed(binary,original["canonical"])
        require(original["ast"] == rendered["ast"] and original["canonical"] == rendered["canonical"],
                ("changed routine AST",name))
        pairs[name] = (src,original["canonical"])
        items[name] = (original,rendered)
    require(fingerprint(list(pairs.values()))==PAIRS_SHA,"unreviewed declaration pair")
    return pairs,items


def exercise(conn, sql, expected, setup=(), call=None, result=None, error_in_initializer=False):
    import psycopg
    phase = "setup"
    try:
        with conn.transaction(force_rollback=True):
            for stmt in setup:
                conn.execute(stmt)
            phase = "create"
            conn.execute(sql)
            if call:
                phase = "entry"
                rows = conn.execute(call).fetchall()
                require(rows==result,(sql,call,result,rows))
    except psycopg.Error as exc:
        require((phase,exc.sqlstate)==expected,(sql,call,phase,exc.sqlstate,str(exc),expected))
        if error_in_initializer:
            require("during statement block local variable initialization" in (exc.diag.context or ""),
                    ("handler ran before initializer",exc.diag.context))
        return
    require(expected is None,(sql,call,"expected rejection",expected))


def packed(conn, name, sql):
    # Non-unit bounds exercise the distinction between $1[1] and the
    # first generated cell. The two-dimensional case reads NULL with
    # one subscript. Greatest and max both ignore SQL NULL.
    for array,leading,want in [
        ("NULL",None,None), ("'{}'",None,None), ("'{NULL,NULL}'",None,None),
        ("'[0:2]={3,NULL,7}'",None,7), ("'[-4:-2]={7,2,5}'",0,7),
        ("'{{1,2},{4,3}}'",None,None), ("'{1,4}'",9,9 if name=="leading" else 4),
        ("'{}'",8,8 if name=="leading" else None),
    ]:
        arg = (("NULL" if leading is None else str(leading))+"::int,") if name=="leading" else ""
        call = f"SELECT public.packed({arg}VARIADIC {array}::int[])"
        exercise(conn,sql,None,call=call,result=[(want,)])
    for ty,(low,high) in MATRIX.items():
        # Keep the same parameter order and substitutions as the reported
        # matrix. Only this fixed, reviewed table contributes SQL fragments.
        arg = f"{low}::{ty}," if name=="leading" else ""
        term = f"public.packed({arg}VARIADIC ARRAY[{low}::{ty},{high}::{ty}])"
        if ty in ("boolean","json"):
            exercise(conn,sql,("entry","42883"),call="SELECT "+term)
        else:
            call = f"SELECT pg_typeof(x)::text,x::text FROM (SELECT {term} AS x) s"
            exercise(conn,sql,None,call=call,result=[(ty,high.strip("'"))])


def native(args,pairs):
    import psycopg
    require(fingerprint(list(pairs.values()))==PAIRS_SHA,"unreviewed native invocation source")
    calls = {
        "element": ("SELECT public.test('value'::text),public.test(NULL::text)",[("value",None)]),
        "compatible": ("SELECT public.test(1::smallint,2::bigint),pg_typeof(public.test(1::smallint,2::bigint))::text",
                       [(1,"bigint")]),
        "multi": ("SELECT public.mr('{[1,4)}'::int4multirange)::text",[("{[1,4)}",)]),
        "common": ("SELECT public.mr('{}'::int4multirange,2::smallint)",[(2,)]),
        "set": ("SELECT * FROM public.est(4)",[(4,)]),
        "indexed": ("SELECT * FROM public.pairs('[0:2]={4,NULL,7}'::int[]) AS t(i int,v int) ORDER BY 1",
                    [(0,4),(1,None),(2,7)]),
        "text": ("SELECT public.greeting(),public.greeting(NULL::int),public.greeting(3),public.greeting(true)",
                 [("World",None,"3","true")]),
    }
    with connection(args) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user="sqlean_test",
            dbname="postgres", autocommit=True) as conn:
        require(conn.info.server_version==160015 and conn.execute("""SELECT current_schema(),
            to_regnamespace('app') IS NULL, to_regclass('sqlean_missing_relation') IS NULL,
            current_setting('check_function_bodies')""").fetchone()==("public",True,True,"on"),
            "expected fresh PostgreSQL 16.15")
        for name,pair in pairs.items():
            for sql in pair:
                if name in calls:
                    call,rows = calls[name]
                    exercise(conn,sql,None,call=call,result=rows)
                elif name in ("first","leading"):
                    packed(conn,name,sql)
                elif name in ("least","project"):
                    exercise(conn,sql,("create","3F000"))
                    callee = "least_accum" if name=="least" else "least_trans"
                    call = f"SELECT app.{callee}(9,VARIADIC '[0:2]={{4,NULL,7}}'::int[])"
                    exercise(conn,sql,None,("CREATE SCHEMA app",),call,[(4 if name=="least" else 9,)])
                elif name=="missing":
                    call = "SELECT public.sqlean_poly(4)"
                    exercise(conn,sql,("entry","42P01"),call=call)
                    exercise(conn,sql,None,("CREATE TEMP VIEW sqlean_missing_relation AS SELECT 8 AS a",),call,[(8,)])
                elif name=="temporary":
                    call = "SELECT pg_temp.try_conversion('SELECT 3 AS a')"
                    exercise(conn,sql,("entry","42883"),call=call,error_in_initializer=True)
                    exercise(conn,sql,None,(HELPER,),call,[("00000",)])
                else:
                    raise AssertionError(name)


ORIGINAL = {"element":["input:1"],"compatible":["input:1"],"multi":["input:1"],"common":["input:2"],
            "set":["input:1"],"indexed":[["indexed",1]]}


def verify_fact(name,body):
    if name=="temporary":
        fact = body["entryFlow"]
        require(body["diagnostic"]["code"] == "postgresql.42883" and fact["stage"]=="first-use"
                and fact["rule"]=="temporary-initializer" and fact["missingRoutine"]=="catalog_image"
                and fact["unboundDiagnostic"]["code"]=="function_signature"
                and fact["localTypeOid"]==3802 and fact["executeReached"] is False,(name,body))
        return
    require(body["status"]=="unsupported" and body["diagnostic"]["code"]=="routine_polymorphic_invocation"
            and body["stage"]=="sql-body",("caller required",name,body))
    if name in ORIGINAL:
        require(body["polymorphicFamily"]["symbolicBody"]["tokens"]==ORIGINAL[name]
                and "independentBody" not in body,(name,body))
        return
    fact = body["independentBody"]
    require(fact["scope"],(name,body))
    if name in ("least","project"):
        want = [["leastMin",["input",1],2]] if name=="least" else ["input:1"]
        require(fact["rule"]=="unavailable-schema" and fact["schema"]=="app"
                and fact["symbolicBody"]["tokens"]==want and fact["outputShape"]
                and "polymorphicFamily" not in body,(name,body))
    elif name=="missing":
        require(fact["rule"]=="missing-range" and fact["stage"]=="first-use"
                and fact["sqlstate"]=="42P01" and fact["relation"]=="sqlean_missing_relation",(name,body))
    elif name=="text":
        require(fact["rule"]=="text-default" and fact["omitted"]=="World"
                and fact["explicitNull"] is None and fact["resultOid"]==25,(name,body))
    else:
        position,seed = (1,"subscript-1") if name=="first" else (2,"argument-1")
        matrix = [dict(element=t,sqlstate="42883" if t in ("boolean","json") else None) for t in MATRIX]
        require(fact["rule"]=="greatest-max" and fact["reverse"] is True and fact["index"]=="i"
                and fact["seed"]==seed and fact["arrayPosition"]==position and fact["stockBindings"]==matrix,
                (name,body))


def cli(binary,tmp,name,sql,item):
    script = item["static"]
    nested = script["bodyAssurance"]
    entry = name not in ORIGINAL and name != "temporary"
    positive = name not in ("missing", "temporary")
    require(("familyContext" in nested) == positive and ("polymorphicEntry" in nested) == entry,
            ("stock body coverage", name, nested))
    original = invocation(nested).copy()
    if name != "temporary":
        proof = original.pop("staticContract")
        require(proof["kind"] == "polymorphic" and proof["obligations"] and
                proof["conditions"] and proof["specialization"]["callerSupplied"] is False, (name, proof))
    app = name in ("least","project")
    path = tmp/"snapshot.json"
    path.write_text('{"tables":[]}')
    for tier in ("contract","checked"):
        answer = assurance(binary,sql,tier)
        require(("familyContext" in answer) == positive and
                answer.get("polymorphicEntry") == nested.get("polymorphicEntry"), ("body coverage", name, answer))
        if name != "temporary":
            require(answer.get("familyContext") == nested.get("familyContext") and
                    answer["invocationAssurance"]["staticContract"] == proof, (name,answer))
        answer = invocation(answer)
        creation = answer.pop("creationAssurance")
        expected = ("invalid" if tier=="contract" else "rejected") if app else (
                    "valid" if tier=="contract" else "checked")
        require(creation["status"]==expected and
                (not app or creation["diagnostic"]["code"]=="postgresql.3F000"), (name,creation))
        if tier=="contract":
            require(script == {**creation,"bodyAssurance":nested} and answer==original,(name,script,answer))
        if name=="temporary":
            require(answer["status"]==("invalid" if tier=="contract" else "rejected")
                    and answer["stage"]=="plpgsql-body" and answer["externalConditions"],(name,answer))
        verify_fact(name,answer)
        old = assurance(binary,sql,tier,path)
        require("familyContext" not in old, ("stock assumptions on supplied snapshot",name,old))
        if name == "temporary":
            # A tables-only snapshot permits conditional installation. It
            # supplies no catalog_image() when the initializer first runs.
            install = old.pop("creationAssurance")
            contract = install["staticContract"]
            require(install["status"] == expected and
                    contract["kind"] == "plpgsql-creation-prerequisites" and
                    contract["resolution"] == "conditional-installation" and old == answer,
                    ("temporary initializer on empty snapshot", install, old))
            continue
        if entry:
            require(old["polymorphicEntry"] == dict(nested["polymorphicEntry"], installation="assumed"),
                    ("supplied body domain", name, old))
            old = invocation(old)
        elif name in ("element", "compatible", "multi", "common", "set"):
            old = check_projection(old, tier, ORIGINAL[name])
        elif name == "indexed":
            old = check_frames(old, tier, ORIGINAL[name], strict=False)
        require(old.pop("staticContract",None)==proof,("supplied polymorphic obligation",name,old))
        require(old["status"]=="unsupported" and not any(key in old for key in
                ("entryFlow","polymorphicFamily","independentBody","temporaryImage","staticContract")),(name,old))
    if name=="temporary":
        path.write_text(json.dumps(SUPPLIED))
        for tier,status in (("contract","valid"),("checked","checked")):
            answer = assurance(binary,sql,tier,path)
            proof = answer["temporaryImage"]
            require(answer["status"]==status and answer["creationAssurance"]["status"]=="unsupported"
                    and proof==dict(routine="catalog_image",resultOid=3802,executeReached=True,initial=None,
                                    after=None,distinct=False,caught="ZX001",returned="00000"), (sql,answer))
    if name=="missing":
        context = {"tables":[],"routineInvocationTypes":["integer"]}
        path.write_text(json.dumps(context))
        missing = assurance(binary,sql,"contract",path)
        require(missing["status"]=="invalid" and missing["diagnostic"]["code"]=="relation_binding",(sql,missing))
        context["tables"].append({"name":"sqlean_missing_relation","columns":[{"name":"a","type":"int"}]})
        path.write_text(json.dumps(context))
        require(assurance(binary,sql,"contract",path)["status"]=="valid",sql)


def controls(binary,tmp,pairs):
    for name,old,new in [
        ("first","max($1[i])","max($1[2])"),
        ("leading","generate_subscripts($2,1,true)","generate_subscripts($2,2,true)"),
        ("first","greatest($1[1]","greatest($1[2]"),
        ("text","'World'::text","3"),
        ("missing","sqlean_missing_relation","pg_class"),
        ("least","app.least_accum","public.least_accum"),
    ]:
        src = pairs[name][0]
        require(old in src,(name,old))
        doc = assurance(binary,src.replace(old,new),"contract")
        require(("familyContext" in doc) == (name == "least") and "polymorphicEntry" not in doc and
                "independentBody" not in invocation(doc),(name,doc))
    path = tmp/"mutated.json"
    for change in [
        {"plpgsqlCommandText":"SELECT 1 / 0"}, {"plpgsqlCommandText":"SELECT 3; SELECT 4"},
        {"plpgsqlTemporaryRoutine":HELPER.replace("NULL::jsonb","NULL::text")},
        {"plpgsqlTemporaryRoutine":HELPER.replace("catalog_image","other_image")},
        {"plpgsqlTemporaryRoutine":HELPER + "; SELECT 4"}, {"plpgsqlInitialCatalog":True},
    ]:
        path.write_text(json.dumps({**SUPPLIED,**change}))
        held = assurance(binary,pairs["temporary"][0],"contract",path)
        require(held["status"]=="unsupported" and "temporaryImage" not in held,(change,held))
    path.write_text(json.dumps(SUPPLIED))
    for old,new in [("ERRCODE='ZX001'","ERRCODE='ZX002'"),("IS DISTINCT FROM","IS NOT DISTINCT FROM")]:
        src = pairs["temporary"][0]
        require(old in src,(old,src))
        held = assurance(binary,src.replace(old,new),"contract",path)
        require(held["status"]=="unsupported" and "temporaryImage" not in held,(new,held))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary",type=Path,default=EXE)
    parser.add_argument("--local-bin",type=Path,required=True)
    args = parser.parse_args()
    pairs,items = declarations(args.binary)
    with TemporaryDirectory() as tmp:
        for name,pair in pairs.items():
            for sql,item in zip(pair,items[name],strict=True):
                cli(args.binary,Path(tmp),name,sql,item)
        controls(args.binary,Path(tmp),pairs)
    native(args,pairs)
    print("Checked 12 SQL invocation contracts and one PL/pgSQL initializer on both spellings.")


if __name__=="__main__":
    main()
