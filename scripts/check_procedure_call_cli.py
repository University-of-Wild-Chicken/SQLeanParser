#!/usr/bin/env python3
"""Resolve PostgreSQL CALL signatures and compare the observed procedure effects."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection

PROFILE = "sqlean-pg16-procedure-call-v0.1"


def registry(qualified, type_name, marker):
    return (f"CREATE PROCEDURE {qualified}({type_name}) LANGUAGE SQL BEGIN ATOMIC "
            f"INSERT INTO public.call_trace VALUES ({marker}); END")


def report(sql, path, status, tier="contract", params=None, output_names=()):
    options = ["--assurance", tier, "--schema", str(path)]
    if params:
        options += ["--param-types", params]
    result = invoke(options, stdin=sql)
    doc = json.loads(result.stdout)
    profile = "sqlean-pg16-drop-routine-v0.1" if sql.lstrip().upper().startswith("DROP ") else PROFILE
    if (doc["status"], doc["profile"], result.returncode) != (status, profile, EXIT_CODES[status]):
        raise AssertionError((sql, doc, result.stderr))
    if status in ("valid", "checked") and ([c["name"] for c in doc["outputColumns"]] != list(output_names) or "catalogUnchanged" in doc):
        raise AssertionError((sql, doc))
    return doc


def canonical(sql):
    result = invoke(["--postgres"], stdin=sql)
    if result.returncode:
        raise AssertionError((sql, result.stderr))
    return result.stdout.strip().rstrip(";")


def native(psql, sql, sqlstate=None):
    result = subprocess.run([*psql, "-XAtq", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose"],
                            input=sql, text=True, capture_output=True, timeout=30)
    if (sqlstate is None) != (result.returncode == 0) or (sqlstate and f"ERROR:  {sqlstate}:" not in result.stderr):
        raise AssertionError((sql, result.stdout, result.stderr, sqlstate))
    return result.stdout.strip()


CALL_MATRIX = """
SELECT t.oid, t.typcategory, t.typispreferred, t.typarray, a.typcategory, a.typispreferred,
       ARRAY(SELECT casttarget FROM pg_cast c WHERE castsource=t.oid AND castcontext='i'
             AND casttarget IN (16,20,21,23,25,700,701,1043,1700) ORDER BY casttarget)
FROM pg_type t JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid
WHERE t.oid IN (16,20,21,23,25,700,701,1043,1700)
ORDER BY t.oid
"""

# Definitions use separate transactions. Each procedure inserts its own
# index so PostgreSQL identifies exactly which candidate it selected.
RANKED = [
    ([("p1", "VARIADIC vals integer[]", "integer[]")], [
        ("vals=>ARRAY[1]", "42883"), ("VARIADIC vals=>ARRAY[1]", 0)]),
    ([("p1", "x integer,VARIADIC vals integer[]", "integer,integer[]")], [
        ("1,vals=>ARRAY[2]", "42883"), ("1,VARIADIC vals=>ARRAY[2]", 0),
        ("x=>1,VARIADIC vals=>ARRAY[2]", 0), ("vals=>ARRAY[2],VARIADIC x=>1", "42883"),
        ("x=>1,VARIADIC vals=>2", "42883")]),
    ([("p1", "x integer,y text", "integer,text"), ("p1", "x text,y integer", "text,integer")], [
        ("y=>'x',x=>1", 0), ("x=>'x',y=>1", 1), ("1,y=>'x'", 0), ("y=>'x',x=>NULL", "42725"),
        ("x=>1,missing=>2", "42883"), ("x=>TRUE,y=>1", "42883"), ("x=>1,x=>2", "42601")]),
    ([("p1", "x integer DEFAULT 0", "integer"), ("p1", "x text DEFAULT 'a'", "text")], [
        ("", "42725"), ("x=>1", 0), ("x=>'1'", 1), ("x=>NULL", 1), ("TRUE", "42883"), ("x=>TRUE", "42883")]),
    ([("p1", "x integer", "integer"), ("p1", "x integer,y text DEFAULT 'a'", "integer,text")], [
        ("x=>1", "42725"), ("1", "42725"), ("1,'a'", 1), ("x=>1,y=>'x'", 1), ("y=>'a'", "42883")]),
    ([("p1", "x integer", "integer"), ("p2", "x integer,y text DEFAULT 'a'", "integer,text")], [
        ("x=>1", 0), ("1", 0), ("1,'a'", 1), ("x=>1,y=>'x'", 1), ("y=>'a'", "42883")]),
    ([("p1", "x integer", "integer"), ("p2", "y integer", "integer")], [
        ("x=>1", 0), ("y=>1", 1), ("1", 0), ("x=>'a'", "22P02"), ("y=>'a'", "22P02"), ("z=>0", "42883")]),
    ([("p1", "x integer,y integer DEFAULT 3", "integer,integer"),
      ("p1", "y text,x integer DEFAULT 5", "text,integer")], [
        ("x=>1", 0), ("y=>2", "42883"), ("1", 0), ("y=>'x'", 1), ("x=>1,y=>2", 0), ("'2',x=>1", 1)]),
    ([("p1", "bigint")], [
        ("'1'", 0), ("'1.25'", "22P02"), ("'9223372036854775808'", "22003"),
        ("TRUE", "42883"), ("1::numeric", "42883"), ("1::smallint", 0), ("'1'::text", "42883"),
        ("ARRAY(SELECT 1)", "0A000"), ("EXISTS (SELECT 1)", "0A000"), ("1 IN (SELECT 1)", "0A000")]),
    ([("p1", "bigint"), ("p1", "numeric")], [
        ("1", "42725"), ("1::smallint", "42725"), ("NULL", "42725"), ("'3.25'", "42725")]),
    ([("p1", "integer"), ("p1", "double precision")], [
        ("1::smallint", 1), ("'42'", 1), ("NULL", 1), ("'3.125'", 1)]),
    ([("p1", "varchar"), ("p2", "text")], [
        ("NULL", 1), ("'hello'", 1), ("TRUE", "42883"), ("'xyz'::text", 1)]),
    ([("p1", "integer[]"), ("p1", "text[]")], [
        ("ARRAY[1,2]", 0), ("ARRAY['x']", 1), ("NULL", "42725"), ("'{1,2}'", "42725")]),
    ([("p1", "integer"), ("p1", "boolean")], [
        ("NULL", "42725"), ("'yes'", "42725"), ("TRUE", 1), ("VARIADIC TRUE", 1)]),
    ([("p1", "integer,integer"), ("p1", "integer,text")], [
        ("1,NULL", 1), ("1,'bad'", 1), ("'1','x'", 1), ("NULL,NULL", 1), ("1,TRUE", "42883")]),
    ([("p1", "integer,integer"), ("p1", "integer,boolean")], [
        ("1,NULL", 0), ("1,'bad'", "22P02"), ("'1','x'", "42725"), ("NULL,NULL", "42725"), ("1,TRUE", 1)]),
    ([("p1", "integer,text"), ("p1", "text,integer")], [
        ("NULL,NULL", "42725"), ("'1','x'", "42725"), ("'x',1", 1), ("1,'x'", 0)]),
    ([("p1", "VARIADIC integer[]"), ("p1", "text")], [
        ("NULL", 1), ("'1'", 1), ("1", 0), ("VARIADIC ARRAY[1]", 0), ("VARIADIC TRUE", "42883")]),
    ([("p1", "integer,VARIADIC integer[]"), ("p1", "VARIADIC integer[]")], [
        ("0,1", "42725"), ("0", 1), ("0,1,2", "42725"), ("0,VARIADIC ARRAY[1]", 0),
        ("VARIADIC ARRAY[2]", 1), ("0,TRUE", "42883")]),
    ([("p1", "VARIADIC integer[]"), ("p2", "integer")], [
        ("1", 0), ("NULL", 0), ("1,2", 0), ("VARIADIC ARRAY[8]", 0), ("'x'", "22P02"), ("'5'", 0)]),
    ([("p2", "VARIADIC integer[]"), ("p1", "integer")], [
        ("1", 1), ("NULL", 1), ("1,2", 0), ("VARIADIC ARRAY[8]", 0), ("'x'", "22P02"), ("'5'", 1)]),
]


def ranked_inputs():
    for options, calls in RANKED:
        definitions = [registry(ns + ".ranked_proc", types, i)
                       for i, (ns, types, *_) in enumerate(options)]
        signatures = [(item[0], item[-1]) for item in options]
        for args, expected in calls:
            yield definitions, "CALL ranked_proc(" + args + ")", expected, signatures


def ranked_controls(psql, path, tables):
    assert native(psql, CALL_MATRIX) == """16|B|t|1000|A|f|{}
20|N|f|1016|A|f|{700,701,1700}
21|N|f|1005|A|f|{20,23,700,701,1700}
23|N|f|1007|A|f|{20,700,701,1700}
25|S|t|1009|A|f|{1043}
700|N|f|1021|A|f|{701}
701|N|t|1022|A|f|{}
1043|S|f|1015|A|f|{25,1043}
1700|N|f|1231|A|f|{700,701,1700}"""
    for definitions, sql, expected, options in ranked_inputs():
        state = {"tables": tables, "routineRegistry": {"searchPath": ["p1", "p2", "public"],
                                                       "definitions": definitions}}
        path.write_text(json.dumps(state))
        prefix = "BEGIN;SET search_path=p1,p2,public;" + ";".join(definitions) + ";"
        printed = canonical(sql)
        assert canonical(printed) == printed, sql
        for text in (sql, printed):
            if isinstance(expected, str):
                native(psql, prefix + text + "; ROLLBACK;", expected)
                for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                    result = report(text, path, status, tier)
                    assert result["diagnostic"]["code"] == "postgresql." + expected, (text, result)
                continue
            assert native(psql, prefix + text + "; SELECT x FROM public.call_trace; ROLLBACK;") == str(expected)
            ns, types = options[expected]
            arguments = types.replace("VARIADIC ", "").upper().split(",")
            for tier, status in (("contract", "valid"), ("checked", "checked")):
                actual = report(text, path, status, tier)["resolvedProcedure"]
                assert actual == {"name": "ranked_proc", "schema": ns, "inputTypes": arguments}, (text, actual)
    # A type outside the ranked catalog cannot justify either a negative
    # or a positive choice through these additional coercion rules.
    for types, args, diagnostic, state in [
        (["date"], "TRUE", "call_coercion", "42883"),
        (["date"], "'2026-12-01'", "call_coercion", None),
        (["x integer", "x uuid"], "x=>42", "call_named_overload", None)]:
        definitions = [registry("p1.narrow", t, i) for i, t in enumerate(types)]
        path.write_text(json.dumps({"tables": tables, "routineRegistry": {
            "searchPath": ["p1", "public"], "definitions": definitions}}))
        source = "CALL narrow(" + args + ")"
        for text in (source, canonical(source)):
            result = report(text, path, "unsupported")
            assert result["diagnostic"]["code"] == diagnostic, (text, result)
            script = "BEGIN; SET search_path=p1,public;" + ";".join(definitions) + ";" + text
            observed = native(psql, script + ";SELECT x FROM public.call_trace;ROLLBACK;", state)
            if state is None:
                assert observed == "0", (text, observed)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    definitions = [registry("p1.act", "integer", 1), registry("p2.act", "integer", 2),
                   registry("p2.act", "text", 3), registry("p1.widen", "bigint", 4),
                   registry("p1.empty", "", 5), "CREATE FUNCTION p1.fun() RETURNS int LANGUAGE sql RETURN 1"]
    schema = {"tables": [{"schema": "public", "name": "call_trace", "columns": [{"name":"x", "type":"int"}]}],
              "routineRegistry": {"searchPath": ["p1", "p2", "public"], "definitions": definitions}}
    with connection(args) as psql, tempfile.TemporaryDirectory() as directory:
        assert int(native(psql, "SHOW server_version_num;")) // 10000 == 16
        native(psql, "CREATE SCHEMA p1; CREATE SCHEMA p2; CREATE TABLE public.call_trace (x integer NOT NULL);\n" +
               ";\n".join(definitions) + ";")
        path = Path(directory) / "routines.json"
        path.write_text(json.dumps(schema))
        positives = [("CALL act(1)", "p1", "INTEGER", 1), ("CALL p2.act(2)", "p2", "INTEGER", 2),
                     ("CALL act(CAST('hello' AS text))", "p2", "TEXT", 3),
                     ("CALL widen(5+2)", "p1", "BIGINT", 4), ("CALL widen(NULL)", "p1", "BIGINT", 4),
                     ("CALL empty()", "p1", None, 5)]
        prelude = "BEGIN; SET search_path=p1,p2,public;\n"
        finish = "\nSELECT x FROM public.call_trace; ROLLBACK;"
        for sql, namespace, typename, marker in positives:
            for spelling in (sql, canonical(sql)):
                for tier, status in (("contract","valid"),("checked","checked")):
                    resolved = report(spelling, path, status, tier)["resolvedProcedure"]
                    if resolved["schema"] != namespace or resolved["inputTypes"] != ([typename] if typename else []):
                        raise AssertionError((spelling, resolved))
                if native(psql, prelude + spelling + ";" + finish) != str(marker):
                    raise AssertionError((spelling, marker))
        bound = "CALL widen($1::integer)"
        for spelling in (bound, canonical(bound)):
            report(spelling, path, "valid", params="int")
            if native(psql, prelude + spelling + "\n\\bind 7\n\\g\n" + finish) != "4":
                raise AssertionError(("bound CALL selected the wrong body", spelling))
        for sql, status, state in [("CALL missing()", "invalid", "42883"), ("CALL fun()", "invalid", "42809"),
                                   ("CALL widen(TRUE)", "invalid", "42883"),
                                   ("CALL widen((SELECT 1))", "invalid", "0A000")]:
            for text in (sql, canonical(sql)):
                result = report(text, path, status)
                if sql.startswith("CALL widen"):
                    assert result["diagnostic"]["code"] == "postgresql." + state
                native(psql, prelude + text + ";", state)
        # PG chooses the text overload for this unknown string constant across schemas.
        for sql in ("CALL act('hello')", "CALL act(NULL)"):
            for text in (sql, canonical(sql)):
                target = report(text, path, "valid")["resolvedProcedure"]
                assert target == {"name": "act", "schema": "p2", "inputTypes": ["TEXT"]}, target
                assert native(psql, prelude + text + ";" + finish) == "3"
        assert native(psql, prelude + "CALL act('hello');" + finish) == "3"
        ranked_controls(psql, path, schema["tables"])
        path.write_text(json.dumps({"tables":[]}))
        # The registry above supplied p1.empty. The standalone stock session
        # has an empty public schema and does not search p1.
        missing = report("CALL empty()", path, "invalid")
        assert missing["diagnostic"]["code"] == "postgresql.42883" and missing["externalConditions"]
        assert missing["roleRoutineLookup"]["priorDiagnostic"]["code"] == "call_environment"
        native(psql, "SET search_path = public; CALL empty()", "42883")
        path.write_text(json.dumps({"tables":[], "routineRegistry":{"searchPath":["p1"], "definitions":[
            "CREATE PROCEDURE p1.outputs(OUT x int) LANGUAGE SQL AS 'SELECT 1'"]}}))
        report("CALL p1.outputs(NULL)", path, "valid", output_names=("x",))
        native(psql, "CREATE PROCEDURE p1.outputs(OUT x int) LANGUAGE SQL AS 'SELECT 1';")
        assert native(psql, "CALL p1.outputs(NULL);") == "1"
        state = schema["routineRegistry"]
        state["dropConditions"] = {"mayDropAll": True, "noDependents": True}
        path.write_text(json.dumps(schema))
        observed = """SELECT n.nspname||'.'||p.proname||'('||oidvectortypes(p.proargtypes)||')'
            FROM pg_proc p JOIN pg_namespace n ON n.oid = p.pronamespace WHERE n.nspname IN ('p1','p2')
            AND p.proname <> 'outputs' ORDER BY 1"""
        before = native(psql, observed).splitlines()
        drops = [("DROP PROCEDURE act(integer)", 0, "p1.act(integer)"), ("DROP ROUTINE p2.act(text) CASCADE", 2, "p2.act(text)"),
                 ("DROP FUNCTION p1.fun() RESTRICT", 5, "p1.fun()"), ("DROP ROUTINE IF EXISTS absent()", None, None)]
        for sql, idx, tag in drops:
            expected = {**state, "definitions":[d for i,d in enumerate(definitions) if i != idx]}
            for spelling in (sql, canonical(sql)):
                for tier, status in (("contract", "valid"), ("checked", "checked")):
                    doc = report(spelling, path, status, tier)
                    if doc["routineDropped"] != (idx is not None) or doc["outputRoutineRegistry"] != expected:
                        raise AssertionError((sql, expected, doc))
                after = native(psql, prelude + spelling + "; " + observed + "; ROLLBACK;").splitlines()
                if after != [s for s in before if s != tag]:
                    raise AssertionError((sql, tag, after))
        for sql, code in [("DROP FUNCTION IF EXISTS act(integer)", "42809"), ("DROP PROCEDURE p1.fun()", "42809"),
                          ("DROP PROCEDURE act(bigint)", "42883")]:
            report(sql, path, "invalid")
            native(psql, prelude + sql + ";", code)
        native(psql, "CREATE VIEW public.refers_to_routine AS SELECT p1.fun()")
        state["dropConditions"]["noDependents"] = False
        path.write_text(json.dumps(schema))
        report("DROP FUNCTION p1.fun()", path, "unsupported")
        native(psql, prelude + "DROP FUNCTION p1.fun();", "2BP01")
        report("DROP FUNCTION p1.fun() CASCADE", path, "unsupported")
        native(psql, prelude + "DROP FUNCTION p1.fun() CASCADE; ROLLBACK;")
        # Audit every pinned row against the declared typed syntax boundaries.
        rows = [json.loads(s) for s in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
        totals = {"CallStmt": [0, 0], "RemoveFuncStmt": [0, 0]}
        for row in rows:
            family = row["grammar_family"]
            if family not in totals:
                continue
            sql = row["sql"]
            assert sql == row["raw_sql"]
            assert invoke(["--assurance", "syntax"], stdin=sql).returncode == 0, sql
            assert invoke(["--assurance", "syntax"], stdin=canonical(sql)).returncode == 0, sql
            totals[family][int(family == "CallStmt" and "=>" in sql)] += 1
        assert totals == {"CallStmt": [38, 7], "RemoveFuncStmt": [50, 0]}
    print(f"Matched {sum(len(calls) for _, calls in RANKED)} paired PostgreSQL overload controls.")
    print("Passed all 95 unchanged CALL/DROP registry sources and canonical spellings, including 7 named CALLs, 7 native original/canonical signature and effect pairs including "
          "protocol binding, 4 CALL SQLSTATE comparisons, 4 original/canonical routine-drop inventories, 4 DROP SQLSTATE comparisons, unknown input selection, dependency boundaries and an OUT result.")


if __name__ == "__main__":
    main()
