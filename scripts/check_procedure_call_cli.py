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
                                   ("CALL widen(TRUE)", "unsupported", "42883"),
                                   ("CALL widen((SELECT 1))", "unsupported", "0A000")]:
            report(sql, path, status)
            native(psql, prelude + sql + ";", state)
        # PG chooses the text overload for this unknown string constant across schemas.
        report("CALL act('hello')", path, "unsupported")
        assert native(psql, prelude + "CALL act('hello');" + finish) == "3"
        path.write_text(json.dumps({"tables":[]}))
        report("CALL empty()", path, "unsupported")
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
    print("Passed all 95 unchanged CALL/DROP registry sources and canonical spellings, including 7 named CALLs, 7 native original/canonical signature and effect pairs including "
          "protocol binding, 4 CALL SQLSTATE comparisons, 4 original/canonical routine-drop inventories, 4 DROP SQLSTATE comparisons, and unknown-overload and dependency boundaries and an OUT result.")


if __name__ == "__main__":
    main()
