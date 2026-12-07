#!/usr/bin/env python3
"""Check SQL and PL/pgSQL function reference binding against PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_plpgsql_body_corpus import SOURCE, statements
from check_postgresql_cli import connection


def registered(sql):
    return re.sub(r"(?i)(function\s+)(?=\w+\s*\()", r"\1public.", sql, count=1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    controls = 0
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as directory:
        path = Path(directory) / "registry.json"
        originals = {i: sql for i, _, sql in statements(SOURCE.read_text())}
        sql_recurse = "create function sql_recurse(float8) returns float8 as\n$$ select recurse($1) limit 1; $$ language sql;"
        assert sql_recurse in SOURCE.read_text()

        def compare(sql, dependencies, invocation, value, setup="", error=None):
            nonlocal controls
            path.write_text(json.dumps({"tables": [], "routineRegistry":
                {"searchPath": ["pg_catalog", "public"], "definitions": dependencies}}))
            for source in (sql, canonical(sql)):
                for tier,status in (("contract","invalid" if error else "valid"),("checked","rejected" if error else "checked")):
                    proc = invoke(["--assurance",tier,"--schema",str(path)], stdin=source)
                    out = json.loads(proc.stdout)
                    assert (proc.returncode,out["status"]) == (EXIT_CODES[status],status), (sql,tier,out)
                pre = "BEGIN;" + setup + source.rstrip().rstrip(";") + ";"
                if error:
                    assert out["diagnostic"]["code"] == "postgresql." + error, out
                    native(pg, pre + invocation, error)
                else:
                    assert native(pg, pre + invocation + ";ROLLBACK") == value, (sql, invocation, value)
                controls += 1

        for inner, outer, wrapper in [(832,833,834),(840,841,842)]:
            dep = registered(originals[inner])
            compare(originals[outer], [dep], "SELECT outer_func(10)", "20", setup=dep)
            middle = registered(originals[outer])
            compare(originals[wrapper], [middle,dep], "SELECT outer_outer_func(20)", "40", setup=dep+middle)
        compare(originals[658], [registered(originals[655])], "SELECT stacked_diagnostics_test()", "", setup=originals[655])
        compare(originals[656], [registered(originals[654])], "SELECT stacked_diagnostics_test()", "", setup=originals[654])
        # Validate each side separately, then execute the unchanged mutually recursive pair.
        pair = [registered(originals[709]), registered(sql_recurse)]
        compare(originals[709], pair, sql_recurse+" SELECT recurse(10)", "0")
        compare(sql_recurse, pair, "SELECT sql_recurse(10)", "0", setup=originals[709])
        helper = "CREATE FUNCTION public.dest(n integer) RETURNS integer LANGUAGE SQL RETURN n+2;"
        other = "CREATE FUNCTION public.dest(n bigint) RETURNS bigint LANGUAGE SQL RETURN n+100;"
        for body in ["LANGUAGE SQL RETURN dest($1)", "LANGUAGE SQL BEGIN ATOMIC RETURN dest(n); END",
                     "LANGUAGE SQL AS 'SELECT dest($1)'", "LANGUAGE plpgsql AS 'BEGIN RETURN dest(n); END'"]:
            compare("CREATE FUNCTION caller(n int) RETURNS int "+body, [helper,other],
                    "SELECT caller(5)", "7", setup=helper+other)
        compare("CREATE FUNCTION caller(n int) RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN dest(dest(n)); END'",
                [helper,other], "SELECT caller(4)", "8", setup=helper+other)
        first = helper.replace("public.", "earlier.").replace("n+2", "n+10")
        # Fully qualified references select exactly the named schema.
        compare("CREATE FUNCTION caller(n int) RETURNS int LANGUAGE SQL RETURN earlier.dest(n)",
                [helper,first], "SELECT caller(5)", "15", setup="CREATE SCHEMA earlier;"+helper+first)
        proc = "CREATE PROCEDURE public.proc(n int) LANGUAGE SQL BEGIN ATOMIC END;"
        compare("CREATE PROCEDURE caller(n int) LANGUAGE SQL AS 'CALL proc(n); CALL proc($1)'", [proc],
                "CALL caller(4)", "", setup=proc)
        compare("CREATE PROCEDURE caller(n int) LANGUAGE SQL BEGIN ATOMIC CALL proc(n); END", [proc],
                "", None, setup=proc, error="0A000")
        compare("CREATE PROCEDURE caller(n int) LANGUAGE SQL AS 'CALL missing(n)'", [],
                "", None, error="42883")
        output_proc = "CREATE PROCEDURE public.outproc(INOUT x int) LANGUAGE SQL AS 'SELECT x+1';"
        compare("CREATE PROCEDURE caller(n int) LANGUAGE SQL AS 'CALL outproc(n)'", [output_proc],
                "", None, setup=output_proc, error="0A000")
        for language in ["LANGUAGE SQL RETURN proc(n)", "LANGUAGE plpgsql AS 'BEGIN RETURN proc(n); END'"]:
            compare("CREATE FUNCTION wrong(n int) RETURNS int "+language, [proc],
                    "SELECT wrong(1)", None, setup=proc, error="42809")
    print(f"Checked {controls} source/canonical SQL and PL/pgSQL function bindings, including the upstream "
          "mutually recursive pair, nested calls, overload identity, void PERFORM, handled errors and wrong-kind diagnoses.")


if __name__ == "__main__":
    main()
