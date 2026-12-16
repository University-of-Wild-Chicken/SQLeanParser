#!/usr/bin/env python3
"""Compare typed routine clauses, embedded body errors, and planner attributes with PostgreSQL."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_language_routines_cli import ROW, SEARCH, SETUP, snapshot
from check_postgresql_cli import connection, sql_literal


def check(path, source, status, code=None):
    run = invoke(["--assurance", "contract", "--schema", str(path)], stdin=source)
    doc = json.loads(run.stdout)
    assert (doc["status"], run.returncode) == (status, EXIT_CODES[status]), (source, doc)
    if code:
        assert doc["diagnostic"]["code"] == "postgresql." + code, (source, doc)
    return doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as temp:
        version = int(native(pg, "SHOW server_version_num"))
        assert version // 10000 == 16
        native(pg, SETUP)
        pre, state = snapshot(pg, "sqlean_test")
        path = Path(temp) / "schema.json"
        # The C window callback is invoked only through a window function of
        # its actual signature. Pull its link name and int8 OID from pg_catalog.
        sym = native(pg, "SELECT prosrc FROM pg_proc WHERE oid='pg_catalog.row_number()'::regprocedure")
        state["internalSymbols"].append(sym)
        assert any(t["schema"] == "pg_catalog" and t["name"] == "int8" and t["oid"] == 20
                   for t in state["types"])
        state["closedRoutines"] += ["opt_fn", "win", "opt_p"]
        state["transformTypeIds"] = [[25, 25], [23, 23], [1007, 1007]]
        state["transforms"] = []
        state["closedTransforms"] = True
        path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
        windows = "CREATE FUNCTION win() RETURNS bigint WINDOW LANGUAGE internal AS " + sql_literal(sym)
        successes = [
            ("CREATE FUNCTION opt_fn(x int) RETURNS int LANGUAGE sql SECURITY DEFINER PARALLEL SAFE COST 7 RETURN x",
             "SELECT opt_fn(37)", "37"),
            ("CREATE FUNCTION opt_fn() RETURNS SETOF int LANGUAGE sql ROWS 8 NOT LEAKPROOF AS 'VALUES (1),(2)'",
             "SELECT array_agg(x ORDER BY x) FROM opt_fn() x", "{1,2}"),
            ("CREATE FUNCTION opt_fn() RETURNS int EXTERNAL SECURITY INVOKER AS 'BEGIN RETURN 9; END' LANGUAGE plpgsql",
             "SELECT opt_fn()", "9"),
            (windows, "SELECT array_agg(x ORDER BY x) FROM (SELECT win() OVER (ORDER BY i) x FROM generate_series(1,3) i) w", "{1,2,3}"),
        ]
        refusals = [
            ("CREATE FUNCTION opt_fn() RETURNS int LANGUAGE sql LANGUAGE sql AS 'SELECT 1'", "42601"),
            ("CREATE FUNCTION opt_fn() RETURNS int AS 'SELECT 1' AS 'SELECT 2' LANGUAGE sql", "42601"),
            ("CREATE FUNCTION opt_fn() RETURNS int LANGUAGE sql AS 'SELECT 1' RETURN 2", "42P13"),
            ("CREATE FUNCTION opt_fn() RETURNS int LANGUAGE plpgsql RETURN 2", "42P13"),
            ("CREATE FUNCTION opt_fn() RETURNS int LANGUAGE sql AS 'SELECT (1 + )'", "42601"),
            ("CREATE FUNCTION opt_fn() RETURNS int LANGUAGE plpgsql AS 'bogus'", "42601"),
            ("CREATE FUNCTION opt_fn() RETURNS int LANGUAGE sql AS 'SELECT 1' ROWS 5", "22023"),
            ("CREATE FUNCTION opt_fn() RETURNS int LANGUAGE sql AS 'SELECT 1' COST -1", "22023"),
            ("CREATE FUNCTION opt_fn() RETURNS int LANGUAGE sql PARALLEL bogus RETURN 1", "42601"),
            ("CREATE FUNCTION opt_fn() RETURNS int LANGUAGE sql SECURITY INVOKER SECURITY DEFINER RETURN 1", "42601"),
            ("CREATE PROCEDURE opt_p() WINDOW LANGUAGE internal AS 'pg_advisory_unlock_all'", "42P13"),
            ("CREATE FUNCTION opt_fn() RETURNS int WINDOW WINDOW LANGUAGE internal AS 'int4abs'", "42601"),
            ("CREATE FUNCTION opt_fn() RETURNS int TRANSFORM FOR TYPE text LANGUAGE sql AS 'SELECT 1'", "42704"),
            ("CREATE FUNCTION opt_fn() RETURNS int TRANSFORM FOR TYPE SETOF int LANGUAGE sql AS 'SELECT 1'", "42704"),
            ("CREATE FUNCTION opt_fn() RETURNS int TRANSFORM FOR TYPE SETOF int ARRAY[1] LANGUAGE sql AS 'SELECT 1'", "42704"),
        ]
        for source, invocation, answer in successes:
            for sql in (source, canonical(source)):
                doc = check(path, sql, "valid")
                name = "win" if source == windows else "opt_fn"
                observed = json.loads(native(pg, "BEGIN;" + pre + sql.rstrip(";") + ";" + ROW + sql_literal(name) + ";ROLLBACK"))
                assert native(pg, "BEGIN;" + pre + sql.rstrip(";") + ";" + invocation + ";ROLLBACK") == answer
                if name == "win":
                    assert observed == doc["outputRoutine"] and observed["kind"] == "w"
                else:
                    assert doc["securityDefiner"] == observed["securityDefiner"]
                    assert doc["parallelSafety"][0] == observed["parallelSafety"]
                    assert (doc["plannerCost"], doc["plannerRows"]) == (observed["cost"], observed["rows"])
        for source, code in refusals:
            for sql in (source, canonical(source)):
                check(path, sql, "invalid", code)
                native(pg, "BEGIN;" + pre + sql, code)
        # The transaction restriction applies at CALL. PostgreSQL accepts the
        # same signature and compiles the same PL body at definition time.
        for mode, error in [("DEFINER", "2D000"), ("INVOKER", None)]:
            sql = f"CREATE PROCEDURE opt_p() SECURITY {mode} LANGUAGE plpgsql AS 'BEGIN COMMIT; END'"
            for statement in (sql, canonical(sql)):
                created = check(path, statement, "valid")
                assert created["stage"] == "plpgsql-creation" and created["outputRoutine"]["kind"] == "p"
                body = created["bodyAssurance"]
                assert body["status"] == ("invalid" if error else "valid"), body
                if error:
                    assert body["diagnostic"]["code"] == "postgresql." + error, body
                native(pg, "SET search_path=lang_fixture,pg_catalog;" + statement)
                native(pg, "CALL lang_fixture.opt_p()", error)
                native(pg, "DROP PROCEDURE lang_fixture.opt_p()")
        state["checkFunctionBodies"] = False
        path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
        for sql, code in refusals[4:6]:
            for statement in (sql, canonical(sql)):
                cert = check(path, statement, "valid")
                start = "BEGIN;" + SEARCH + "SET LOCAL check_function_bodies=off;" + statement.rstrip(";") + ";"
                stored = json.loads(native(pg, start + ROW + "'opt_fn';ROLLBACK"))
                assert stored == cert["outputRoutine"], (statement, stored, cert)
                native(pg, start + "SELECT opt_fn();ROLLBACK", code)
        for prop in ["SET enable_seqscan TO off", "SET work_mem FROM CURRENT", "RESET ALL",
                     "SUPPORT pg_catalog.window_row_number_support", "TRANSFORM FOR TYPE text, FOR TYPE int"]:
            sql = "CREATE FUNCTION opt_fn() RETURNS int " + prop + " LANGUAGE sql AS 'SELECT 1'"
            assert canonical(canonical(sql)) == canonical(sql), sql
        count = 2 * (len(successes) + len(refusals) + 2)
        print(f"PASS: {count} routine option, window, embedded validation and invocation comparisons, deferred bodies and option round trips on PostgreSQL {version}")


if __name__ == "__main__":
    main()
