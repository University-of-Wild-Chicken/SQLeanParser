#!/usr/bin/env python3
"""Recheck evaluated command strings at PL/pgSQL entry against PostgreSQL 16."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_plpgsql_query_cli import function
from check_postgresql_cli import connection, sql_literal
from check_postgresql_grammar_cli import require, strict_json
from check_procedure_call_cli import canonical, native


def snapshot(values):
    return {"tables": [], "routineInvocationArguments": values}


def cases():
    ret = function("src text, n int", "SETOF int", "BEGIN RETURN QUERY EXECUTE src USING n; END")
    for raw, expected, code, state in [
        ("SELECT $1 + $1", "14", None, None),
        ("SELECT $1; SELECT 19", "7\n19", None, None),
        ("SELECT (", "", "postgresql.42601", "42601"),
        ("SELECT missing", "", "column_binding", "42703"),
        ("SELECT $2", "", "parameter_binding", "42P02"),
        ("SELECT true", "", "plpgsql_dynamic_result", "42804"),
        (None, "", "postgresql.22004", "22004"),
    ]:
        arg = "NULL" if raw is None else sql_literal(raw)
        yield ret, snapshot([raw, 7]), f"SELECT * FROM f({arg},7)", expected, code, state
    one = function("text, int", "int", "DECLARE v int; BEGIN EXECUTE $1 INTO v USING $2; RETURN v; END")
    yield one, snapshot(["SELECT $1", 13]), "SELECT f('SELECT $1',13)", "13", None, None
    fmt = function("x int, y text", "int", """
      DECLARE v int;
      BEGIN EXECUTE pg_catalog.format('SELECT %s + 3 /* %% %s */', x, y) INTO v; RETURN v; END""")
    yield fmt, snapshot([-7, None]), "SELECT f(-7,NULL)", "-4", None, None
    yield fmt, snapshot([11, "x"]), "SELECT f(11,'x')", "14", None, None
    for target in ("EXECUTE q INTO STRICT v;", "FOR v IN EXECUTE q LOOP RETURN v; END LOOP;",
                   "OPEN c FOR EXECUTE q; FETCH c INTO v; CLOSE c;"):
        body = ("DECLARE v int; c refcursor; q text := 'SELECT ('; BEGIN q := 'SELECT 8'; "
                "q := 'SELECT 6'; " + target + " RETURN v; END")
        yield function("", "int", body), {"tables": []}, "SELECT f()", "6", None, None
    use = "DECLARE c refcursor; v int; BEGIN OPEN c FOR EXECUTE src USING n; FETCH c INTO v; CLOSE c; RETURN v; END"
    yield function("src text,n int", "int", use), snapshot(["SELECT $1+2", 7]), "SELECT f('SELECT $1+2',7)", "9", None, None
    for suffix, value, code, state in [("17", "17", None, None), ("(", "", "postgresql.42601", "42601"),
                                      (None, "", "postgresql.22004", "22004")]:
        src = function("s text", "SETOF int", "BEGIN RETURN QUERY EXECUTE 'SELECT ' || s; END")
        arg = "NULL" if suffix is None else sql_literal(suffix)
        yield src, snapshot([suffix]), f"SELECT * FROM f({arg})", value, code, state
    proc = "CREATE PROCEDURE p(q text) LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; END $$"
    yield proc, snapshot(["SELECT 8"]), "CALL p('SELECT 8')", "", None, None
    yield proc, snapshot([None]), "CALL p(NULL)", "", "postgresql.22004", "22004"
    for assignment, code, state in [("q := 'SELECT 6';", None, None),
                                    ("q := 'SELECT (';", "postgresql.42601", "42601"),
                                    ("q := NULL;", "postgresql.22004", "22004")]:
        block = "DO $$ DECLARE v int; q text; BEGIN " + assignment + " EXECUTE q INTO v; ASSERT v=6; END $$"
        yield block, {"tables": []}, "", "", code, state

    for value in ("plain", "O'Brien", "a\\b", "a'b\\c", "λ", "", None):
        sql = function("v text", "SETOF text", "BEGIN RETURN QUERY EXECUTE format('SELECT %L::text',v); END")
        arg = sql_literal(value) if value is not None else "NULL"
        yield sql, snapshot([value]), f"SELECT * FROM f({arg})", value or "", None, None
    for name in ("ordinary", "select", "a b", 'x"y', "_name", "Mixed", "λ", "current_user", "int", None):
        sql = function("n text", "SETOF int", "BEGIN RETURN QUERY EXECUTE format('SELECT 7 AS %I',n); END")
        if name is None:
            yield sql, snapshot([None]), "SELECT * FROM f(NULL)", "", "postgresql.22004", "22004"
        else:
            yield sql, snapshot([name]), f"SELECT * FROM f({sql_literal(name)})", "7", None, None
    args = "x int,y int,n text"
    for fmt, out in (("SELECT %2$s - %1$s + %s AS %I", "11"),
                     ("SELECT %1$L::int + %2$s AS %3$I", "10"),
                     ("SELECT %2$s - %1$s AS %3$I /* %% */", "4"),
                     ("SELECT %2$s + %2$s + %1$s", "17")):
        src = function(args, "SETOF int", "BEGIN RETURN QUERY EXECUTE format('" + fmt + "',x,y,n); END")
        yield src, snapshot([3,7,"group"]), "SELECT * FROM f(3,7,'group')", out, None, None
    for fmt in ("SELECT %s + %s", "SELECT %2$L", "SELECT %0$s", "SELECT %"):
        src = function("n int", "SETOF int", "BEGIN RETURN QUERY EXECUTE format('" + fmt + "',n); END")
        yield src, snapshot([3]), "SELECT * FROM f(3)", "", "postgresql.22023", "22023"
    one = function("src text", "SETOF int", "BEGIN RETURN QUERY EXECUTE format('SELECT %I',src); END")
    yield one, snapshot(["SELECT 2"]), "SELECT * FROM f('SELECT 2')", "", "column_binding", "42703"
    repeated = function("src text", "SETOF int", "BEGIN RETURN QUERY EXECUTE format('SELECT %s%s',src); END")
    yield repeated, snapshot(["SELECT 2"]), "SELECT * FROM f('SELECT 2')", "", "postgresql.22023", "22023"


    for fmt, result in [
        ("%3s", "3"), ("%-3s", "3"), ("%--3s", "3"), ("%0s", "3"),
        ("%*s", "4"), ("%1$*s", "3"), ("%*2$s", "5"), ("%1$*2$s + %s", "7"),
        ("%2$*1$s + %s", "9"), ("%-*1$s + %s", "9"), ("%03s", "3"),
        ("%2$-04s + %s", "9"), ("%2$--*1$L::int + %s", "9"),
        ("7 AS %8I", "7"), ("7 AS %-*1$I", "7"),
    ]:
        sql = function("x int, y int, z int", "SETOF int",
                       "BEGIN RETURN QUERY EXECUTE format('SELECT " + fmt + "',x,y,z); END")
        yield sql, snapshot([3,4,5]), "SELECT * FROM f(3,4,5)", result, None, None
    for width in (None, "4", "-4", "+4", " 4 ", "1_2", "0", "invalid", "2147483648"):
        sql = function("w text, v text", "SETOF text",
                       "BEGIN RETURN QUERY EXECUTE format('SELECT %*L::text',w,v); END")
        state = {"invalid": "22P02", "2147483648": "22003"}.get(width)
        arg = "NULL" if width is None else sql_literal(width)
        yield (sql, snapshot([width,"λ"]), f"SELECT * FROM f({arg},'λ')", "" if state else "λ",
               "postgresql." + state if state else None, state)
    for fmt in ("%*0$s","%*2s","%1$%","%-0$s","%2147483648s","%2147483648$s",
                "%100$s","%.*s","%Q","%2$*","%3","%1$","%*q","% +s","%*2$s"):
        sql = function("v int", "SETOF int",
                       "BEGIN RETURN QUERY EXECUTE format('SELECT " + fmt + "',v); END")
        state = "22003" if "2147483648" in fmt else "22023"
        yield sql, snapshot([3]), "SELECT * FROM f(3)", "", "postgresql." + state, state
    for fmt, state in [("%8I","42703"), ("%*s","22P02")]:
        sql = function("src text", "SETOF int",
                       "BEGIN RETURN QUERY EXECUTE format('SELECT " + fmt + "',src); END")
        code = "column_binding" if state == "42703" else "postgresql." + state
        yield sql, snapshot(["SELECT 2"]), "SELECT * FROM f('SELECT 2')", "", code, state


def guards():
    sql = function("src text, n int", "SETOF int", "BEGIN RETURN QUERY EXECUTE src USING n; END")
    for args in (None, "SELECT 1", [], ["SELECT 1"], [True, 2], ["SELECT 1", True],
                 ["SELECT 1", 1, 2], ["SELECT 1", 2**31], ["a\0b", 0], [" " * 4097, 0]):
        yield sql, snapshot(args)
    for extra in ({"routineInvocationNulls": [True, False]}, {"plpgsqlCommandText": "SELECT 6"},
                  {"routineInvocationNulls": [False]}, {"routineInvocationNulls": [None, False]}):
        yield sql, snapshot(["SELECT $1", 7]) | extra
    repeat = function("src text", "SETOF int", "BEGIN RETURN QUERY EXECUTE format('SELECT %1$s%1$s',src); END")
    yield repeat, snapshot(["a" * 2049])
    for fmt in ("%4097s", "%2147483647s", "%1$4090s%1$4090s"):
        sql = function("src text", "SETOF int",
                       "BEGIN RETURN QUERY EXECUTE format('SELECT " + fmt + "',src); END")
        yield sql, snapshot(["2"])
    for body in ("DECLARE src text := 'SELECT 9'; BEGIN RETURN QUERY EXECUTE src; END",
                 "BEGIN src := 'SELECT 9'; RETURN QUERY EXECUTE src; END",
                 "BEGIN RETURN QUERY EXECUTE format('SELECT %s',found); END"):
        yield function("src text", "SETOF int", body), snapshot(["SELECT 2"])


def check(path, sql, context, code, guard=False):
    path.write_text(json.dumps(context))
    for tier in ("contract", "checked"):
        result = invoke(["--assurance", tier, "--schema", str(path)], stdin=sql)
        row = strict_json(result.stdout)
        status = ("valid" if tier == "contract" else "checked") if code is None else (
            "invalid" if tier == "contract" else "rejected")
        if guard:
            status = "unsupported"
        tag = "invocation" if context.get("routineInvocationArguments") else "locals"
        require((result.returncode, row["status"], row.get("diagnostic", {}).get("code")) ==
                (EXIT_CODES[status], status, code), (sql, context, code, row))
        require(row.get("dynamicCommandBinding") == (None if guard else tag), (sql, row))
        if code in ("postgresql.22004", "postgresql.22023", "postgresql.22003", "postgresql.22P02") and "format(" in sql.lower():
            require(row.get("failurePhase") == "format", (sql, row))
        if not guard:
            require(row["externalConditions"], (sql, row))
        if tier == "contract" and not sql.lstrip().upper().startswith("DO "):
            typed = invoke(["--postgres-typed", "--schema", str(path)], stdin=sql)
            stmt, = strict_json(typed.stdout)["statements"]
            require(stmt["static"]["bodyAssurance"] == {k:v for k,v in row.items() if k != "creationAssurance"},
                    (stmt["static"], row))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as folder:
        require(native(pg, "SHOW server_version_num") == "160015", "expected PostgreSQL 16.15")
        path = Path(folder) / "call.json"
        for sql, context, call, expected, code, state in cases():
            for spelling in (sql, canonical(sql)):
                check(path, spelling, context, code)
                value = native(pg, "BEGIN;" + spelling + ";" + call + ";ROLLBACK;", state)
                require(value == expected, (sql, call, value, expected))
        for sql, context in guards():
            for spelling in (sql, canonical(sql)):
                check(path, spelling, context, "plpgsql_dynamic_sql", True)
    print(f"Checked {len(list(cases()))} dynamic calls and {len(list(guards()))} guards in both spellings.")


if __name__ == "__main__":
    main()
