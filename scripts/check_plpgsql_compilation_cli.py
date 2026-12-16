#!/usr/bin/env python3
"""Compare source-bound PL/pgSQL compilation with CREATE in a disposable cluster."""
import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_language_routines_cli import EXIT_CODES, ROW, SETUP, invoke, native, render, report, snapshot
from check_postgresql_cli import ROOT, connection


# In particular, absent_relation and deferred dynamic SQL are legal at
# creation. These procedures are never invoked by the comparison.
ACCEPT = (
    "DECLARE a int := 0; BEGIN FOR i IN 1..3 LOOP a := a+i; END LOOP; END",
    "DECLARE x int; BEGIN FOREACH x IN ARRAY ARRAY[1,2] LOOP EXIT WHEN x>1; END LOOP; END",
    "DECLARE r record; BEGIN SELECT * INTO r FROM absent_relation; END",
    "DECLARE x int; BEGIN EXECUTE 'SELECT $1' INTO x USING 1; END",
    "DECLARE x int := 1; BEGIN DECLARE y int := x; x int := 2; BEGIN x := y; END; x := 3; END",
    "DECLARE c cursor(a int,b int) FOR SELECT a+b; BEGIN OPEN c(b := 2,a := 1); CLOSE c; END",
    "DECLARE c cursor FOR SELECT 1; x int; BEGIN OPEN c; FETCH RELATIVE (-1) FROM c INTO x; END",
    "DECLARE c refcursor; BEGIN FOR c IN 1..2 LOOP NULL; END LOOP; OPEN c FOR SELECT 1; END",
    "BEGIN RAISE NOTICE 'r %', 4 USING detail = 'extra'; END",
    "BEGIN RAISE EXCEPTION 'stop'; EXCEPTION WHEN division_by_zero THEN NULL; WHEN OTHERS THEN END",
    "BEGIN EXCEPTION WHEN invalid_parameter_value THEN END",
    "DECLARE sqlstate int; BEGIN FOR sqlstate IN 1..2 LOOP sqlstate := 3; END LOOP; END",
    'BEGIN FOR "sqlstate" IN 1..2 LOOP "sqlstate" := 3; END LOOP; END',
    "DECLARE i record; BEGIN FOR i IN 1..2 LOOP i.a := 1; END LOOP; END",
    "DECLARE c refcursor; a ALIAS FOR c; BEGIN OPEN a FOR SELECT 1; CLOSE c; END",
    "DECLARE x numeric(1000,1000); y varchar(10485760); BEGIN NULL; END",
    "DECLARE x int := 0; BEGIN CASE x WHEN 0 THEN NULL; ELSE RETURN; END CASE; END",
)
REJECT = (
    ("DECLARE a int; a int; BEGIN NULL; END", "42601"),
    ("DECLARE x constant int; BEGIN x := 1; END", "22005"),
    ("DECLARE x int NOT NULL; BEGIN NULL; END", "22004"),
    ("DECLARE sqlstate text; BEGIN NULL; EXCEPTION WHEN OTHERS THEN sqlstate := 'bad'; END", "22005"),
    (
        "DECLARE sqlerrm text; BEGIN NULL; EXCEPTION WHEN OTHERS THEN GET STACKED DIAGNOSTICS sqlerrm = message_text; END",
        "22005",
    ),
    ("DECLARE r pg_class; BEGIN GET DIAGNOSTICS r = ROW_COUNT; END", "42601"),
    ("DECLARE r record; r missing_type; BEGIN NULL; END", "42601"),
    ("DECLARE x int; x missing_table%ROWTYPE; BEGIN NULL; END", "42601"),
    ("DECLARE x numeric(0); BEGIN NULL; END", "22023"),
    ("DECLARE x numeric(1001); BEGIN NULL; END", "22023"),
    ("DECLARE x numeric(10,-1100); BEGIN NULL; END", "22023"),
    ("DECLARE x varchar(0); BEGIN NULL; END", "22023"),
    ("DECLARE x int; BEGIN FETCH NEXT FROM x INTO x; END", "42804"),
    ("DECLARE x int; BEGIN CLOSE x; END", "42804"),
    ("DECLARE x int; BEGIN OPEN x FOR SELECT 1; END", "42804"),
    ("DECLARE x int; BEGIN MOVE NEXT FROM x; END", "42804"),
    ("DECLARE c refcursor; BEGIN FOR c IN 1..2 LOOP OPEN c FOR SELECT 1; END LOOP; END", "42804"),
    ("DECLARE x constant int; BEGIN SELECT 1 INTO STRICT x; END", "22005"),
    ("DECLARE x constant int; BEGIN x.a := 1; END", "42601"),
    ("DECLARE x record; y int; BEGIN EXECUTE 'SELECT 1,2' INTO y,x; END", "42601"),
    ("BEGIN RETURN NEXT; END", "42804"),
    ("DECLARE x int; BEGIN DECLARE y int; y int; BEGIN NULL; END; END", "42601"),
    ("DECLARE x int; BEGIN GET DIAGNOSTICS x = returned_sqlstate; END", "42601"),
    ("DECLARE x int; c refcursor; BEGIN FETCH FORWARD ALL FROM c INTO x; END", "0A000"),
    ("BEGIN NULL; EXCEPTION WHEN absent_condition THEN NULL; END", "42704"),
    ("BEGIN NULL; EXCEPTION WHEN SQLSTATE 'abcde' THEN NULL; END", "42601"),
    ("DECLARE x missing_type; BEGIN NULL; END", "42704"),
    ("DECLARE x absent_relation%ROWTYPE; BEGIN NULL; END", "42P01"),
    ("DECLARE c cursor(a int,b int) FOR SELECT a+b; BEGIN OPEN c(b := 1,2); END", "42601"),
    ("DECLARE c refcursor; BEGIN OPEN c; END", "42601"),
    ("BEGIN IF false THEN RAISE NOTICE '%'; END IF; END", "42601"),
    ("BEGIN RETURN 1; END", "42804"),
)
COMPOSITE = (
    ("r record", "BEGIN GET DIAGNOSTICS r = ROW_COUNT; END"),
    ("r record", "DECLARE x int; BEGIN SELECT 1,2 INTO r,x; END"),
    ("r pg_class", "BEGIN GET DIAGNOSTICS r = ROW_COUNT; END"),
    ("r pg_class", "DECLARE x int; BEGIN SELECT 1,2 INTO $1,x; END"),
)


def compilation_matrix():
    """Cross variable bindings with assignment contexts, loop scopes and return modes."""
    cases = []

    def add(declarations, stmt, returns="void", args=""):
        decl = f"DECLARE {declarations.strip()} " if declarations else ""
        cases.append(
            f"CREATE FUNCTION compiler_probe({args}) RETURNS {returns} LANGUAGE plpgsql "
            f"AS $$ {decl}BEGIN {stmt} END $$"
        )

    for decl in [
        "x int;",
        "x constant int;",
        "x record;",
        "x refcursor;",
        "x int[];",
        "x text;",
        "x record NOT NULL := NULL;",
        "x cursor for select 1;",
    ]:
        for stmt in [
            "x := 1;",
            "x.a := 1;",
            "x[1] := 1;",
            "x.a[1] := 1;",
            "SELECT 1 INTO x;",
            "SELECT 1 INTO x.a;",
            "SELECT 1,2 INTO x, x;",
            "FOREACH x IN ARRAY ARRAY[1] LOOP NULL; END LOOP;",
            "FOR x IN SELECT 1 LOOP NULL; END LOOP;",
            "FOR x IN EXECUTE 'SELECT 1' LOOP NULL; END LOOP;",
            "GET DIAGNOSTICS x = ROW_COUNT;",
            "OPEN x;",
            "OPEN x FOR SELECT 1;",
            "CLOSE x;",
            "MOVE NEXT FROM x;",
            "FETCH x INTO x;",
            "FOR y IN x LOOP NULL; END LOOP;",
            "PERFORM 2;",
            "RAISE NOTICE '%', x;",
        ]:
            add(decl, stmt)
    for decl in [
        "i text;",
        "i int;",
        "i constant int;",
        "i record;",
        "i refcursor;",
        "i cursor for select 1;",
        "i text[];",
        "i bool;",
        "",
    ]:
        for stmt in [
            "i := 1;",
            "i.a := 1;",
            "OPEN i;",
            "OPEN i FOR SELECT 1;",
            "CLOSE i;",
            "MOVE NEXT FROM i;",
            "GET DIAGNOSTICS i = ROW_COUNT;",
            "PERFORM i;",
            "RETURN;",
        ]:
            add(decl, f"FOR i IN 1..2 LOOP {stmt} END LOOP;")
            add("c cursor for select 1; " + decl, f"FOR i IN c LOOP {stmt} END LOOP;")
    for decl in [
        'x text COLLATE "POSIX";',
        "x int[7];",
        "x record[];",
        "x record DEFAULT NULL;",
        "x int4 NOT NULL;",
        "x numeric(0);",
        "x numeric(1001);",
        "x int4(3);",
        "x varchar(0);",
        "x decimal(10,2);",
        "x refcursor := NULL;",
        "x int; y ALIAS FOR x;",
        "x record; y ALIAS FOR x;",
        "x int; y x%TYPE;",
        "x record; y x%TYPE;",
        "x int[]; y x%TYPE;",
        "x int; y x%TYPE NOT NULL;",
        "x int; x int NOT NULL;",
        "x not_a_type; x int;",
        "x int NOT NULL; y missing_type;",
        "x int DEFAULT missing_field; y int;",
        "x int; y ALIAS FOR missing;",
        "found bool;",
        "found record;",
        "sqlstate text;",
        "sqlerrm text;",
        "new text;",
        "old text;",
        "x void;",
        "x pg_catalog.record;",
        "x int NOT NULL := NULL;",
    ]:
        add(decl, "NULL;")
    for arg in [
        "",
        "x int",
        "x int, OUT y int",
        "INOUT x int",
        "OUT x int, OUT y int",
        "x record",
        "x anyelement",
    ]:
        for ret in [
            "int",
            "void",
            "SETOF int",
            "record",
            "trigger",
            "event_trigger",
            "SETOF record",
            "SETOF anyelement",
        ]:
            for stmt in [
                "RETURN;",
                "RETURN NULL;",
                "RETURN x;",
                "RETURN NEXT;",
                "RETURN NEXT x;",
                "RETURN QUERY SELECT 1;",
                "PERFORM x;",
                "RAISE NOTICE '%', x;",
                "x:=1;",
            ]:
                add("", stmt, ret, args=arg)
    for op in [
        "RAISE sqlstate 'abcde';",
        "RAISE sqlstate '22012';",
        "RAISE division_by_zero;",
        "RAISE division_by_zero USING ERRCODE = '22012';",
        "RAISE others;",
        "RAISE EXCEPTION USING message = NULL;",
        "RAISE NOTICE '%';",
        "EXIT;",
        "CONTINUE;",
        "RAISE;",
        "BEGIN RAISE; EXCEPTION WHEN others THEN NULL; END;",
        "RETURN;",
        "RETURN 1;",
        "PERFORM 1;",
        "EXECUTE 'select 1';",
    ]:
        for guard in [
            "IF FALSE THEN {op} END IF;",
            "BEGIN {op} EXCEPTION WHEN OTHERS THEN NULL; END;",
            "BEGIN NULL; EXCEPTION WHEN OTHERS THEN {op} END;",
            "WHILE FALSE LOOP {op} END LOOP;",
        ]:
            add("", guard.format(op=op))

    for d in [
        "r record;",
        "r int;",
        "r constant text;",
        "r pg_class;",
        "r constant pg_class;",
        "r refcursor;",
        "r cursor for select 1;",
        "r record NOT NULL := NULL;",
    ]:
        for s in [
            "SELECT 1,2 INTO r,x;",
            "SELECT 1,2 INTO x,r;",
            "SELECT 1 INTO r;",
            "SELECT 1 INTO r.a;",
            "GET DIAGNOSTICS r = row_count;",
            "GET DIAGNOSTICS x = row_count, r = row_count;",
            "EXECUTE 'SELECT 1' INTO r,x;",
            "SELECT a INTO r.a, r FROM a;",
            "r[1] := 1;",
            "r.a := 1;",
            "r := 1;",
            "FOR r IN SELECT 1 LOOP NULL; END LOOP;",
            "FOR r IN 1..2 LOOP r.a := 1; END LOOP;",
            "DECLARE r int; BEGIN r.a := 1; END;",
            "DECLARE r record; BEGIN GET DIAGNOSTICS r = ROW_COUNT; END;",
        ]:
            add(d + " x int;", s)
            add(
                d + " x int; zz ALIAS FOR r;",
                s.replace(" r,", " zz,").replace(" r ", " zz ").replace(" r.", " zz."),
            )
    for d in [
        "sqlstate text;",
        "sqlerrm int;",
        "sqlstate record;",
        "sqlstate constant int;",
        "sqlstate refcursor;",
        "sqlstate cursor for select 1;",
        "",
    ]:
        for s in [
            "sqlstate := 'bad';",
            "sqlerrm := 'bad';",
            "GET STACKED DIAGNOSTICS sqlstate = message_text;",
            "OPEN sqlstate;",
            "OPEN sqlstate FOR SELECT 1;",
            "SELECT 1 INTO sqlstate;",
            "sqlstate.a := 1;",
            "FOR sqlstate IN 1..2 LOOP sqlstate := 2; END LOOP;",
        ]:
            add(d, "NULL; EXCEPTION WHEN OTHERS THEN " + s)
            add(d, "BEGIN NULL; EXCEPTION WHEN OTHERS THEN NULL; END; " + s)
    for d in [
        "x record;",
        "x int;",
        "x int NOT NULL;",
        "x missing_type;",
        "x constant int;",
        "x record NOT NULL;",
        "x int DEFAULT no_field;",
        "x refcursor;",
    ]:
        for follower in [
            "x missing_type;",
            "x int NOT NULL;",
            "x record;",
            "x nosuch%ROWTYPE;",
            "x nosuch.col%TYPE;",
            "y nosuch%ROWTYPE;",
            "y missing_type;",
            "x int;",
            "y x%TYPE;",
        ]:
            add(d + " " + follower, "NULL;")
    for arg in [
        "r record",
        "r pg_class",
        "r int",
        "found record",
        "found refcursor",
        "found pg_class",
        "r anyelement",
        "r anyarray",
        "r refcursor",
    ]:
        for s in [
            "GET DIAGNOSTICS r = row_count;",
            "GET DIAGNOSTICS $1 = row_count;",
            "GET DIAGNOSTICS found = row_count;",
            "SELECT 1,2 INTO r,x;",
            "SELECT 1,2 INTO $1,x;",
            "SELECT 1,2 INTO found,x;",
            "r.a := 1;",
            "found.a := 1;",
            "$1.a := 1;",
            "OPEN r;",
            "OPEN found;",
            "OPEN $1;",
            "OPEN found FOR SELECT 1;",
            "r := 1;",
            "found := 1;",
            "$1 := 1;",
        ]:
            add("x int;", s, args=arg)

    for k in re.findall(
        'PG_KEYWORD\\("([a-z_]+)"',
        (ROOT / "fixtures/plpgsql_grammar/compiler/pl_unreserved_kwlist.h").read_text(),
    ):
        for target in [k, '"' + k + '"']:
            add("", f"FOR {target} IN 1..2 LOOP NULL; END LOOP;")
            add(f"{k} int;", f"FOR {target} IN 1..2 LOOP NULL; END LOOP;")

    # A few declaration pairs also occur in the single-variable controls.
    assert len(cases) == 1809
    return list(dict.fromkeys(cases))


def check_matrix(pg, pre, exe, path):
    """Require a determinate Lean result and compare its exact stored row or SQLSTATE."""

    def compare(sql):
        proc = invoke(exe, ["--schema", str(path), "--assurance", "contract"], sql)
        assert proc.stdout.startswith("{"), (sql, proc.stderr)
        result = json.loads(proc.stdout)
        status = result["status"]
        assert result["stage"] == "plpgsql-creation" and status in ("valid", "invalid"), (sql, result)
        assert proc.returncode == EXIT_CODES[status], (sql, proc.stderr)
        begin = "BEGIN;" + pre + sql + ";"
        if status == "valid":
            row = json.loads(native(pg, begin + ROW + "'compiler_probe';ROLLBACK"))
            assert result["outputRoutine"] == row, (sql, result["outputRoutine"], row)
            return True
        code = result["diagnostic"]["code"]
        assert re.fullmatch(r"postgresql\.[A-Z0-9]{5}", code), (sql, code)
        native(pg, begin, code.removeprefix("postgresql."))
        return False

    # Each psql process gets its own transaction and rolls back the definition.
    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(compare, compilation_matrix()))
    print(
        f"PASS: {len(results)} distinct PL/pgSQL compiler probes, "
        f"{sum(results)} registrations and {len(results)-sum(results)} SQLSTATEs"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    parser.add_argument("--matrix", action="store_true", help="also compare the generated compiler matrix")
    args = parser.parse_args()
    exe = str(args.binary.resolve())
    with connection(args) as pg, TemporaryDirectory() as tmp:
        assert native(pg, "SHOW server_version_num") == "160015"
        native(pg, SETUP)
        pre, state = snapshot(pg, "sqlean_test")
        state["closedRoutines"].append("compiler_probe")
        path = Path(tmp) / "snapshot.json"
        path.write_text(json.dumps({"tables": [], "languageRoutineState": state}))
        cases = [(body, None) for body in ACCEPT] + list(REJECT)
        controls = [("", body, error) for body, error in cases]
        controls += [(params, body, "42601") for params, body in COMPOSITE]
        for params, body, error in controls:
            sql = f"CREATE FUNCTION compiler_probe({params}) RETURNS void LANGUAGE plpgsql AS $$ {body} $$"
            for form in (sql, render(exe, sql)):
                begin = "BEGIN;" + pre + form + ";"
                if error is None:
                    row = json.loads(native(pg, begin + ROW + "'compiler_probe';ROLLBACK"))
                    result = report(exe, path, form, "contract", "valid")
                    assert result["stage"] == "plpgsql-creation" and result["outputRoutine"] == row, (
                        form,
                        result,
                    )
                else:
                    native(pg, begin, error)
                    result = report(exe, path, form, "contract", "invalid")
                    assert result["diagnostic"]["code"] == "postgresql." + error, (form, result)
        if args.matrix:
            check_matrix(pg, pre, exe, path)
    print(f"PASS: {len(ACCEPT)*2} PL/pgSQL registrations and {(len(REJECT)+len(COMPOSITE))*2} SQLSTATEs")


if __name__ == "__main__":
    main()
