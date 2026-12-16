#!/usr/bin/env python3
"""Fire procedural CASE, nested CALL/DO and transaction control on stock PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    with connection(parser.parse_args()) as pg, tempfile.TemporaryDirectory() as folder:
        version = int(native(pg, "SHOW server_version_num"))
        assert version // 10000 == 16
        path = Path(folder) / "catalog.json"
        active = Path(folder) / "transaction.json"
        active.write_text('{"phase":"active"}')
        increment = "CREATE PROCEDURE public.bump(INOUT x int) LANGUAGE plpgsql AS $$BEGIN x:=x+3; END$$"
        report_out = "CREATE PROCEDURE public.set_answer(OUT x int) LANGUAGE plpgsql AS $$BEGIN x:=42; END$$"
        move = ("CREATE PROCEDURE public.moveit(step int, INOUT x int, OUT y int) LANGUAGE plpgsql AS "
                "$$BEGIN x:=x+step; y:=x; END$$")
        put = "CREATE PROCEDURE public.put(x int) LANGUAGE SQL BEGIN ATOMIC INSERT INTO public.trace VALUES (x); END"
        finish = "CREATE PROCEDURE public.finish() LANGUAGE plpgsql AS $$BEGIN COMMIT; END$$"
        wrong = "CREATE FUNCTION public.wrong() RETURNS int LANGUAGE sql RETURN 1"
        tables = [{"schema":"public","name":"trace","exposeUnqualified":True,
                   "columns":[{"name":"v","type":"int","nullable":True}]}]
        registry = {"searchPath":["public"],"definitions":[increment,report_out,put,finish,wrong]}
        path.write_text(json.dumps({"tables":tables,"routineRegistry":registry}))
        native(pg, "CREATE TABLE public.trace(v int);"+";".join(registry["definitions"]))

        def check(sql, status="valid", code=None, atomic=False):
            args = ["--assurance","contract","--schema",str(path)]
            if atomic:
                args += ["--transaction-state",str(active)]
            r = invoke(args, stdin=sql)
            assert r.stdout.strip(), (sql,r.returncode,r.stderr)
            data = json.loads(r.stdout)
            assert (r.returncode,data["status"]) == (EXIT_CODES[status],status), (sql,data)
            if code:
                assert data["diagnostic"]["code"] == code, (sql,data)
            return data

        def anon(body):
            return "DO $outer$"+body+"$outer$"

        forms = [
            ("BEGIN CASE 2 WHEN 1,2 THEN CALL put(11); WHEN 3 THEN CALL put(33); ELSE CALL put(99); END CASE; END","11"),
            ("BEGIN CASE WHEN false THEN CALL put(1); WHEN true THEN CALL put(7); ELSE END CASE; END","7"),
            ("BEGIN CASE 'a' WHEN 'a' THEN CALL put(8); END CASE; END","8"),
            ("BEGIN CASE 2 WHEN 1 THEN CALL put(99); ELSE END CASE; CALL put(9); END","9"),
            ("DECLARE k int:=6; BEGIN CALL bump(k); CALL put(k); CALL set_answer(k); CALL put(k); END","9,42"),
            ("DECLARE k int:=5; BEGIN DO LANGUAGE plpgsql $inner$DECLARE k int:=10; BEGIN CALL put(k); RETURN; END$inner$; CALL put(k); END","10,5"),
            ("BEGIN CALL put(1); COMMIT AND CHAIN; CALL put(2); ROLLBACK AND NO CHAIN; CALL put(3); END","1,3"),
            ("BEGIN CALL put(4); CALL finish(); CALL put(5); ROLLBACK; END","4"),
            ("BEGIN BEGIN RAISE EXCEPTION 'x'; EXCEPTION WHEN OTHERS THEN CALL put(12); COMMIT; END; END","12"),
            ("BEGIN BEGIN CASE 1 WHEN 2 THEN NULL; END CASE; EXCEPTION WHEN case_not_found THEN CALL put(19); END; END","19"),
        ]
        for body, expected in forms:
            src = anon(body)
            for sql in (src,canonical(src)):
                data = check(sql)
                assert "catalogUnchanged" not in data, (sql,data)
                native(pg,"TRUNCATE trace")
                native(pg,sql)
                assert native(pg,"SELECT string_agg(v::text,',' ORDER BY ctid) FROM trace") == expected, sql

        scalar = ("CREATE FUNCTION public.pick(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN "
                  "CASE x WHEN 1,2 THEN RETURN 17; WHEN 4 THEN RETURN 33; END CASE; END$$")
        for sql in (scalar,canonical(scalar)):
            check(sql)
            native(pg,"DROP FUNCTION IF EXISTS public.pick(int);"+sql)
            assert native(pg,"SELECT pick(1),pick(2),pick(4)") == "17|17|33"
            native(pg,"SELECT pick(9)","20000")
        fall = scalar.replace("33; END CASE", "33; ELSE END CASE")
        check(fall,"unsupported","routine_plpgsql_fallthrough")
        snapshot = json.loads(path.read_text())
        for spelling in (fall,canonical(fall)):
            path.write_text(json.dumps({**snapshot,"routineInvocationArguments":[9]}))
            check(spelling,"invalid","postgresql.2F005")
            path.write_text(json.dumps({**snapshot,"routineInvocationArguments":[4]}))
            assert check(spelling)["invocationFlow"]["value"]==33
            setup = "BEGIN;DROP FUNCTION public.pick(int);"+spelling+";"
            native(pg,setup+"SELECT pick(9)","2F005")
            assert native(pg,setup+"SELECT pick(4);ROLLBACK")=="33"
        path.write_text(json.dumps(snapshot))
        nested_return = ("CREATE FUNCTION public.needs_outer_return() RETURNS int LANGUAGE plpgsql AS "
                         "$$BEGIN DO 'BEGIN RETURN; END'; END$$")
        for spelling in (nested_return,canonical(nested_return)):
            check(spelling,"invalid","postgresql.2F005")
            native(pg,"BEGIN;"+spelling+";ROLLBACK")
            native(pg,"BEGIN;"+spelling+"; SELECT needs_outer_return()","2F005")

        for body in ["BEGIN COMMIT; END","BEGIN ROLLBACK AND CHAIN; END"]:
            sql = anon(body)
            check(sql)
            check(sql,"invalid","postgresql.2D000",atomic=True)
            native(pg,"BEGIN;"+sql+";ROLLBACK","2D000")
            fun = "CREATE FUNCTION public.bad() RETURNS void LANGUAGE plpgsql AS $$"+body+"$$"
            check(fun,"invalid","postgresql.2D000")
            native(pg,"BEGIN;"+fun+";SELECT bad()","2D000")
            proc = "CREATE PROCEDURE public.good() LANGUAGE plpgsql AS $$"+body+"$$"
            for spell in (proc,canonical(proc)):
                check(spell)
                check(spell,"invalid","postgresql.2D000",atomic=True)
                native(pg,"DROP PROCEDURE IF EXISTS good();"+spell)
                native(pg,"CALL good()")
                native(pg,"BEGIN;CALL good();ROLLBACK","2D000")
        for bad in ["BEGIN BEGIN COMMIT; EXCEPTION WHEN OTHERS THEN RAISE; END; END",
                    "BEGIN BEGIN BEGIN RAISE EXCEPTION 'x'; EXCEPTION WHEN OTHERS THEN COMMIT; END; "
                    "EXCEPTION WHEN OTHERS THEN RAISE; END; END"]:
            check(anon(bad),"invalid","postgresql.2D000")
            native(pg,anon(bad),"2D000")
        check(anon("BEGIN CASE WHEN true,false THEN NULL; END CASE; END"),"invalid","postgresql.42601")
        native(pg,anon("BEGIN CASE WHEN true,false THEN NULL; END CASE; END"),"42601")
        check(anon("BEGIN CALL wrong(); END"),"invalid","postgresql.42809")
        native(pg,anon("BEGIN CALL wrong(); END"),"42809")
        check(anon("BEGIN CALL missing(); END"),"invalid","call_missing")
        native(pg,anon("BEGIN CALL missing(); END"),"42883")

        expanded = {**registry, "definitions": registry["definitions"] + [move]}
        path.write_text(json.dumps({"tables": tables, "routineRegistry": expanded}))

        def output_check(sql, status, code):
            direct = check(sql, status, code)
            result = invoke(["--postgres-typed", "--schema", str(path)], stdin=sql)
            assert result.returncode == 0 and not result.stderr, (sql, result.stderr)
            item, = json.loads(result.stdout)["statements"]
            typed = item["static"]
            compiled = typed.pop("inlineCompilation")
            assert compiled["status"] == "valid" and compiled["stage"] == "plpgsql-inline-compilation", compiled
            assert typed == direct, (sql, typed, direct)

        # Procedure invocation inspects output arguments in formal order,
        # even if named notation supplies them in another order. Registration
        # succeeds before an invalid write-back target is reached.
        for body, state in [
            ("BEGIN CALL bump(1); END", "42601"),
            ("BEGIN CALL bump(x => 1 + 2); END", "42601"),
            ("BEGIN CALL set_answer(NULL); END", "42601"),
            ("DECLARE k CONSTANT int := 3; BEGIN CALL bump(k); END", "22005"),
            ("DECLARE k CONSTANT int := 3; BEGIN CALL moveit(y => 1, x => k, step => 2); END", "22005"),
            ("DECLARE k CONSTANT int := 3; BEGIN CALL moveit(y => k, x => 1, step => 2); END", "42601"),
            ("DECLARE a int := 3; b int; BEGIN CALL moveit(y => b, x => a, step => 2); "
             "ASSERT a = 5 AND b = 5; END", None),
        ]:
            source = anon(body)
            for sql in (source, canonical(source)):
                output_check(sql, "invalid" if state else "valid", "postgresql." + state if state else None)
                native(pg, "BEGIN;" + move + ";" + sql + ";ROLLBACK", state)
        guarded = anon("DECLARE k int NOT NULL := 2; BEGIN CALL bump(k); END")
        for sql in (guarded, canonical(guarded)):
            output_check(sql, "unsupported", "plpgsql_call_output")
            native(pg, "BEGIN;" + move + ";" + sql + ";ROLLBACK")
        path.write_text(json.dumps({"tables": tables, "routineRegistry": registry}))

        # Registration and execution are separate PostgreSQL phases for SQL routines.
        for command in ["COMMIT","ROLLBACK AND CHAIN"]:
            stored = f"CREATE PROCEDURE public.sqltx() LANGUAGE SQL AS '{command}'"
            atomic_sql = f"CREATE PROCEDURE public.sqltx() LANGUAGE SQL BEGIN ATOMIC {command}; END"
            for sql in (stored,canonical(stored)):
                check(sql,"invalid","postgresql.0A000")
                native(pg,"DROP PROCEDURE IF EXISTS sqltx();"+sql)
                native(pg,"CALL sqltx()","0A000")
                native(pg,"BEGIN;CALL sqltx()","0A000")
            native(pg,"DROP PROCEDURE sqltx()")
            for sql in (atomic_sql,canonical(atomic_sql)):
                check(sql,"invalid","postgresql.0A000")
                native(pg,sql,"0A000")
        print(f"Passed {len(forms)} original/canonical procedural executions, scalar CASE control paths, "
              f"OUT/INOUT writeback, transaction and SQL-routine phase controls on PostgreSQL {version}.")


if __name__ == "__main__":
    main()
