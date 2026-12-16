#!/usr/bin/env python3
"""Replay typed SQL and PL/pgSQL routine definitions, signatures and calls on PostgreSQL 16."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import BASIC_SCHEMA, EXIT_CODES, invoke
from check_postgresql_cli import connection, run, sql_literal, table_setup
from check_postgresql_grammar_cli import require, strict_json


@dataclass(frozen=True)
class Case:
    sql: str
    status: str = "valid"
    state: str = "00000"
    call: str = ""
    result: str = ""
    signature: str = ""
    call_state: str = ""
    returns_set: bool = False
    profile: str = "sqlean-pg16-routine-body-v0.1"
    diagnostic: str = ""


CASES = [
    Case("CREATE FUNCTION f(integer[]) RETURNS SETOF bigint LANGUAGE plpgsql AS $$DECLARE x bigint; BEGIN "
         "<<walk>> FOREACH x IN ARRAY $1 LOOP CONTINUE walk WHEN x<0; RETURN NEXT x; END LOOP walk; END$$",
         call="SELECT array_agg(i) FROM f(ARRAY[1,NULL,-1,2]) AS i", result="{1,NULL,2}",
         signature="f|_int4|int8|plpgsql", returns_set=True),
    Case("CREATE FUNCTION f(integer[]) RETURNS SETOF integer[] LANGUAGE plpgsql AS $$DECLARE v integer[]; BEGIN "
         "FOREACH v SLICE 1 IN ARRAY $1 LOOP RETURN NEXT v; END LOOP; END$$",
         call="SELECT array_agg(v) FROM f(ARRAY[[1,2],[3,4]]) v", result="{{1,2},{3,4}}",
         signature="f|_int4|_int4|plpgsql", returns_set=True),
    Case("CREATE FUNCTION f(integer[]) RETURNS bool LANGUAGE plpgsql AS $$DECLARE v int; BEGIN "
         "FOREACH v SLICE 0 IN ARRAY $1 LOOP NULL; END LOOP; RETURN FOUND; END$$",
         call="SELECT f(ARRAY[]::integer[]), f(ARRAY[1])", result="f|t", signature="f|_int4|bool|plpgsql"),
    Case("CREATE FUNCTION f(int[]) RETURNS int LANGUAGE plpgsql AS $$DECLARE v int; BEGIN "
         "FOREACH v IN ARRAY $1 LOOP NULL; END LOOP; RETURN 0; END$$",
         call="SELECT pg_temp.routine_state('SELECT f(NULL)')", result="22004", signature="f|_int4|int4|plpgsql"),
    Case("CREATE FUNCTION f(int[]) RETURNS int LANGUAGE plpgsql AS $$DECLARE v int[]; BEGIN "
         "FOREACH v SLICE 2 IN ARRAY $1 LOOP NULL; END LOOP; RETURN 0; END$$",
         call="SELECT pg_temp.routine_state('SELECT f(ARRAY[1])')", result="2202E", signature="f|_int4|int4|plpgsql"),
    Case("CREATE FUNCTION f(int[]) RETURNS int LANGUAGE plpgsql AS $$DECLARE v int; BEGIN "
         "FOREACH v IN ARRAY $1 LOOP RETURN v; END LOOP; END$$",
         "unsupported", call="SELECT f(ARRAY[]::int[])", call_state="2F005"),
    Case("CREATE FUNCTION f() RETURNS void LANGUAGE plpgsql AS $$BEGIN FOREACH missing IN ARRAY ARRAY[1] LOOP NULL; END LOOP; END$$",
         "invalid", "42601"),
    Case("CREATE FUNCTION f() RETURNS bool LANGUAGE plpgsql AS $$DECLARE n bigint; context text; oidtext text; BEGIN "
         "PERFORM 7; GET CURRENT DIAGNOSTICS n=ROW_COUNT,context := PG_CONTEXT,oidtext=PG_ROUTINE_OID; "
         "RETURN n=1 AND length(context)>0 AND length(oidtext)>0; END$$",
         call="SELECT f()", result="t", signature="f||bool|plpgsql"),
    Case("CREATE FUNCTION f() RETURNS text LANGUAGE plpgsql AS $$DECLARE s text; m text; d text; BEGIN "
         "BEGIN RAISE EXCEPTION 'test'; EXCEPTION WHEN OTHERS THEN GET STACKED DIAGNOSTICS "
         "s=RETURNED_SQLSTATE,m=MESSAGE_TEXT,d=PG_EXCEPTION_DETAIL; END; RETURN s||':'||m||':'||d; END$$",
         call="SELECT f()", result="P0001:test:", signature="f||text|plpgsql"),
    Case("CREATE FUNCTION f() RETURNS text LANGUAGE plpgsql AS $$DECLARE v text; BEGIN "
         "GET STACKED DIAGNOSTICS v=MESSAGE_TEXT; RETURN v; END$$",
         "invalid", call="SELECT f()", call_state="0Z002", diagnostic="postgresql.0Z002"),
    Case("CREATE FUNCTION f() RETURNS text LANGUAGE plpgsql AS $$DECLARE v text; BEGIN "
         "GET CURRENT DIAGNOSTICS v=MESSAGE_TEXT; RETURN v; END$$", "invalid", "42601"),
    Case("CREATE FUNCTION f() RETURNS text LANGUAGE plpgsql AS $$DECLARE v text; BEGIN "
         "BEGIN RAISE 'x'; EXCEPTION WHEN OTHERS THEN GET STACKED DIAGNOSTICS v=ROW_COUNT; END; RETURN v; END$$",
         "invalid", "42601"),
    Case("CREATE FUNCTION f(x int) RETURNS SETOF int LANGUAGE sql RETURN x+1",
         call="SELECT array_agg(i) FROM f(2) AS i", result="{3}", signature="f|int4|int4|sql", returns_set=True),
    Case("CREATE FUNCTION f(integer[]) RETURNS SETOF integer LANGUAGE sql AS $$SELECT unnest($1)$$",
         call="SELECT array_agg(i) FROM f(ARRAY[7,NULL,9]) AS i", result="{7,NULL,9}",
         signature="f|_int4|int4|sql", returns_set=True),
    Case("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE sql BEGIN ATOMIC VALUES (7),(8); END",
         call="SELECT array_agg(i) FROM f() AS i", result="{7,8}", signature="f||int8|sql", returns_set=True),
    Case("CREATE FUNCTION f() RETURNS SETOF integer LANGUAGE sql AS $$SELECT 1,2$$", "invalid", "42P13"),
    Case("CREATE FUNCTION f(x int) RETURNS SETOF bigint LANGUAGE plpgsql AS $$BEGIN "
         "FOR i IN 1..x LOOP RETURN NEXT i; END LOOP; RETURN NEXT NULL; END$$",
         call="SELECT array_agg(i) FROM f(2) AS i", result="{1,2,NULL}", signature="f|int4|int8|plpgsql", returns_set=True),
    Case("CREATE FUNCTION f(x int) RETURNS SETOF int LANGUAGE plpgsql AS $$BEGIN "
         "RETURN QUERY SELECT x+5 WHERE x>0; IF FOUND THEN RETURN NEXT x+10; END IF; RETURN; END$$",
         call="SELECT (SELECT array_agg(i) FROM f(1) i), (SELECT count(*) FROM f(0))", result="{6,11}|0",
         signature="f|int4|int4|plpgsql", returns_set=True),
    Case("CREATE FUNCTION f() RETURNS SETOF text LANGUAGE plpgsql AS $$BEGIN RETURN QUERY SELECT NULL; END$$",
         call="SELECT array_agg(i) FROM f() i", result="{NULL}", signature="f||text|plpgsql", returns_set=True),
    Case("CREATE FUNCTION f() RETURNS SETOF text LANGUAGE plpgsql AS $$BEGIN RETURN; END$$",
         call="SELECT count(*) FROM f()", result="0", signature="f||text|plpgsql", returns_set=True),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN NEXT 1; RETURN 2; END$$",
         "invalid", "42804"),
    Case("CREATE FUNCTION f() RETURNS SETOF int LANGUAGE plpgsql AS $$BEGIN RETURN 2; END$$",
         "invalid", "42804"),
    Case("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE plpgsql AS $$BEGIN RETURN QUERY SELECT 1; END$$",
         "invalid", call="SELECT * FROM f()", call_state="42804"),
    Case("CREATE FUNCTION f(IN x integer) RETURNS bigint LANGUAGE sql RETURN x + 1",
         call="SELECT f(9)", result="10", signature="f|int4|int8|sql"),
    Case("CREATE OR REPLACE FUNCTION sqlean_routine.f(integer) RETURNS integer AS $body$SELECT $1 * 2$body$ LANGUAGE SQL",
         call="SELECT f(11)", result="22", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f(x int, y int) RETURNS int LANGUAGE sql AS $$SELECT f.x + y$$",
         call="SELECT f(3,4)", result="7", signature="f|int4,int4|int4|sql"),
    Case("CREATE FUNCTION f(x int) RETURNS int RETURN (SELECT $1 + 3)",
         call="SELECT f(5)", result="8", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f() RETURNS text LANGUAGE sql RETURN 'O''Reilly'",
         call="SELECT f()", result="O'Reilly", signature="f||text|sql"),
    Case("CREATE FUNCTION f() RETURNS text LANGUAGE sql RETURN NULL",
         call="SELECT f() IS NULL", result="t", signature="f||text|sql"),
    Case("CREATE FUNCTION f() RETURNS integer LANGUAGE sql BEGIN ATOMIC SELECT FALSE; SELECT 11; END",
         call="SELECT f()", result="11", signature="f||int4|sql"),
    Case("CREATE FUNCTION f(x integer) RETURNS integer LANGUAGE sql BEGIN ATOMIC VALUES (2); RETURN x * 2; END",
         call="SELECT f(6)", result="12", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f(integer) RETURNS integer LANGUAGE sql AS $$SELECT 77; SELECT $1;$$",
         call="SELECT f(42)", result="42", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f() RETURNS integer LANGUAGE sql AS $$WITH c AS (SELECT 3 AS x) SELECT x FROM c$$",
         call="SELECT f()", result="3", signature="f||int4|sql"),
    Case("CREATE FUNCTION f(age int) RETURNS int LANGUAGE sql AS $$SELECT age+f.age FROM users WHERE id=100$$",
         call="SELECT f(3)", result="22", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE sql AS $$SELECT age FROM users WHERE id=x$$",
         call="SELECT f(100)", result="19", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f(x int) RETURNS SETOF int LANGUAGE sql AS $$SELECT f.x WHERE x>0$$",
         call="SELECT (SELECT count(*) FROM f(0)), (SELECT sum(i) FROM f(9) i)", result="0|9",
         signature="f|int4|int4|sql", returns_set=True),
    Case("CREATE FUNCTION f(x int) RETURNS SETOF int LANGUAGE sql AS $$SELECT u.*,x FROM users u$$",
         "invalid", "42P13"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE sql AS $$SELECT age FROM users WHERE id = $1$$",
         call="SELECT f(100)", result="19", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f() RETURNS void LANGUAGE sql AS ''",
         call="SELECT f()", signature="f||void|sql"),
    Case("CREATE FUNCTION f(integer) RETURNS int LANGUAGE sql AS $$UPDATE users SET age=$1 WHERE id=100 RETURNING age$$",
         call="SELECT f(53)", result="53", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f() RETURNS text LANGUAGE sql AS $$DELETE FROM users WHERE id=100 RETURNING name$$",
         call="SELECT f()", result="A", signature="f||text|sql"),
    Case("CREATE FUNCTION f(integer) RETURNS int LANGUAGE sql BEGIN ATOMIC "
         "INSERT INTO users VALUES ($1,22,'new','C'); UPDATE users SET age=age+1 WHERE id=$1 RETURNING age; END",
         call="SELECT f(7)", result="23", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE sql BEGIN ATOMIC DELETE FROM users WHERE id=100; "
         "RETURN 8; END", call="SELECT f()", result="8", signature="f||int4|sql"),
    Case("CREATE PROCEDURE f() LANGUAGE sql AS $$INSERT INTO users VALUES (7,1,'x','c'); "
         "DELETE FROM users WHERE id=7$$", call="CALL f()", signature="p||void|sql"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS $$UPDATE users SET age=4$$",
         "invalid", "42P13"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS $$DELETE FROM users RETURNING id,age$$",
         "invalid", "42P13"),
    Case("CREATE FUNCTION f(id int) RETURNS int LANGUAGE sql AS $$INSERT INTO users (id,age,name,city) "
         "VALUES (id,28,'A','B') RETURNING id+f.id+age$$", call="SELECT f(7)", result="42", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE sql BEGIN ATOMIC "
         "INSERT INTO users (id,age,name,city) VALUES (f.x,DEFAULT,'A','B'),(x+1,3,'C','D'); RETURN x; END",
         call="SELECT f(7)", result="7", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE sql AS $$INSERT INTO users (id) "
         "VALUES (missing) RETURNING x$$", "invalid", "42703"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE sql AS $$INSERT INTO users (id) "
         "VALUES (users.id) RETURNING x$$", "invalid", "42P01"),
    Case("CREATE FUNCTION f(n int) RETURNS int LANGUAGE sql AS $$UPDATE users SET age=n RETURNING age$$",
         call="SELECT f(53)", result="53", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f(age int) RETURNS int LANGUAGE sql BEGIN ATOMIC "
         "UPDATE users SET age=age+f.age WHERE id=100 RETURNING age; END",
         call="SELECT f(7)", result="26", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f(n int) RETURNS int LANGUAGE sql AS $$DELETE FROM users WHERE id=f.n "
         "RETURNING age+n$$", call="SELECT f(100)", result="119", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f(n int) RETURNS int LANGUAGE sql AS $$UPDATE users AS f SET age=n RETURNING age$$",
         call="SELECT f(53)", result="53", signature="f|int4|int4|sql"),
    Case("CREATE FUNCTION f(n int) RETURNS int LANGUAGE sql AS $$UPDATE users SET age=n "
         "WHERE id=100 RETURNING *$$", "invalid", "42P13"),
    Case("CREATE FUNCTION f(n int) RETURNS int LANGUAGE sql AS $$DELETE FROM users WHERE n "
         "RETURNING age$$", "invalid", "42804"),
    Case("CREATE PROCEDURE f() LANGUAGE sql BEGIN ATOMIC END", call="CALL f()", signature="p||void|sql"),
    Case("CREATE PROCEDURE f() LANGUAGE sql RETURN 1", call="CALL f()", signature="p||void|sql"),
    Case("CREATE PROCEDURE f() LANGUAGE sql AS 'SELECT 1'", call="CALL f()", signature="p||void|sql"),
    Case("CREATE FUNCTION f() RETURNS void LANGUAGE plpgsql AS $$BEGIN PERFORM 1; RETURN; END$$",
         call="SELECT f()", signature="f||void|plpgsql"),
    Case("CREATE PROCEDURE f() AS $$DECLARE x integer := 2; BEGIN ASSERT x = 2; END$$ LANGUAGE plpgsql",
         call="CALL f()", signature="p||void|plpgsql"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN "
         "SELECT x + 3 INTO STRICT $1; RETURN f.x; END$$",
         call="SELECT f(7)", result="10", signature="f|int4|int4|plpgsql"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN "
         "RETURN CASE WHEN $1 BETWEEN 1 AND 5 THEN greatest(x, 3) ELSE coalesce(NULLIF($1, 0), 9) END; END$$",
         call="SELECT f(2),f(0),f(6)", result="3|9|6", signature="f|int4|int4|plpgsql"),
    Case("CREATE FUNCTION f(text) RETURNS text LANGUAGE plpgsql AS $$BEGIN RETURN lower($1); END$$",
         call="SELECT f('Hello')", result="hello", signature="f|text|text|plpgsql"),
    Case("CREATE FUNCTION f(int) RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN (ARRAY[11,22,33])[$1]; END$$",
         call="SELECT f(2)", result="22", signature="f|int4|int4|plpgsql"),
    Case("CREATE FUNCTION f(int) RETURNS bool LANGUAGE plpgsql AS $$BEGIN RETURN $1 = ANY(ARRAY[2,4]); END$$",
         call="SELECT f(4),f(3)", result="t|f", signature="f|int4|bool|plpgsql"),
    Case("CREATE FUNCTION f(int) RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN greatest($2, 9); END$$",
         "invalid", call="SELECT f(7)", call_state="42P02"),
    Case("CREATE FUNCTION f(i int) RETURNS int LANGUAGE plpgsql AS $$DECLARE total int := 0; BEGIN "
         "<<r>> FOR i IN REVERSE i..1 BY 2 LOOP total := total+r.i; END LOOP r; RETURN total+f.i; END$$",
         call="SELECT f(5),f(0)", result="14|0", signature="f|int4|int4|plpgsql"),
    Case("CREATE FUNCTION f(n int) RETURNS int LANGUAGE plpgsql AS $$BEGIN FOR i IN 1..n LOOP "
         "RETURN i; END LOOP; END$$", "unsupported", call="SELECT f(0)", call_state="2F005"),
    Case("CREATE FUNCTION f(x integer) RETURNS integer LANGUAGE sql AS $$SELECT $2$$", "invalid", "42P02"),
    Case("CREATE FUNCTION f(x integer) RETURNS integer LANGUAGE sql RETURN missing", "invalid", "42703"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN LOOP RAISE 'bad'; END LOOP; END$$",
         call="SELECT pg_temp.routine_state('SELECT f()')", result="P0001", signature="f||int4|plpgsql"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN IF x < 0 THEN "
         "RAISE EXCEPTION 'negative %', x; END IF; RAISE NOTICE 'return %', x; RETURN x; END$$",
         call="SELECT f(5), pg_temp.routine_state('SELECT f(-1)')", result="5|P0001", signature="f|int4|int4|plpgsql"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT false'", "invalid", "42P13",
         diagnostic="postgresql.42P13"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE sql RETURN NULL", "invalid", "42P13",
         diagnostic="postgresql.42P13"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT 1, 2'", "invalid", "42P13"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE sql BEGIN ATOMIC END", "invalid", "42P13"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT true + 1; SELECT 1'", "invalid", "42883"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE sql RETURN 1::bigint",
         call="SELECT f()", result="1", signature="f||int4|sql"),
    Case("CREATE FUNCTION f(x integer) RETURNS void LANGUAGE plpgsql AS $$BEGIN PERFORM x; END$$",
         call="SELECT f(5)", signature="f|int4|void|plpgsql"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN 1; END$$",
         call="SELECT f()", result="1", signature="f||int4|plpgsql"),
    Case("CREATE FUNCTION f(x int) RETURNS bigint LANGUAGE plpgsql AS $$BEGIN x := x + 1; RETURN $1; END$$",
         call="SELECT f(6)", result="7", signature="f|int4|int8|plpgsql"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN $1 := 4; RETURN x; END$$",
         call="SELECT f(7)", result="4", signature="f|int4|int4|plpgsql"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$DECLARE x int := 5; BEGIN RETURN f.x + x; END$$",
         call="SELECT f(7)", result="12", signature="f|int4|int4|plpgsql"),
    Case('CREATE FUNCTION f(x int) RETURNS text LANGUAGE plpgsql AS $$DECLARE "$1" text := \'local\'; '
         'BEGIN RETURN $1; END$$', call="SELECT f(6)", result="local", signature="f|int4|text|plpgsql"),
    Case("CREATE FUNCTION f(found int) RETURNS bool LANGUAGE plpgsql AS $$BEGIN RETURN f.found; END$$",
         call="SELECT f(9)", result="f", signature="f|int4|bool|plpgsql"),
    Case("CREATE FUNCTION f(found int) RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN $1; END$$",
         call="SELECT f(9)", result="9", signature="f|int4|int4|plpgsql"),
    Case("CREATE FUNCTION f(int) RETURNS int LANGUAGE plpgsql AS $$BEGIN IF $1 > 0 THEN RETURN NULL; "
         "ELSE RETURN $1; END IF; END$$", call="SELECT f(3) IS NULL, f(-4)", result="t|-4", signature="f|int4|int4|plpgsql"),
    Case("CREATE PROCEDURE f(x int) LANGUAGE plpgsql AS $$BEGIN x := 8; ASSERT $1 = 8; RETURN; END$$",
         call="CALL f(7)", signature="p|int4|void|plpgsql"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN; END$$", "invalid", "42601"),
    Case("CREATE FUNCTION f() RETURNS void LANGUAGE plpgsql AS $$BEGIN RETURN 9; END$$", "invalid", "42804"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN $2; END$$", "invalid",
         call="SELECT f(1)", call_state="42P02"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN true; END$$", "invalid", diagnostic="postgresql.22P02",
         call="SELECT f()", call_state="22P02"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN IF x > 0 THEN RETURN 1; END IF; END$$",
         "unsupported", call="SELECT f(0)", call_state="2F005"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$DECLARE n int := 0; BEGIN "
         "WHILE n < x LOOP n := n + 1; CONTINUE WHEN n = 2; EXIT WHEN n = 4; END LOOP; RETURN n; END$$",
         call="SELECT f(1), f(7)", result="1|4", signature="f|int4|int4|plpgsql"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$DECLARE n int := 0; BEGIN "
         "<<again>> LOOP n := n + 1; LOOP CONTINUE again WHEN n < 3; EXIT again; END LOOP; END LOOP again; "
         "RETURN n; END$$", call="SELECT f()", result="3", signature="f||int4|plpgsql"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN LOOP "
         "IF x < 0 THEN RETURN 1; ELSIF x = 0 THEN RETURN 2; ELSEIF x = 1 THEN RETURN 3; ELSE RETURN 4; END IF; "
         "END LOOP; END$$", call="SELECT f(-2), f(0), f(1), f(9)", result="1|2|3|4", signature="f|int4|int4|plpgsql"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN <<again>> LOOP <<again>> LOOP "
         "EXIT again; END LOOP; RETURN 7; END LOOP; END$$", call="SELECT f()", result="7", signature="f||int4|plpgsql"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN <<again>> LOOP LOOP EXIT again; END LOOP; "
         "RETURN 7; END LOOP; END$$", "invalid", diagnostic="postgresql.2F005", call="SELECT f()", call_state="2F005"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN WHILE x > 0 LOOP RETURN 7; "
         "END LOOP; END$$", "unsupported", call="SELECT f(0)", call_state="2F005"),
    Case("CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN <<again>> LOOP "
         "CONTINUE again WHEN x > 1; RETURN 7; END LOOP; END$$", call="SELECT f(0)", result="7", signature="f|int4|int4|plpgsql"),
    Case("CREATE FUNCTION f() RETURNS void LANGUAGE plpgsql AS $$BEGIN EXIT; END$$", "invalid", "42601"),
    Case("CREATE FUNCTION f() RETURNS void LANGUAGE plpgsql AS $$BEGIN LOOP CONTINUE missing; END LOOP; END$$",
         "invalid", "42601"),
    Case("CREATE FUNCTION f() RETURNS void LANGUAGE plpgsql AS $$BEGIN EXIT f; END$$", "invalid", diagnostic="postgresql.2F005",
         call="SELECT f()", call_state="2F005"),
    Case("CREATE FUNCTION f(x char) RETURNS text LANGUAGE sql RETURN x",
         call="SELECT f('postgres'::pg_catalog.bpchar)", result="postgres", signature="f|bpchar|text|sql"),
    Case("CREATE FUNCTION f(x integer, x integer) RETURNS integer LANGUAGE sql RETURN 1",
         "invalid", "42P13", diagnostic="postgresql.42P13"),
    Case("CREATE FUNCTION f() RETURNS trigger LANGUAGE sql AS 'SELECT 1'",
         "invalid", "42P13", diagnostic="postgresql.42P13"),
]


RAW_ERRORS = [
    Case("CREATE FUNCTION f(x integer) RETURNS int LANGUAGE sql AS $$SELECT ?$$", "invalid", "42601",
         profile="sqlean-pg16-language-routines-v0.1", diagnostic="routine.sql_body_syntax"),
    Case("CREATE FUNCTION f(x integer) RETURNS int LANGUAGE sql RETURN ?", "parse-error", "42601"),
    Case("CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN <<one>> LOOP RETURN 1; "
         "END LOOP two; END$$", "unsupported", "42601",
         profile="sqlean-pg16-language-routines-v0.1", diagnostic="language_routine.catalog"),
]


def rendered(sql):
    proc = invoke(["--postgres"], stdin=sql)
    require(proc.returncode == 0 and not proc.stderr and proc.stdout.strip(), f"{sql}: {proc.stderr}")
    return proc.stdout.strip()


def check_static(case, sql):
    proc = invoke(["--assurance", "contract", "--schema", str(BASIC_SCHEMA)], stdin=sql)
    if case.status == "parse-error":
        require(proc.returncode == 1 and not proc.stdout and proc.stderr.startswith("parse error:"),
                f"{sql}: {proc.stderr or proc.stdout}")
        return
    payload = strict_json(proc.stdout)
    require(not proc.stderr and proc.returncode == EXIT_CODES[case.status] and payload["status"] == case.status
            and payload["profile"] == case.profile, f"{sql}: {payload}")
    if case.diagnostic:
        require(payload["diagnostic"]["code"] == case.diagnostic, f"{sql}: {payload}")
    if case.status == "valid":
        require(payload["evidence"] == "declarative-derivation" and payload["outputColumns"] == []
                and payload["externalConditions"] and "catalogUnchanged" not in payload, f"{sql}: {payload}")
    else:
        require(payload["evidence"] == "none" and payload["diagnostic"]["code"], f"{sql}: {payload}")

    if case.status == "unsupported" and case.call_state == "2F005":
        # Absence of a return depends on the actual entry values.
        inputs = {"SELECT f(0)": [0], "SELECT f(ARRAY[]::int[])": [[]]}[case.call]
        with TemporaryDirectory() as directory:
            path = Path(directory) / "entry.json"
            path.write_text(json.dumps({**json.loads(BASIC_SCHEMA.read_text()), "routineInvocationArguments": inputs}))
            for tier, status in [("contract", "invalid"), ("checked", "rejected")]:
                result = invoke(["--assurance", tier, "--schema", str(path)], stdin=sql)
                response = strict_json(result.stdout)
                evidence = response["invocationFlow"]
                require(result.returncode == EXIT_CODES[status] and response["status"] == status
                        and response["diagnostic"]["code"] == "postgresql.2F005"
                        and evidence["arguments"] == inputs and evidence["outcome"] == "fallthrough"
                        and evidence["entryFlowCompared"] is True
                        and response["creationAssurance"]["status"] == "unsupported", (sql, response))


def native(psql, sources):
    commands = ["BEGIN;", "CREATE SCHEMA sqlean_routine;", "SET LOCAL search_path=sqlean_routine,pg_catalog;",
                "SET LOCAL statement_timeout='5s';", "SET LOCAL check_function_bodies=on;",
                *table_setup(json.loads(BASIC_SCHEMA.read_text()), False),
                "ALTER TABLE users ALTER COLUMN age SET DEFAULT 19;",
                "INSERT INTO users (id,age,name,city) VALUES (100,19,'A','B');",
                "CREATE FUNCTION pg_temp.routine_state(q text) RETURNS text LANGUAGE plpgsql AS $$"
                "BEGIN EXECUTE q; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END$$;"]
    expected = []
    for idx, (case, sql) in enumerate(sources):
        label = f"routine-{idx}"
        commands.extend(["SAVEPOINT test_case;", "\\echo " + label, "SELECT pg_temp.routine_state(" + sql_literal(sql) + ");"])
        expected.extend([label, case.state])
        if case.status == "valid":
            commands += ["SELECT prokind, (SELECT string_agg(t.typname, ',' ORDER BY i) "
                         "FROM unnest(p.proargtypes) WITH ORDINALITY a(oid,i) JOIN pg_type t ON t.oid=a.oid), "
                         "r.typname, l.lanname, p.proretset FROM pg_proc p JOIN pg_type r ON r.oid=p.prorettype "
                         "JOIN pg_language l ON l.oid=p.prolang WHERE p.pronamespace='sqlean_routine'::regnamespace "
                         "AND p.proname='f';", case.call + ";"]
            expected.append(case.signature + ("|t" if case.returns_set else "|f"))
            if case.call.startswith("SELECT"):
                expected.append(case.result)
        elif case.call_state:
            commands.append("SELECT pg_temp.routine_state(" + sql_literal(case.call) + ");")
            expected.append(case.call_state)
        commands.append("ROLLBACK TO SAVEPOINT test_case;")
    commands.append("ROLLBACK;")
    output = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(commands)).stdout.splitlines()
    require(output == expected, f"routine replay mismatch: {[(a,b) for a,b in zip(output,expected) if a!=b][:4]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    sources = [(case, sql) for case in CASES for sql in (case.sql, rendered(case.sql))]
    sources.extend((case, case.sql) for case in RAW_ERRORS)
    for case, sql in sources:
        check_static(case, sql)
    with connection(args) as psql:
        version = int(run([*psql, "-XAtc", "SHOW server_version_num"]).stdout.strip())
        require(160000 <= version < 170000, f"PostgreSQL 16 required: {version}")
        native(psql, sources)
    valid = sum(case.status == "valid" for case, _ in sources)
    print(f"PASS: {len(CASES) + len(RAW_ERRORS)} routine cases, {len(sources)} original/canonical SQLSTATEs, "
          f"{valid} signatures and calls on PostgreSQL {version}")


if __name__ == "__main__":
    main()
