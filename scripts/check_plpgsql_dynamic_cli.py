#!/usr/bin/env python3
"""Check PL/pgSQL dynamic SQL templates against PostgreSQL at creation and invocation."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import tempfile

from check_assurance_cli import invoke
from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


@dataclass(frozen=True)
class CallError:
    state: str


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()

    def scalar(commands, expected, status="valid", code=None, declarations="v int; n int := 5;"):
        return (function("", "int", f"DECLARE {declarations} BEGIN {commands} END"),
                "SELECT f()", expected, status, code)

    def sets(command, expected, typ="int", status="valid", code=None):
        return (function("", "SETOF "+typ, "BEGIN "+command+" END"),
                "SELECT string_agg(x::text,',' ORDER BY x) FROM f() x", expected, status, code)

    cases = [
        scalar("EXECUTE 'SELECT $2+$1' USING n,2 INTO STRICT v; RETURN v;", "7"),
        scalar("EXECUTE 'SELECT $1' INTO v USING 3,42; RETURN v;", "3"),
        scalar("EXECUTE 'SELECT $1::int' INTO v USING '12'; RETURN v;", "12"),
        scalar("EXECUTE 'SELECT $1::int' INTO v USING NULL; IF v IS NULL THEN RETURN 9; END IF; RETURN 0;", "9"),
        scalar("EXECUTE 'SELECT id FROM samples WHERE id=$1' INTO STRICT v USING 2; RETURN v;", "2"),
        scalar("EXECUTE 'SELECT id FROM samples ORDER BY id' INTO v; IF NOT found THEN RETURN v; END IF; RETURN 0;", "1"),
        scalar("EXECUTE 'SELECT id FROM samples WHERE false' INTO v; IF v IS NULL THEN RETURN 8; END IF; RETURN 0;", "8"),
        scalar("EXECUTE 'UPDATE samples SET id=id RETURNING id' INTO v; IF v IN (1,2,3) THEN RETURN 1; END IF; RETURN 0;", "1"),
        scalar("EXECUTE 'INSERT INTO samples VALUES ($1)' USING n; GET DIAGNOSTICS count_ = ROW_COUNT; IF count_=1 THEN RETURN 1; END IF; RETURN 0;", "1", declarations="n int := 5; count_ bigint;"),
        scalar("EXECUTE 'DELETE FROM samples WHERE id=$1 RETURNING id' INTO STRICT v USING 2; RETURN v;", "2"),
        scalar("EXECUTE 'SELECT id AS k FROM samples WHERE id=$1' INTO v USING 2; RETURN v.k;", "2", declarations="v RECORD;"),
        scalar("FOR v IN EXECUTE 'SELECT id FROM samples WHERE id < $1' USING 3 LOOP n:=n+v; END LOOP; RETURN n;", "8"),
        scalar("FOR v IN EXECUTE 'UPDATE samples SET id=id RETURNING id' LOOP n:=n+v; END LOOP; RETURN n;", "11"),
        scalar("FOR r IN EXECUTE 'SELECT id AS k FROM samples WHERE false' LOOP RETURN 0; END LOOP; IF r.k IS NULL THEN RETURN 7; END IF; RETURN 0;", "7", declarations="r RECORD;"),
        sets("RETURN QUERY EXECUTE 'SELECT id FROM samples WHERE id > $1' USING 1;", "2,3"),
        sets("RETURN QUERY EXECUTE 'UPDATE samples SET id=id WHERE id=$1 RETURNING id' USING 2;", "2"),
        sets("RETURN QUERY EXECUTE 'SELECT $1' USING 'hello';", "hello", typ="text"),
        scalar("EXECUTE 'SELECT id FROM samples' INTO STRICT v; RETURN v;", CallError("P0003")),
        scalar("EXECUTE 'SELECT id FROM samples WHERE false' INTO STRICT v; RETURN v;", CallError("P0002")),
        scalar("EXECUTE 'UPDATE samples SET id=id' INTO v; RETURN v;", CallError("42601"), "invalid", "postgresql.42601"),
        sets("RETURN QUERY EXECUTE 'UPDATE samples SET id=id';", CallError("42601"), status="invalid", code="postgresql.42601"),
        sets("RETURN QUERY EXECUTE 'SELECT true';", CallError("42804"), status="invalid", code="plpgsql_dynamic_result"),
        scalar("EXECUTE 'SELECT n' INTO v; RETURN v;", CallError("42703"), "invalid"),
        scalar("EXECUTE 'SELECT $2' INTO v USING n; RETURN v;", CallError("42P02"), "invalid"),
        scalar("EXECUTE sql INTO v; RETURN v;", "1", "valid", None, "v int; sql text := 'SELECT 1';"),
        scalar("EXECUTE format('SELECT %s', n) INTO v; RETURN v;", "5"),
        scalar("EXECUTE pg_catalog.format('SELECT %s + 1', n) INTO v; RETURN v;", "6"),
        scalar("EXECUTE format('SELECT 2; SELECT %s', n) INTO v; RETURN v;", "5"),
        scalar("EXECUTE format('SELECT %s + %s', n,n) INTO v; RETURN v;", "10"),
        scalar("n := 11; EXECUTE format('SELECT %s', n) INTO v; RETURN v;", "11"),
        scalar("FOR v IN EXECUTE sql LOOP RETURN v; END LOOP; RETURN 0;", "7", "valid", None, "v int; sql text := 'SELECT 7';"),
        (function("source text","SETOF int","BEGIN RETURN QUERY EXECUTE source; END"),"SELECT * FROM f('SELECT 4')",
         "4","unsupported","plpgsql_dynamic_sql"),
        (function("","SETOF words","DECLARE x varchar(3) := 'a'; BEGIN RETURN QUERY EXECUTE 'SELECT $1' USING x; END"),
         "SELECT * FROM f()",CallError("42804"),"invalid","plpgsql_dynamic_result"),
        (function("","SETOF words","DECLARE x varchar(3) := 'a'; BEGIN RETURN QUERY EXECUTE 'SELECT $1::varchar(3)' USING x; END"),
         "SELECT v FROM f()","a","valid",None),
        scalar("EXECUTE ''; RETURN n;", "5"),
        scalar("EXECUTE ' ; ; /* outer /* nested */ */ -- done' USING n; RETURN n;", "5"),
        scalar("EXECUTE '-- ignore\n; /* */' USING n / 0; RETURN n;", CallError("22012")),
        scalar("EXECUTE '/* unclosed'; RETURN n;", CallError("42601"), "invalid", "postgresql.42601"),
        scalar("EXECUTE '/* comment */ SELECT 1; SELECT 9' INTO v; RETURN v;", "9"),
        scalar("EXECUTE '' INTO v; RETURN v;", CallError("42601"), "invalid", "postgresql.42601"),
        scalar("FOR v IN EXECUTE ';' LOOP RETURN v; END LOOP; RETURN 0;", CallError("42P11"),
               "invalid", "postgresql.42P11"),
        scalar("OPEN c FOR EXECUTE ''; RETURN 1;", CallError("42P11"), "invalid", "postgresql.42P11",
               "c refcursor;"),
        sets("RETURN QUERY EXECUTE ' ;';", CallError("42601"), status="invalid", code="postgresql.42601"),
        # SELECT INTO *inside* a dynamic SQL string creates a relation. SPI
        # checks the child first, then distinguishes execution modes.
        sets("RETURN QUERY EXECUTE 'select 10 into no_such_table';", CallError("42601"),
             status="invalid", code="postgresql.42601"),
        sets("RETURN QUERY EXECUTE 'SELECT id INTO foo FROM absent';", CallError("42P01"),
             status="invalid", code="relation_binding"),
        scalar("EXECUTE 'SELECT $1 INTO foo' USING n; RETURN n;", CallError("0A000"),
               "invalid", "postgresql.0A000"),
        scalar("EXECUTE 'SELECT id INTO foo FROM samples' INTO v; RETURN v;", CallError("0A000"),
               "invalid", "postgresql.0A000"),
        scalar("FOR v IN EXECUTE 'SELECT 1 INTO foo' LOOP NULL; END LOOP; RETURN v;",
               CallError("42P11"), "invalid", "postgresql.42P11"),
        scalar("OPEN c FOR EXECUTE 'SELECT 1 INTO foo'; RETURN 1;", CallError("42P11"),
               "invalid", "postgresql.42P11", "c refcursor;"),
        scalar("EXECUTE NULL; RETURN 1;", CallError("22004"), "invalid", "postgresql.22004"),
        scalar("FOR v IN EXECUTE NULL LOOP RETURN v; END LOOP; RETURN 0;", CallError("22004"),
               "invalid", "postgresql.22004"),
        sets("RETURN QUERY EXECUTE NULL;", CallError("22004"), status="invalid", code="postgresql.22004"),
        scalar("EXECUTE 'bad sql'; RETURN 1;", CallError("42601"), "invalid", "postgresql.42601"),
        scalar("EXECUTE 'SELECT 1; SELECT 2' INTO v; RETURN v;", "2"),
        scalar("EXECUTE '; ; /* empty */ SELECT 42; ;' INTO v; RETURN v;", "42"),
        scalar("EXECUTE 'SELECT ?' INTO v; RETURN v;", CallError("42601"), "invalid", "postgresql.42601"),
        scalar("EXECUTE 'SELECT ''semi;colon''; SELECT 3::int' INTO v; RETURN v;", "3"),
        scalar("EXECUTE 'SELECT ''é''; ; /* ; */ SELECT 7; ;' INTO v; RETURN v;", "7"),
        scalar("EXECUTE 'SELECT true; SELECT $2; SELECT $1+$2' INTO STRICT v USING n,3; RETURN v;", "8"),
        scalar("EXECUTE 'SELECT 1; SELECT 2' INTO STRICT v; RETURN v;", "2"),
        scalar("EXECUTE 'INSERT INTO samples VALUES (5); SELECT id FROM samples WHERE id=5' INTO v; RETURN v;", "5"),
        scalar("EXECUTE 'UPDATE samples SET id=7; DELETE FROM samples WHERE id=7'; RETURN 9;", "9"),
        scalar("EXECUTE 'SELECT 2; INSERT INTO samples VALUES (5)' INTO v; RETURN v;",
               CallError("42601"), "invalid", "postgresql.42601"),
        scalar("EXECUTE 'SELECT missing; SELECT 9' INTO v; RETURN v;", CallError("42703"), "invalid", "column_binding"),
        scalar("EXECUTE 'SELECT 1; SELECT $2' USING 7; RETURN v;", CallError("42P02"), "invalid", "parameter_binding"),
        scalar("EXECUTE 'SELECT 1; SELECT (' INTO v; RETURN v;", CallError("42601"), "invalid", "postgresql.42601"),
        scalar("EXECUTE 'SELECT 1; /* never closed' INTO v; RETURN v;", CallError("42601"), "invalid", "postgresql.42601"),
        scalar("FOR v IN EXECUTE 'SELECT 1; SELECT 2' LOOP RETURN v; END LOOP; RETURN 0;",
               CallError("42P11"), "invalid", "postgresql.42P11"),
        scalar("FOR v IN EXECUTE 'SELECT 1; SELECT missing' LOOP RETURN v; END LOOP; RETURN 0;",
               CallError("42703"), "invalid", "column_binding"),
        scalar("OPEN c FOR EXECUTE 'SELECT 1; SELECT 2'; RETURN v;", CallError("42P11"), "invalid",
               "postgresql.42P11", "c refcursor; v int;"),
        sets("RETURN QUERY EXECUTE 'SELECT 1; SELECT 2';", "1,2"),
        sets("RETURN QUERY EXECUTE 'SELECT $1; SELECT $2; SELECT $1+$2' USING 4,5;", "4,5,9"),
        sets("RETURN QUERY EXECUTE 'SELECT true; SELECT 2';", CallError("42804"),
             status="invalid", code="plpgsql_dynamic_result"),
        sets("RETURN QUERY EXECUTE 'SELECT 1; SELECT true';", CallError("42804"),
             status="invalid", code="plpgsql_dynamic_result"),
        sets("RETURN QUERY EXECUTE 'SELECT 1; UPDATE samples SET id=1';", CallError("42601"),
             status="invalid", code="postgresql.42601"),
        sets("RETURN QUERY EXECUTE 'UPDATE samples SET id=1; SELECT 1';", CallError("42601"),
             status="invalid", code="postgresql.42601"),
    ]
    with connection(args) as psql, tempfile.TemporaryDirectory() as temp:
        path = Path(temp)/"tables.json"
        path.write_text(json.dumps({"tables":[{"schema":"public","name":"samples","exposeUnqualified":True,
            "columns":[{"name":"id","type":"int","nullable":False}]},
            {"schema":"public","name":"words","exposeUnqualified":True,"columns":[{"name":"v","type":"varchar(3)","nullable":True}]}]}))
        version = int(native(psql,"SHOW server_version_num"))
        assert version//10000 == 16
        native(psql,"CREATE TABLE samples(id int NOT NULL); CREATE TABLE words(v varchar(3))")
        for sql, call, expected, status, code in cases:
            for form in (sql,canonical(sql)):
                report(path,form,status,code)
                native(psql,"TRUNCATE samples; INSERT INTO samples VALUES (1),(2),(3); DROP FUNCTION IF EXISTS f(); DROP FUNCTION IF EXISTS f(text)")
                native(psql,form)
                if isinstance(expected,CallError):
                    native(psql,call,expected.state)
                else:
                    assert (got:=native(psql,call)) == expected,(sql,expected,got)
        native(psql,"DROP FUNCTION IF EXISTS f(); DROP FUNCTION IF EXISTS f(text)")
        for do in [True,False]:
            block = "BEGIN EXECUTE 'INSERT INTO samples VALUES ($1)' USING 8; END"
            sql = ("DO $$"+block+"$$") if do else ("CREATE PROCEDURE proc() LANGUAGE plpgsql AS $$"+block+"$$")
            for form in (sql, canonical(sql)):
                report(path,form)
                native(psql,"TRUNCATE samples; DROP PROCEDURE IF EXISTS proc()")
                native(psql,form)
                if not do:
                    native(psql,"CALL proc()")
                assert native(psql,"SELECT id FROM samples") == "8"
        for bad in ["EXECUTE 'SELECT 1' INTO v INTO v;", "EXECUTE 'SELECT 1' USING 1 USING 2;"]:
            sql=function("", "int","DECLARE v int; BEGIN "+bad+" RETURN v; END")
            assert invoke(["--postgres"],stdin=sql).returncode != 0
            native(psql,sql,"42601")
    print(f"Passed {len(cases)} original/canonical dynamic SQL routine cases plus DO and procedure side effects and two syntax controls on PostgreSQL {version}.")


if __name__ == "__main__":
    main()
