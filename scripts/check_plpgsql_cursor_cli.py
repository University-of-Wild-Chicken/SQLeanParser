#!/usr/bin/env python3
"""Compare static bound cursor checking, CREATE FUNCTION and invocation on PostgreSQL 16."""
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
    sqlstate: str


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    standard = "SELECT id FROM samples WHERE id>=n ORDER BY id"
    empty = "SELECT id FROM samples WHERE false"
    def body(stmts, q=standard, scroll="SCROLL"):
        return function("", "integer", f"DECLARE n int := 1; c {scroll} CURSOR FOR {q}; "
                        "v int; a int := 0; nn int NOT NULL := 0; BEGIN " + stmts + " END")
    # A missing cursor, a wrong variable type and a many-row FETCH fail at CREATE.
    # A table or record-field lookup, portal availability and scrollability are deferred.
    cases = [
        (body("OPEN c; FETCH LAST FROM c INTO v; a:=v; MOVE BACKWARD ALL FROM c; FETCH c INTO v; CLOSE c; RETURN a*10+v;"), "valid", None, None, "31"),
        (body("DECLARE n int := 20; BEGIN OPEN c; FETCH c INTO v; CLOSE c; END; RETURN v;"), "valid", None, None, "1"),
        (body("<<rows>> FOR r IN c LOOP CONTINUE rows WHEN r.id=2; a:=a+r.id; END LOOP; RETURN a;"), "valid", None, None, "4"),
        (body("FOR r IN c LOOP RETURN r.id; END LOOP; IF NOT found THEN RETURN 7; END IF; RETURN 0;",empty), "valid", None, None, "7"),
        (body("OPEN c; FETCH c INTO v; IF v IS NULL AND NOT found THEN RETURN 8; END IF; RETURN v;",empty), "valid", None, None, "8"),
        (body("OPEN c; MOVE LAST FROM c; FETCH PRIOR FROM c INTO v; RETURN v;"), "valid", None, None, "2"),
        (body("OPEN c; FETCH ABSOLUTE n+1 IN c INTO v; CLOSE c; OPEN c; MOVE 2 FROM c; FETCH c INTO a; RETURN v*10+a;"), "valid", None, None, "23"),
        (body("OPEN c; OPEN c; RETURN 1;"), "valid", None, None, CallError("42P03")),
        (body("FETCH c INTO v; RETURN v;"), "valid", None, None, CallError("22004")),
        (body("FOR r IN c LOOP EXIT; END LOOP; CLOSE c; RETURN 1;"), "valid", None, None, CallError("22004")),
        (body("OPEN c; CLOSE c; FOR r IN c LOOP EXIT; END LOOP; CLOSE c; RETURN 1;"), "valid", None, None, CallError("34000")),
        (body("OPEN c; CLOSE c; CLOSE c; RETURN 1;"), "valid", None, None, CallError("34000")),
        (body("OPEN c; FETCH c INTO v; FETCH PRIOR FROM c INTO v; RETURN v;",scroll="NO SCROLL"), "valid", None, None, CallError("55000")),
        (body("OPEN c; FETCH c INTO nn; RETURN nn;", empty), "unsupported", "plpgsql_query_null", None, CallError("22004")),
        (body("OPEN c; FETCH c INTO v; RETURN v;", "SELECT id FROM absent"), "invalid", "relation_binding", None, CallError("42P01")),
        (body("FOR r IN c LOOP RETURN r.missing; END LOOP; RETURN 0;"), "invalid", "postgresql.42703", None, CallError("42703")),
        (body("OPEN c; FETCH FORWARD 1 FROM c INTO v; RETURN v;"), "invalid", "plpgsql_cursor_multifetch", "0A000", None),
        (body("OPEN v; RETURN v;"), "invalid", "plpgsql_cursor_type", "42804", None),
        (body("OPEN unknowncursor; RETURN 1;"), "invalid", "postgresql.42601", "42601", None),
        (body("FOR r IN c LOOP RETURN r.id; END LOOP;", empty), "unsupported", "routine_plpgsql_fallthrough", None, CallError("2F005")),
        (function("","integer","DECLARE c CURSOR IS SELECT id AS code FROM samples ORDER BY id; "
                  "r int := 7; BEGIN FOR r IN c LOOP IF r.code=3 THEN EXIT; END IF; END LOOP; RETURN r; END"),
         "valid",None,None,"7"),
        (function("","SETOF integer","DECLARE c CURSOR FOR SELECT reading FROM samples ORDER BY id; "
                  "BEGIN FOR r IN c LOOP RETURN NEXT r.reading; END LOOP; END"),"valid",None,None,"{10,NULL,30}"),
        (function("","SETOF integer","DECLARE c CURSOR FOR SELECT id FROM samples ORDER BY id; "
                  "BEGIN FOR r IN c LOOP RETURN QUERY SELECT s.id FROM samples s WHERE s.id=r.id; END LOOP; END"),
         "valid",None,None,"{1,2,3}"),
    ]
    def parameterized(opening, projection="c.x*10+c.y"):
        return function("","integer","DECLARE x int := 9; c CURSOR(x int,y int) FOR SELECT " +
                        projection + "; v int; BEGIN " + opening + "; FETCH c INTO v; RETURN v; END")
    cases += [
        (parameterized("OPEN c(3,2)"), "valid",None,None,"32"),
        (parameterized("OPEN c(y:=x,x:=1)"), "valid",None,None,"19"),
        (parameterized("OPEN c(x:=1,2)"), "valid",None,None,"12"),
        (parameterized("OPEN c"),"invalid","plpgsql_cursor_arguments","42601",None),
        (parameterized("OPEN c(1)"),"invalid","plpgsql_cursor_arguments","42601",None),
        (parameterized("OPEN c(1,2,3)"),"invalid","plpgsql_cursor_arguments","42601",None),
        (parameterized("OPEN c(y:=1,2)"),"invalid","plpgsql_cursor_arguments","42601",None),
        (parameterized("OPEN c(z:=1,2)"),"invalid","plpgsql_cursor_arguments","42601",None),
        (parameterized("OPEN c('bad',1)"),"unsupported","plpgsql_assignment_cast",None,CallError("22P02")),
        (function("","integer","DECLARE c CURSOR(n int) FOR SELECT id FROM samples WHERE id>=c.n ORDER BY id; "
                  "a int := 0; BEGIN FOR r IN c(n:=2) LOOP a:=a+r.id; END LOOP; RETURN a; END"),
         "valid",None,None,"5"),
    ]
    with connection(args) as psql, tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "catalog.json"
        path.write_text(json.dumps({"tables":[{"name":"samples","columns":[
            {"name":"id","type":"int","nullable":False},{"name":"reading","type":"int","nullable":True}]}]}))
        version = int(native(psql,"SHOW server_version_num"))
        assert version // 10000 == 16
        native(psql,"CREATE TABLE samples(id int NOT NULL,reading int); INSERT INTO samples VALUES(1,10),(2,NULL),(3,30)")
        for sql,status,reason,create_error,outcome in cases:
            for spelling in (sql, canonical(sql)):
                report(path,spelling,status,reason)
                native(psql, "DROP FUNCTION IF EXISTS f();")
                native(psql, spelling,create_error)
                if create_error:
                    continue
                if isinstance(outcome, CallError):
                    native(psql,"SELECT * FROM f()",outcome.sqlstate)
                else:
                    call = "SELECT array_agg(x) FROM f() x" if "SETOF" in sql else "SELECT f()"
                    actual = native(psql,call)
                    assert actual == outcome, (sql,actual,outcome)
        do = "DO $$DECLARE c CURSOR FOR SELECT reading FROM samples ORDER BY id; v int; BEGIN " \
             "OPEN c; FETCH c INTO v; ASSERT v=10 AND found; FETCH c INTO v; " \
             "ASSERT v IS NULL AND found; CLOSE c; END$$"
        for spelling in (do, canonical(do)):
            assert report(path,spelling)["profile"] == "sqlean-pg16-plpgsql-block-v0.1"
            native(psql,spelling)
        procedure = ("CREATE PROCEDURE cursor_probe() LANGUAGE plpgsql AS $$DECLARE c CURSOR FOR SELECT id "
                     "FROM samples ORDER BY id; v int; BEGIN OPEN c; FETCH c INTO v; ASSERT v=1; CLOSE c; END$$")
        for spelling in (procedure, canonical(procedure)):
            report(path,spelling)
            native(psql,"BEGIN;"+spelling+";CALL cursor_probe();ROLLBACK;")
        malformed = body("OPEN c; FETCH NEXT c INTO v; RETURN v;")
        assert invoke(["--postgres"],stdin=malformed).returncode != 0
        native(psql, "DROP FUNCTION IF EXISTS f();")
        native(psql,malformed,"42601")
    print(f"Passed {len(cases)} original/canonical cursor cases on PostgreSQL {version}, checking creation "
          "separately from invocation, row fields, empty fetches, positions, reopen, a procedure, a DO block, and a syntax control.")


if __name__ == "__main__":
    main()
