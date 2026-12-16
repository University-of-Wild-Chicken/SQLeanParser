#!/usr/bin/env python3
"""Check array assignment targets, types, runtime bounds and record fields on PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import tempfile

from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    src = {i: s for i, _, s in statements(SOURCE.read_text())}
    with connection(args) as pg, tempfile.TemporaryDirectory() as folder:
        assert int(native(pg, "SHOW server_version_num")) // 10000 == 16
        schema = Path(folder)/"catalog.json"
        schema.write_text(json.dumps({"tables":[{"schema":"public","name":"rtype","exposeUnqualified":True,
            "columns":[{"name":"id","type":"int","nullable":True},{"name":"ar","type":"text[]","nullable":True}]}]}))
        native(pg, "CREATE TABLE rtype(id int,ar text[]);"
                   "CREATE DOMAIN orderedarray AS int[] CHECK (VALUE[1] < VALUE[2]);")
        def ints(stmt, decl="a int[] := ARRAY[1,2,3];"):
            return function("", "integer[]", f"DECLARE {decl} BEGIN {stmt}; RETURN a; END")
        def run(source, call, expected, status="valid", diag=None, state=None):
            for ddl in (source, canonical(source)):
                report(schema, ddl, status, diag)
                native(pg, "BEGIN;" + ddl + ";ROLLBACK")
                observed = native(pg, "BEGIN;" + ddl + ";" + call + ";ROLLBACK", state)
                if state is None:
                    assert observed == expected, (source, observed, expected)
        for instr, expected in [
            ("a[2] := NULL", "{1,NULL,3}"), ("a[-1] = 5", "[-1:3]={5,NULL,1,2,3}"),
            ("a[(SELECT 2)] := (SELECT 9)", "{1,9,3}"), ("a[0.6] := 7", "{7,2,3}"),
            ("a[2:] := ARRAY[9,8]", "{1,9,8}"), ("a[:2] := ARRAY[9,8]", "{9,8,3}"),
            ("a[1:2] := NULL", "{1,2,3}"), ("a['2'] := 6", "{1,6,3}")]:
            run(ints(instr), "SELECT f()", expected)
        run(ints("a[1] := 8", "a int[];"), "SELECT f()", "{8}")
        run(function("int[]", "int[]", "BEGIN $1[1] := 8; RETURN $1; END"),
            "SELECT f(ARRAY[1,2])", "{8,2}")
        run(function("", "int[]", '''DECLARE "$01" int[] := ARRAY[1,2]; BEGIN "$01"[2] := 6; RETURN "$01"; END'''),
            "SELECT f()", "{1,6}")
        run(function("", "int[]", '''<<blk>> DECLARE a int[]:=ARRAY[1,2]; BEGIN
            DECLARE a int[]:=ARRAY[7]; BEGIN blk.a[2]:=5; END; RETURN a; END blk'''), "SELECT f()", "{1,5}")
        run(function("", "text[]", """DECLARE r rtype%ROWTYPE; BEGIN r.ar[2]:='added'; RETURN r.ar; END"""),
            "SELECT f()", "[2:2]={added}")
        run(function("", "text[]", """DECLARE r RECORD; BEGIN
            SELECT ARRAY['a','b'] AS ar INTO r; r.ar[2]:='changed'; RETURN r.ar; END"""),
            "SELECT f()", "{a,changed}")
        run(src[703], "SELECT nonsimple_expr_test()", "{{foo,fool},{baz,quux}}")
        run(src[809], "SELECT arrayassign1()", "{foo,replace,baz}")
        # A typed record field still needs the array input grammar. CREATE succeeds,
        # but first use of the composite cast rejects the malformed array.
        run(src[809].replace("{foo,bar,baz}", "invalid-array"), "SELECT arrayassign1()", None,
            "unsupported", "plpgsql_assignment_cast", "22P02")
        run(src[815], "SELECT testoa(1,3,5)", "{1,5}", "unsupported")
        for instr, expected in [
            ("a[NULL] := 1","22004"), ("a[1:3] := ARRAY[4,5]","2202E"),
            ("a[1][1] := 5","2202E")]:
            run(ints(instr),"SELECT f()",None,state=expected)
        run(ints("a['no_int'] := 7"), "SELECT f()", None, "invalid", "postgresql.22P02", "22P02")
        run(ints("a[true] := 1"),"SELECT f()",None,"invalid","postgresql.42804","42804")
        run(ints("a[1][2][3][4][5][6][7] := 1"), "SELECT f()", None,"invalid","postgresql.54000","54000")
        # SELECT expression bounds and PL store bounds transform left
        # to right before applying the SQL-array dimension limit.
        for suffix, expected in [
            ("[7]", "54000"), ("[1:2]", "54000"), ("[true]", "42804"),
            ("['bad']", "22P02"), ("['2147483648']", "22003"), ("[NULL]", "54000"),
            ("['x':true]", "22P02"), ("[true:'x']", "42804"), ("[7][true]", "42804"),
        ]:
            path = "a[1][2][3][4][5][6]" + suffix
            for action in [path + " := 1", "PERFORM " + path, "PERFORM (ARRAY[1])" + path[1:]]:
                run(ints(action), "SELECT f()", None, "invalid", "postgresql." + expected, expected)
            block = "DO $$DECLARE a int[] := ARRAY[1]; x int; BEGIN x:=" + path + "; END$$"
            for sql in (block, canonical(block)):
                report(schema, sql, "invalid", "postgresql." + expected)
                native(pg, "BEGIN;" + sql + ";ROLLBACK", expected)
        # PL parses the source expression before transforming destination
        # bounds. A malformed RHS cast is earlier than either rejection.
        for bound in ["[7]", "[true]"]:
            run(ints("a[1][2][3][4][5][6]" + bound + " := 'oops'::int"), "SELECT f()", None,
                "invalid", "postgresql.22P02", "22P02")
        for action in ["a[1][1][1][1][1][1][bad()] := 1", "PERFORM a[1][1][1][1][1][1][bad()]"]:
            run(ints(action), "SELECT f()", None, "unsupported", state="42883")
        bad = ints("a[1] := 2","a CONSTANT int[] := ARRAY[1];")
        for ddl in (bad, canonical(bad)):
            report(schema, ddl, "invalid", "plpgsql_constant")
            native(pg, ddl, "22005")
        missing = function("", "text[]", "DECLARE r rtype%ROWTYPE; BEGIN r.missing[2] := 'x'; RETURN r.ar; END")
        run(missing,"SELECT f()",None,"invalid","postgresql.42703","42703")
        run(src[815], "SELECT testoa(1,3,0)",None,"unsupported",state="23514")
    print("PostgreSQL 16 matched indexed and sliced PL assignments, three original bodies, record fields and deferred bounds/domain cases")


if __name__ == "__main__":
    main()
