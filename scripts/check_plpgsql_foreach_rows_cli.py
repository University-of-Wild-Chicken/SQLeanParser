#!/usr/bin/env python3
"""Check upstream polymorphic FOREACH on integer and composite arrays."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


DESCRIPTOR = """SELECT json_build_object('arrayOid',a.oid::bigint,'arrayElementOid',a.typelem::bigint,
  'elementOid',e.oid::bigint,'elementArrayOid',e.typarray::bigint,'elementKind',e.typtype::text,
  'schema',n.nspname,'name',e.typname,'relationOid',e.typrelid::bigint,'attributes',(SELECT json_agg(
   json_build_object('relationOid',attrelid::bigint,'number',attnum,'name',attname,'typeOid',atttypid::bigint,
                     'typmod',atttypmod,'collationOid',attcollation::bigint) ORDER BY attnum)
   FROM pg_attribute WHERE attrelid=e.typrelid AND attnum>0 AND NOT attisdropped))
   FROM pg_type a JOIN pg_type e ON e.oid=a.typelem JOIN pg_namespace n ON n.oid=e.typnamespace
   WHERE a.oid='xy_tuple[]'::regtype"""


def notices(pg, sql):
    result = subprocess.run([*pg,"-XAtq","-v","ON_ERROR_STOP=1"], input=sql, capture_output=True, text=True, timeout=30)
    assert result.returncode == 0, (sql,result.stderr)
    return re.findall(r"(?m)^NOTICE:  (.*)$",result.stderr)


def integer_arrays(pg, path, sources):
    """The call type fixes the element type. The value determines the slice bounds."""
    cases = [
        (3965, "ARRAY[1,2]", ["1", "2"], None),
        (3994, "ARRAY[1,2]", ["{1,2}"], "ARRAY[]::integer[]"),
        (4009, "ARRAY[[1,2]]", ["{{1,2}}"], "ARRAY[1,2]"),
    ]
    for line, actual, expected, too_shallow in cases:
        source = sources[line].rstrip(";")
        for sql in (source, canonical(source)):
            path.write_text('{"tables":[]}')
            report(path, sql, "unsupported", "routine_plpgsql_arguments")
            path.write_text(json.dumps({"tables": [], "routineInvocationTypes": ["text[]"]}))
            report(path, sql, "unsupported", "plpgsql_foreach_assignment")
            path.write_text(json.dumps({"tables": [], "routineInvocationTypes": ["integer[]"]}))
            report(path, sql)
            setup = f"BEGIN; {sql}; SELECT foreach_test("
            result = notices(pg, setup + actual + "); ROLLBACK;")
            assert result == expected, (line, result)
            native(pg, setup + "NULL::integer[]);", "22004")
            if too_shallow:
                native(pg, setup + too_shallow + ");", "2202E")
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args = parser.parse_args()
    sources = {line: sql for _, line, sql in statements(SOURCE.read_text())}
    src = sources[4043]
    with connection(args) as pg, tempfile.TemporaryDirectory() as tmp:
        assert int(native(pg,"SHOW server_version_num")) // 10000 == 16
        path = Path(tmp)/"schema.json"
        count = integer_arrays(pg, path, sources)
        native(pg, "CREATE TYPE xy_tuple AS (x integer, y integer)")
        invoke = "SELECT foreach_test("
        info = json.loads(native(pg,DESCRIPTOR))
        for spelling in (src,canonical(src)):
            path.write_text('{"tables":[]}')
            report(path,spelling,"unsupported")
            path.write_text(json.dumps(dict(tables=[],plpgsqlArrayInvocation=info)))
            report(path,spelling)
            native(pg,spelling)
            for expr,want in [("ARRAY[(10,20),(40,69),(35,78)]::xy_tuple[]",["x = 10, y = 20","x = 40, y = 69","x = 35, y = 78"]),
                              ("ARRAY[[(10,20),(40,69)],[(35,78),(88,76)]]::xy_tuple[]",
                               ["x = 10, y = 20","x = 40, y = 69","x = 35, y = 78","x = 88, y = 76"]),
                              ("ARRAY[NULL::xy_tuple,(5,NULL)::xy_tuple]",["x = <NULL>, y = <NULL>","x = 5, y = <NULL>"]),
                              ("ARRAY[]::xy_tuple[]",[]),("ARRAY[]::integer[]",[])]:
                assert notices(pg,invoke+expr+")") == want
            native(pg,invoke+"NULL::xy_tuple[])","22004")
            native(pg,invoke+"ARRAY[1,2])","42804")
            for bad in [dict(info,arrayElementOid=0),dict(info,attributes=list(reversed(info["attributes"])))]:
                path.write_text(json.dumps(dict(tables=[],plpgsqlArrayInvocation=bad)))
                report(path,spelling,"unsupported")
        path.write_text(json.dumps(dict(tables=[],plpgsqlArrayInvocation=info)))
        constant = src.replace("x int;","x constant int := 7;")
        report(path,constant,"invalid","plpgsql_constant")
        native(pg,constant,"22005")
    print(f"PostgreSQL 16 matched both spellings of {count} integer-array and one composite FOREACH body, "
          "including nullable fields, empty arrays, 22004/2202E/42804 and the pg_type/pg_attribute descriptor")


if __name__ == "__main__":
    main()
