#!/usr/bin/env python3
"""Check the upstream polymorphic FOREACH with an actual PostgreSQL composite descriptor."""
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
    return re.findall(r"(?m)^NOTICE:  (x = .*)$",result.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args = parser.parse_args()
    src = next(s for i,_,s in statements(SOURCE.read_text()) if i == 800)
    with connection(args) as pg, tempfile.TemporaryDirectory() as tmp:
        assert int(native(pg,"SHOW server_version_num")) // 10000 == 16
        native(pg, "CREATE TYPE xy_tuple AS (x integer, y integer)")
        invoke = "SELECT foreach_test("
        info = json.loads(native(pg,DESCRIPTOR))
        path = Path(tmp)/"schema.json"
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
    print("PostgreSQL 16 matched 1D and 2D FOREACH, nullable composite fields, empty arrays, and deferred 22004/42804; checked the emitted pg_type/pg_attribute descriptor")


if __name__ == "__main__":
    main()
