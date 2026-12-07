#!/usr/bin/env python3
"""Compare PostgreSQL zero-field SELECT descriptors and row counts on original and rendered SQL."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection


# Zero fields and zero rows are independent. Each pair supplies a row count.
POSITIVE = [
    ("SELECT",1), ("SELECT ALL",1), ("SELECT WHERE FALSE",0), ("SELECT LIMIT 0",0),
    ("SELECT FROM z",3), ("TABLE z",3), ("SELECT z.* FROM z",3),
    ("SELECT FROM z a CROSS JOIN z b",9),
    ("SELECT * FROM (SELECT)",1), ("SELECT x.* FROM (SELECT) AS x",1),
    ("WITH x AS (SELECT FROM z) SELECT * FROM x",3),
    ("SELECT UNION ALL SELECT",2), ("SELECT UNION SELECT",1),
    ("SELECT INTERSECT SELECT",1), ("SELECT EXCEPT SELECT",0),
    ("SELECT WHERE FALSE EXCEPT ALL SELECT",0),
]
INVALID = [
    ("SELECT *","42601"), ("SELECT DISTINCT * FROM z","42601"),
    ("SELECT x.* FROM z AS y","42P01"), ("SELECT FROM z a CROSS JOIN z a","42712"),
    ("SELECT UNION SELECT 1","42601"), ("SELECT FROM z ORDER BY 1","42P10"),
    ("SELECT (SELECT)","42601"),
]
UNPARSABLE = ["SELECT DISTINCT", "SELECT DISTINCT ON (1) FROM z", "SELECT ,", "SELECT 1, FROM z"]


def result(schema, sql):
    proc=invoke(["--assurance","contract","--schema",str(schema)],stdin=sql)
    assert proc.stdout,(sql,proc.stderr)
    record=json.loads(proc.stdout)
    assert proc.returncode==EXIT_CODES[record["status"]],(sql,record)
    return record


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    with connection(args) as psql, TemporaryDirectory() as directory:
        native(psql,"CREATE TABLE z(); INSERT INTO z DEFAULT VALUES; INSERT INTO z DEFAULT VALUES; INSERT INTO z DEFAULT VALUES;")
        schema=Path(directory)/"zero.json"
        schema.write_text(json.dumps({"tables":[{"name":"z","columns":[]}]}))
        for source,count in POSITIVE:
            for sql in (source,canonical(source).rstrip(";")):
                r=result(schema,sql)
                assert (r["status"],r.get("outputColumns"),r.get("outputCollations"))==("valid",[],[]),(sql,r)
                observed=native(psql,"CREATE TEMP TABLE observed AS "+sql+"; SELECT "
                    "(SELECT count(*) FROM pg_attribute WHERE attrelid='observed'::regclass AND attnum>0 AND NOT attisdropped),"
                    "(SELECT count(*) FROM observed)")
                assert observed==f"0|{count}",(sql,observed)
        for source,state in INVALID:
            for sql in (source,canonical(source)):
                r=result(schema,sql)
                assert r["status"]=="invalid",(sql,r)
                native(psql,sql,state)
        for sql in UNPARSABLE:
            assert invoke(["--assurance","syntax"],stdin=sql).returncode==1,sql
            native(psql,sql,"42601")
        sqlite=invoke(["--render-assurance","sqlite"],stdin="SELECT")
        assert json.loads(sqlite.stdout)["diagnostic"]["code"]=="input.parse"
    print(f"PASS: {2*len(POSITIVE)} native zero-field descriptors and row counts, "
          f"{2*len(INVALID)} negative comparisons and {len(UNPARSABLE)} syntax rejections")


if __name__=="__main__":
    main()
