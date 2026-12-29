#!/usr/bin/env python3
"""Check destination descriptors and SQLSTATE against PostgreSQL 16.15.

Only the reviewed CTAS and EXPLAIN pairs run, in a private cluster with
forced rollback. The oversized text projection is described without Bind.
"""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE
from check_initial_catalog_select_cli import direct
from check_initial_destinations_cli import initial
from check_initial_expressions_cli import typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PROFILE = "sqlean-pg16-initial-destination-analysis-v0.1"
REVIEWED = 'dee1ed7ab4529a3f1c2e314f92c48a0b7a910943dc4d2b66b155f9887abfef4a'
CASES = [
    ("CREATE TABLE outside_ct AS SELECT format('%I=r/%I',USER,'some_role')::aclitem", '42704'),
    ("CREATE TABLE outside_ct AS SELECT 'MAYBE'::information_schema.yes_or_no WITH NO DATA", '00000'),
    ("CREATE TEMP TABLE q AS SELECT oid FROM pg_class WHERE relname ~ '[bad]'", '00000'),
    ('CREATE TABLE q AS SELECT * FROM generate_series(100,150) i,generate_series(10,80) j', '00000'),
    ('CREATE TABLE q AS SELECT i FROM generate_series(1::bigint,3000) i', '00000'),
    ('CREATE TABLE q AS SELECT generate_series(1,3),generate_series(1,3500) AS g', '00000'),
    ('EXPLAIN CREATE MATERIALIZED VIEW v AS SELECT generate_series(1,3)', '00000'),
    ("CREATE TABLE no_claim AS SELECT '5:8:5,5'::pg_snapshot", '00000'),
    ("CREATE TABLE no_claim AS SELECT 'timestamp'::regtype", '00000'),
    ("CREATE TABLE no_claim AS SELECT 'made.up'::regtype", '3F000'),
    ("CREATE TABLE no_claim AS SELECT '127.1/24'::cidr", '00000'),
    ("CREATE TABLE no_claim AS SELECT '[2023-02-29,2023-02-01)'::daterange", '22008'),
    ('CREATE TABLE no_claim AS SELECT 2147483647+1 AS n', '22003'),
    ('CREATE TABLE no_claim AS SELECT 2/0 WHERE (1 = 2)', '22012'),
    ('CREATE TABLE no_claim AS SELECT i FROM generate_series(1,3,0) i WHERE i%2=1', '22023'),
    ("CREATE TABLE no_claim AS SELECT 'x'::char(2) UNION ALL SELECT 'y'::char(2) WITH NO DATA", '00000'),
    ('EXPLAIN CREATE TABLE no_claim AS SELECT 1/0 WHERE (1 = 2)', '22012'),
    ('EXPLAIN ANALYZE CREATE TABLE no_claim AS SELECT random()', '00000'),
    ('CREATE TABLE inf AS SELECT random() FROM generate_series(1,9,0)', '22023'),
    ('CREATE TABLE dup AS SELECT random(),random() FROM generate_series(1,2)', '42701'),
    ('CREATE TABLE absent AS SELECT bad FROM generate_series(1,65537) v', '42703'),
    ('CREATE TABLE astray AS SELECT z.v FROM generate_series(1,65537) v', '42P01'),
    ('CREATE TABLE filtered AS SELECT random() FROM generate_series(1,2) i WHERE i>1', '00000'),
    ('CREATE TABLE temp AS SELECT random() FROM generate_series(1,3) WITH NO DATA', '00000'),
    ('CREATE TABLE trial AS SELECT repeat(t.x::text,1073741824) AS p FROM generate_series(1,65537) t(x)', 'describe'),
    ('CREATE TABLE q AS SELECT * FROM generate_series(1, 3500) WITH ORDINALITY', '00000'),
    ("CREATE TABLE snaps AS SELECT '17:21:17,17,18,20,20'::pg_snapshot", '00000'),
    ("CREATE TABLE snapbad AS SELECT '17:21:19,19,18'::pg_snapshot", '22P02'),
    ("CREATE TABLE addr AS SELECT '10.192/10'::cidr", '00000'),
    ("CREATE TABLE bad_addr AS SELECT '10.193/10'::cidr", '22P02'),
    ("CREATE TABLE dt AS SELECT '[1900-02-29,2100-03-01)'::daterange", '22008'),
    ("CREATE TABLE abc AS SELECT 'time'::regtype", '00000'),
    ("CREATE TABLE missing AS SELECT 'unavailable_schema.missing'::regtype", '3F000'),
    ('CREATE TABLE roll AS SELECT 2147483646+2', '22003'),
    ('CREATE TABLE empty_div AS SELECT 7/0 WHERE 2=1', '22012'),
    ("CREATE TABLE fixed AS SELECT 'Bob'::char(10) UNION ALL SELECT 'Alice'::char(10) WITH NO DATA", '00000'),
    ('CREATE TABLE no_generate AS SELECT random() FROM generate_series(1,2,0) WITH NO DATA', '00000'),
    ('CREATE TABLE clash AS SELECT random(),random() FROM generate_series(1,2,0)', '42701'),
    ('CREATE TABLE cross_series AS SELECT * FROM generate_series(1,3) x,generate_series(1,3901) y', '00000'),
    ('CREATE TABLE ord AS SELECT * FROM generate_series(1,5000) WITH ORDINALITY AS s(i,n)', '00000'),
    ('CREATE TABLE nothing_here AS SELECT x FROM generate_series(1,30) y(z)', '42703'),
    ('CREATE TABLE nothing_else AS SELECT bad.x FROM generate_series(1,30) y(z)', '42P01'),
    ('CREATE TABLE guard AS SELECT random() FROM generate_series(1,3) i WHERE i>0', '00000'),
    ("CREATE TABLE cast_failure AS SELECT format('%I=r/%I',CURRENT_USER,'unheard_of_role')::aclitem", '42704'),
    ("CREATE TEMP TABLE present AS SELECT oid FROM pg_catalog.pg_class WHERE relname ~ '[xyz]'", '00000'),
    ('EXPLAIN CREATE MATERIALIZED VIEW mv AS SELECT pg_catalog.generate_series(10,50)', '00000'),
    ('EXPLAIN ANALYZE CREATE TABLE demo AS SELECT pg_catalog.random()', '00000'),
    ('EXPLAIN CREATE TABLE bad_math AS SELECT 9/0 WHERE 4=5', '22012'),
]


def descriptor(conn, data):
    rows = conn.execute("""
      SELECT CASE WHEN r.relnamespace=pg_my_temp_schema() THEN 'pg_temp' ELSE 'public' END,
             r.relname, a.attname, t.typname, a.atttypmod, c.collname
      FROM pg_class r JOIN pg_attribute a ON a.attrelid=r.oid
      JOIN pg_type t ON t.oid=a.atttypid LEFT JOIN pg_collation c ON c.oid=a.attcollation
      WHERE r.relkind IN ('r','m') AND r.relnamespace IN ('public'::regnamespace, pg_my_temp_schema())
        AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum
      """).fetchall()
    if not rows:
        return None
    (ns, name), = {(r[0], r[1]) for r in rows}
    fields = [dict(name=n, sqlType=t, modifier=m, collation=c) for _, _, n, t, m, c in rows]
    return dict(schema=ns, name=name, fields=fields, withData=data)


def probe(conn, text, code, result):
    import psycopg
    if code == "describe":
        command = observe(conn, text, {})
        source = text[text.index("SELECT "):].rstrip(";").removesuffix(" WITH DATA")
        child = observe(conn, source, {})
        require(command == dict(status="described", parameters=[], columns=[]) and
                child == dict(status="described", parameters=[], columns=[["p", "text"]]), (command, child))
        require(result["destinationDescriptor"] == dict(name="trial", schema="public", withData=True,
                fields=[dict(name="p", sqlType="text", modifier=-1, collation="default")]), result)
        return
    try:
        with conn.transaction(force_rollback=True):
            cur = conn.execute(text)
            table = descriptor(conn, not text.rstrip(";").endswith("WITH NO DATA"))
            require(code == "00000", ("unexpected native success", text, code))
            if cur.statusmessage == "EXPLAIN":
                require(result["explainedDestination"] == table and
                        result["outputColumns"] == [dict(name="QUERY PLAN", type="text", nullable=False)] and
                        [col.name for col in cur.description] == ["QUERY PLAN"], (text, table, result))
                require(result.get("catalogUnchanged", False) == (table is None), result)
            else:
                require(table and result["destinationDescriptor"] == table and
                        result["outputColumns"] == [], (text, table, result))
    except psycopg.Error as error:
        require(code == error.sqlstate, (text, error.sqlstate, code))
    require(descriptor(conn, False) is None, "table escaped rollback")


def check(binary, conn, explicit):
    pairs = [(q, typed(binary, q)[1], code) for q, code in CASES]
    require(len(pairs) == 48 and hashlib.sha256(json.dumps(pairs, sort_keys=True).encode()).hexdigest() == REVIEWED,
            "destination command or canonical spelling changed")
    initial(conn)
    explicit.write_text('{"tables":[]}')
    for index, (source, canonical, code) in enumerate(pairs):
        first = typed(binary, source)[0]
        for text in (source, canonical):
            result, stable = typed(binary, text)
            require(result == first and stable == canonical and result["externalConditions"] and
                    "symbolicPopulation" not in result and "outputMaterializationState" not in result, result)
            require(result["profile"] == PROFILE or (code == "22P02" and
                    result["profile"] == "sqlean-pg16-initial-transfer-v0.1"), (text, result))
            if code in {"00000", "describe"}:
                require(result["status"] == "valid", (text, result))
                checked = dict(result, assurance="executable", status="checked",
                               typePrecision="family", evidence="checker-acceptance")
            else:
                require(result["status"] == "invalid" and
                        result["diagnostic"]["code"] == "postgresql." + code, (text, result))
                checked = dict(result, assurance="executable", status="rejected")
            require(direct(binary, "contract", text) == result and direct(binary, "checked", text) == checked,
                    ("inconsistent assurance", text, checked))
            supplied = typed(binary, text, explicit)[0]
            from check_initial_standalone_ddl_cli import previous as before_ddl
            supplied = before_ddl(supplied, result, text)
            if index not in (2, 6, 16, 44, 45, 47):
                from check_initial_standalone_destinations_cli import confirm
                supplied = confirm(supplied, result)
            require(supplied["status"] == "unsupported", ("explicit catalog", text))
            probe(conn, text, code, result)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args, utc=True) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True,
            prepare_threshold=None, options="-c statement_timeout=10000") as conn:
        check(args.binary, conn, Path(tmp) / "explicit.json")
    print("Passed 47 rollback pairs and one descriptor-only pair")


if __name__ == "__main__":
    main()
