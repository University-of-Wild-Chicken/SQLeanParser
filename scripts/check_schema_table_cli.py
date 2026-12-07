#!/usr/bin/env python3
"""Check regular CREATE TABLE against PostgreSQL namespace, type, key, and visible table catalogs."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection
from table_creation_catalog import NAMESPACE_SQL

PATH = "SET search_path=app,shadow,pg_catalog;"
PROFILE = "sqlean-pg16-schema-table-create-v0.1"
TABLES = """SELECT coalesce(json_agg(json_build_object('schema',n.nspname,'name',c.relname,
 'exposeUnqualified',pg_table_is_visible(c.oid),'columns',coalesce((SELECT json_agg(json_build_object(
 'name',a.attname,'type',format_type(a.atttypid,a.atttypmod),'nullable',NOT a.attnotnull)
 ORDER BY a.attnum) FROM pg_attribute a WHERE a.attrelid=c.oid AND a.attnum>0 AND NOT a.attisdropped),'[]'),
 'primaryKey',coalesce((SELECT json_agg(a.attname ORDER BY k.i) FROM pg_constraint con,
 unnest(con.conkey) WITH ORDINALITY AS k(num,i) JOIN pg_attribute a ON a.attnum=k.num
 WHERE con.conrelid=c.oid AND a.attrelid=c.oid AND con.contype='p'),'[]'),
 'namedKeys',coalesce((SELECT json_object_agg(con.conname,(SELECT json_agg(a.attname ORDER BY k.i)
 FROM unnest(con.conkey) WITH ORDINALITY k(num,i) JOIN pg_attribute a ON a.attnum=k.num AND a.attrelid=c.oid))
 FROM pg_constraint con WHERE con.conrelid=c.oid AND con.contype IN ('p','u')),'{}')
 ) ORDER BY n.nspname,c.relname),'[]') FROM pg_class c JOIN pg_namespace n ON c.relnamespace=n.oid
 WHERE n.nspname IN ('app','shadow') AND c.relkind='r'"""
CASES = [
    ("CREATE TABLE blank()",None),
    ("CREATE TABLE orders(id int PRIMARY KEY, description varchar(12))",None),
    ("CREATE TABLE IF NOT EXISTS orders(other_name text)",None),
    ("CREATE TABLE orders(x int)","42P07"),
    ("CREATE TABLE membership(a int,b int,c text,PRIMARY KEY(b,a),UNIQUE(c,b))",None),
    ("CREATE TABLE app.overlap(a int,b int,UNIQUE(a,b))",None),
    ('CREATE TABLE shadow."dotted.name"("u" varchar(3) UNIQUE,normal int)',None),
    ("CREATE TABLE IF NOT EXISTS view_name(x int)",None),
    ("CREATE TABLE view_name(x int)","42P07"),
    ("CREATE TABLE bad(a int,PRIMARY KEY(z))","42703"),
    ("CREATE TABLE bad(a int,PRIMARY KEY (a,a))","42701"),
    ("CREATE TABLE bad(a int PRIMARY KEY,b int PRIMARY KEY)","42P16"),
    ("CREATE TABLE shadow.new_table(a int)",None),
    ("CREATE TABLE protected(a int)","42501"),
]


def capture(psql, sql, role):
    return json.loads(native(psql,PATH+("SET ROLE limited;" if role else "")+sql))


def projection(t):
    types = {"int":"integer", "int32":"integer", "varchar(3)":"character varying(3)",
             "varchar(12)":"character varying(12)"}
    cols = [(c["name"], types.get(c["type"].lower(),c["type"].lower()), c.get("nullable",True)) for c in t["columns"]]
    return (t["schema"],t["name"],t["exposeUnqualified"],cols,t["primaryKey"],t["namedKeys"])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin",required=True)
    args=ap.parse_args()
    for render in [False,True]:
        with connection(args) as psql, TemporaryDirectory() as d:
            native(psql,"CREATE SCHEMA app; CREATE SCHEMA shadow; CREATE ROLE limited; "
                   "GRANT USAGE ON SCHEMA app,shadow TO limited; CREATE TABLE shadow.overlap(k bigint); "
                   "CREATE TABLE shadow.orders_pkey(k int); CREATE VIEW app.view_name AS SELECT 1 AS x")
            path=Path(d)/"metadata.json"
            for i,(sql,code) in enumerate(CASES):
                role = i == len(CASES)-1
                initial = {"tables":capture(psql,TABLES,role),"tableNamespace":capture(psql,NAMESPACE_SQL,role)}
                path.write_text(json.dumps(initial))
                text=canonical(sql) if render else sql
                proc=invoke(["--assurance","contract","--schema",str(path)],stdin=text)
                report=json.loads(proc.stdout)
                status="invalid" if code else "valid"
                assert (report["status"],report["profile"],proc.returncode)==(status,PROFILE,EXIT_CODES[status]),(sql,report)
                native(psql, PATH+("SET ROLE limited;" if role else "")+text,code)
                actual=capture(psql,TABLES,role)
                namespace=capture(psql,NAMESPACE_SQL,role)
                if code:
                    assert initial["tables"]==actual and initial["tableNamespace"]==namespace,sql
                    continue
                out=report["outputCatalog"]
                assert sorted(map(projection,out["tables"]))==sorted(map(projection,actual)),(sql,out["tables"],actual)
                expected=out["tableNamespace"]
                for key in ["relations","types"]:
                    assert sorted(expected[key])==sorted(namespace[key]),(sql,key,set(map(tuple,expected[key]))^set(map(tuple,namespace[key])))
                assert all(expected[k]==namespace[k] for k in ["namespaces","searchPath","createSchemas","creationSchema"]),sql
    print(f"PASS: {2*len(CASES)} native schema-aware CREATE TABLE transitions including names, row types, key indexes and visibility")


if __name__=="__main__":
    main()
