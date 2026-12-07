#!/usr/bin/env python3
"""Compare PG16 view definitions, pg_attribute, reloptions, replacement and check-option writes."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import ROOT, connection, sql_literal


PROFILE = "sqlean-pg16-view-definition-v0.1"
DETAILS = {"temporarySchema": "pg_temp", "canCreateTemporary": True, "views": []}
TABLES = [
    {"name": "base", "columns": [{"name": "i", "type": "int"}, {"name": "s", "type": "varchar(5)"}],
     "columnCollations": [{"column": "s", "collation": "C"}]},
    {"name": "z", "columns": []},
]


def saved(pg, relation):
    return json.loads(native(pg, descriptor(relation)))


def descriptor(relation):
    return f"""SELECT json_build_object(
        'schema',n.nspname,
        'name',c.relname,'temporary',relpersistence='t','options',COALESCE(c.reloptions,ARRAY[]::text[]),
        'columns',(SELECT coalesce(json_agg(json_build_object('name',attname,'type',format_type(atttypid,atttypmod),
                    'nullable',NOT attnotnull,'collation',collname) ORDER BY attnum),'[]')
                   FROM pg_attribute a LEFT JOIN pg_collation k ON k.oid=a.attcollation
                   WHERE attrelid=c.oid AND attnum>0 AND NOT attisdropped))
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace WHERE c.oid={sql_literal(relation)}::regclass"""


def compact(col):
    names = { "character varying(5)": "varchar(5)", "boolean": "boolean",
             "bigint": "bigint", "smallint": "smallint"}
    return dict(col, type=names.get(col["type"], col["type"]))


def cases():
    for prefix in ["OR REPLACE ", "TEMP ", "LOCAL TEMPORARY ", "GLOBAL TEMP ", "OR REPLACE TEMPORARY "]:
        yield f"CREATE {prefix}VIEW v AS SELECT 1 AS x", None
    yield "CREATE OR REPLACE VIEW v AS SELECT", None
    yield "CREATE VIEW pg_temp.v AS SELECT 1 AS x", None
    yield "CREATE RECURSIVE VIEW v(n) AS VALUES (1) UNION ALL SELECT n+1 FROM v WHERE n<3", None
    yield "CREATE OR REPLACE RECURSIVE VIEW v(n) AS VALUES (4)", None
    yield "CREATE OR REPLACE VIEW v AS SELECT COUNT(*) AS ct FROM base", None
    yield "CREATE OR REPLACE VIEW v AS SELECT row_number() OVER (ORDER BY i) AS rn FROM base", None
    yield "CREATE OR REPLACE VIEW v AS SELECT DISTINCT i FROM base", None
    yield "CREATE VIEW v WITH (security_invoker, security_barrier='f') AS TABLE base", None
    yield "CREATE VIEW v WITH (security_barrier=on,security_invoker=1) AS TABLE base WITH LOCAL CHECK OPTION", None
    for value in ["'Y'", "tr", "OFF", "0", "1", "no"]:
        yield f"CREATE VIEW v WITH(security_barrier={value}) AS SELECT i FROM base", None
    for column in ["i", "i::integer", "i, i+1 AS next", "base.*"]:
        yield f"CREATE VIEW v AS SELECT {column} FROM base WHERE i>0 WITH CASCADED CHECK OPTION", None
    yield "CREATE VIEW v WITH(check_option='LOCAL') AS TABLE base", None
    yield "CREATE VIEW v AS SELECT *, 1 AS x FROM z WITH CHECK OPTION", "0A000"
    for q in ["SELECT", "SELECT 1 AS i", "SELECT 1 AS x FROM base", "SELECT s COLLATE \"C\" FROM base",
              "SELECT s::text FROM base", "SELECT DISTINCT i FROM base", "SELECT i FROM base LIMIT ALL",
              "SELECT i FROM base OFFSET 0", "SELECT i FROM base UNION ALL SELECT i FROM base",
              "SELECT COUNT(*) FROM base", "WITH x AS (TABLE base) SELECT * FROM x",
              "SELECT row_number() OVER (ORDER BY i) AS rn FROM base",
              "SELECT b.i FROM base b JOIN base c ON b.i=c.i"]:
        yield f"CREATE VIEW v AS {q} WITH CHECK OPTION", "0A000"
    for opts in ["unknown", "storage.security_barrier", "check_option='o'", "check_option",
                 "security_invoker=0.0", "security_barrier='o'", "security_barrier=2",
                 "security_invoker=true, security_invoker=false"]:
        yield f"CREATE VIEW v WITH({opts}) AS TABLE base", "22023"
    yield "CREATE VIEW v WITH(check_option='local') AS TABLE base WITH CHECK OPTION", "22023"
    yield "CREATE VIEW v WITH(check_option='wrong') AS SELECT 1 AS x", "0A000"
    yield "CREATE TEMP VIEW public.v AS TABLE base", "42P16"
    yield "CREATE UNLOGGED VIEW v AS TABLE base", "42601"
    yield "CREATE RECURSIVE VIEW v(n) AS VALUES (1) WITH CHECK OPTION", "0A000"
    yield "CREATE OR REPLACE VIEW v AS SELECT $1::int AS x", "42P02"
    yield "CREATE OR REPLACE VIEW v(a,b) AS SELECT 1", "42601"
    yield "CREATE OR REPLACE VIEW v(a,a) AS SELECT 1,2", "42701"


def check(pg, path, source, expected, name="v", replaced=False, setup="", effect=None):
    for tier, sql in [("contract", source), ("checked", canonical(source))]:
        proc = invoke(["--assurance", tier, "--schema", str(path)], stdin=sql)
        report = json.loads(proc.stdout)
        want = ("invalid" if tier == "contract" else "rejected") if expected else (
            "valid" if tier == "contract" else "checked")
        assert (report["profile"], report["status"], proc.returncode) == (PROFILE, want, EXIT_CODES[want]), (sql,report)
        prefix = "BEGIN;" + setup + sql.rstrip(";") + ";"
        if expected:
            assert report["diagnostic"]["code"] == "postgresql." + expected, (sql,report)
            native(pg, prefix + "ROLLBACK", expected)
            continue
        observed = json.loads(native(pg, prefix + descriptor(name) + ";ROLLBACK"))
        projected = (report["viewSchema"],report["viewName"],report["viewTemporary"],report["viewReplaced"],
                     report["viewColumns"],["=".join(v) for v in report["viewOptions"]])
        namespace_name = "pg_temp" if observed["temporary"] and report["viewSchema"] == "pg_temp" else observed["schema"]
        assert projected == (namespace_name,observed["name"],observed["temporary"],replaced,
                             list(map(compact, observed["columns"])),observed["options"]), (sql,projected,observed)
        if effect:
            command, value = effect
            assert native(pg,prefix + command + ";ROLLBACK") == value, (sql,command)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        def schema(tables=TABLES, details=DETAILS, **extra):
            path.write_text(json.dumps(dict(tables=tables, viewDefinitions=details, **extra)))
        schema()
        native(pg, 'CREATE TABLE base(i integer,s varchar(5) COLLATE "C"); CREATE TABLE z();'
                   "INSERT INTO base VALUES (-1,'no'),(2,'yes')")
        outcomes = Counter()
        for src, expected in cases():
            check(pg,path,src,expected)
            outcomes[expected or "valid"] += 1
        recurse = "CREATE RECURSIVE VIEW v(n) AS VALUES (1) UNION ALL SELECT n+1 FROM v WHERE n<3"
        check(pg,path,recurse,None,effect=("SELECT array_agg(n ORDER BY n) FROM v","{1,2,3}"))
        guard = "CREATE VIEW v AS SELECT i,s FROM base WHERE i>0 WITH LOCAL CHECK OPTION"
        check(pg,path,guard,None,effect=("INSERT INTO v VALUES (4,'ok'); SELECT string_agg(i::text,',' ORDER BY i) FROM v","2,4"))
        for spelling in (guard,canonical(guard)):
            native(pg,"BEGIN;" + spelling.rstrip(";") + ";INSERT INTO v VALUES (-3,'bad');ROLLBACK","44000")
        native(pg,"CREATE VIEW existing WITH(security_invoker=true) AS TABLE base")
        prior = saved(pg,"existing")
        cols = [{k:v for k,v in c.items() if k!="nullable"} for c in prior["columns"]]
        old = dict(schema="public",name="existing",owned=True,columns=cols)
        schema(details=dict(DETAILS,views=[old]))
        for q, err in [("TABLE base",None),("SELECT i,s,4 AS appended FROM base",None),("SELECT i FROM base","42P16"),
                       ("SELECT i AS renamed,s FROM base","42P16"),("SELECT i::bigint,s FROM base","42P16"),
                       ("SELECT i,s::varchar(6) AS s FROM base","42P16"),
                       ('SELECT i,s COLLATE "POSIX" AS s FROM base',"42P16")]:
            check(pg,path,"CREATE OR REPLACE VIEW existing AS "+q,err,name="existing",replaced=True)
        check(pg,path,"CREATE VIEW v AS TABLE existing WITH LOCAL CHECK OPTION",None)
        check(pg,path,"CREATE VIEW existing AS TABLE base","42P07",name="existing")
        # Both the native and declared sessions introduce their temporary base before defining v.
        temporary = native(pg,"CREATE TEMP TABLE session_probe(i int); SELECT pg_my_temp_schema()::regnamespace")
        tmpbase = dict(name="transient",schema=temporary,exposeUnqualified=True,columns=[dict(name="id",type="int")])
        schema(tables=TABLES+[tmpbase],details=dict(DETAILS,temporarySchema=temporary))
        check(pg,path,"CREATE OR REPLACE VIEW v AS TABLE transient",None,setup="CREATE TEMP TABLE transient(id int);")
        check(pg,path,"CREATE OR REPLACE VIEW public.v AS TABLE transient","42P16",setup="CREATE TEMP TABLE transient(id int);")
        schema()
        rows = [json.loads(l) for l in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
        for ending in ["statement-91","statement-88"]:
            row = next(r for r in rows if r["grammar_family"]=="ViewStmt" and r["id"].endswith("create_view.sql:"+ending))
            assert row["sql"]==row["raw_sql"]
            source = row["sql"]
            table = dict(name="tbl1",columns=[dict(name="a",type="int")])
            schema(tables=[table])
            check(pg,path,source,None if ending=="statement-91" else "22023",name="mysecview8",
                  setup="CREATE TABLE tbl1(a integer);")
        print(f"PASS: PostgreSQL 16 view catalog descriptors and options for {sum(outcomes.values())} definition cases "
              f"{dict(outcomes)}, replacement prefix/typmod/collation, temporary sources, recursive rows, "
              "check-option writes and unchanged regression inputs, original and canonical SQL.")


if __name__ == "__main__":
    main()
