#!/usr/bin/env python3
"""Compare PG16 SELECT INTO placement, row type, collation, visibility, persistence and rows."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import invoke, EXIT_CODES
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection
from check_view_definitions_cli import DETAILS, TABLES
from table_creation_catalog import NAMESPACE_SQL


def check(pg, path, namespace, src, *, target="made", rows=1, state=None, temp=False, persistence="p",
          profile="sqlean-pg16-select-into-v0.1", setup=""):
    for sql, tier in [(src,"contract"),(canonical(src),"checked")]:
        p = invoke(["--assurance",tier,"--schema",str(path)],stdin=sql)
        result = json.loads(p.stdout)
        want = ("invalid" if tier=="contract" else "rejected") if state else ("valid" if tier=="contract" else "checked")
        assert (result["profile"],result["status"],p.returncode)==(profile,want,EXIT_CODES[want]), (sql,result)
        prefix = "BEGIN;CREATE TEMP TABLE anchor(dummy int);" + setup + sql.rstrip(";") + ";"
        if state:
            assert result["diagnostic"]["code"]=="postgresql."+state, (sql,result)
            native(pg,prefix+"ROLLBACK",state)
            continue
        nsp = namespace if temp else "public"
        table = next(t for t in result["outputCatalog"]["tables"] if (t["schema"],t["name"])==(nsp,target))
        fields = [(c["name"],c["type"].lower().replace("varchar","character varying"),c["nullable"]) for c in table["columns"]]
        domain = {x["column"]:x["collation"] for x in table["columnCollations"]}
        observed = json.loads(native(pg,prefix+f"""SELECT json_build_array(c.relpersistence,n.nspname,(SELECT count(*) FROM {target}),
            (SELECT coalesce(json_agg(json_build_array(attname,format_type(atttypid,atttypmod),NOT attnotnull,collname)
                              ORDER BY attnum),'[]')
             FROM pg_attribute a LEFT JOIN pg_collation k ON k.oid=a.attcollation
             WHERE attrelid=c.oid AND attnum>0 AND NOT attisdropped)) FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
             WHERE c.oid='{target}'::regclass;ROLLBACK"""))
        assert (observed[:3], result["relationPersistence"], result["outputColumns"])==([persistence,nsp,rows],persistence,[]), (sql,result,observed)
        assert observed[3]==[[*f,domain.get(f[0])] for f in fields], (sql,result,observed)
        after = json.loads(native(pg,prefix+NAMESPACE_SQL+";ROLLBACK"))
        declared = result["outputTableNamespace"]
        for key in ("relations","types"):
            assert sorted(declared[key])==sorted(after[key]), (sql,key,
                sorted(set(map(tuple,declared[key]))-set(map(tuple,after[key]))),
                sorted(set(map(tuple,after[key]))-set(map(tuple,declared[key]))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as tmp:
        path = Path(tmp)/"schema.json"
        native(pg,'CREATE TABLE base(i int,s varchar(5) COLLATE "C");CREATE TABLE z();'
                  "INSERT INTO base VALUES(1,'one'),(2,'two')")
        env = json.loads(native(pg,"CREATE TEMP TABLE anchor(dummy int);" + NAMESPACE_SQL))
        temp = env["searchPath"][0]
        assert temp.startswith("pg_temp_"), env["searchPath"]
        path.write_text(json.dumps(dict(currentDatabase=native(pg,"SELECT current_database()"),
             tables=TABLES,tableNamespace=env,viewDefinitions=dict(DETAILS,temporarySchema=temp))))
        cases = [
            ("SELECT 1 AS i INTO made",1),
            ("SELECT INTO made",1),
            ("SELECT * INTO made FROM z",0),
            ("SELECT s,i INTO TABLE made FROM base ORDER BY i",2),
            ("WITH src AS (TABLE base) SELECT * INTO made FROM src",2),
            ("(SELECT i INTO made FROM base) UNION ALL SELECT 3",3),
            ("SELECT (SELECT 7) AS x INTO made",1),
            ("SELECT 1 AS \"a.b\" INTO postgres.public.made",1),
            ("SELECT 1 AS x INTO public.made FROM base WHERE false",0),
        ]
        for src,rows in cases:
            check(pg,path,temp,src,rows=rows)
        for prefix in ["TEMP", "TEMPORARY TABLE", "LOCAL TEMP", "GLOBAL TEMPORARY TABLE"]:
            check(pg,path,temp,"SELECT i,s INTO "+prefix+" made FROM base",rows=2,temp=True,persistence="t")
        check(pg,path,temp,"SELECT i INTO UNLOGGED made FROM base",rows=2,persistence="u")
        check(pg,path,temp,'SELECT 2 AS x INTO pg_temp.made',temp=True,persistence="t")
        for src,code in [
            ("SELECT 1 AS x,2 AS x INTO made","42701"),("SELECT 1 AS ctid INTO made","42701"),
            ("SELECT 1 AS x INTO public.base","42P07"),("SELECT 1 AS x INTO missing.made","3F000"),
            ("SELECT 1 AS x INTO otherdb.public.made","0A000"),("SELECT 1 AS x INTO TEMP public.made","42P16"),
            ("SELECT 1 AS x INTO UNLOGGED pg_temp.made","42P16")]:
            check(pg,path,temp,src,state=code)
        for src,code in [("CREATE VIEW v AS SELECT 1 INTO made","0A000"),
                         ("CREATE VIEW v AS SELECT INTO made","0A000"),
                         ("CREATE RECURSIVE VIEW v(x) AS SELECT 1 INTO made","42601")]:
            check(pg,path,temp,src,state=code,profile="sqlean-pg16-view-definition-v0.1")
        for bad in ["SELECT (SELECT 1 INTO made)", "SELECT 1 UNION SELECT 2 INTO made"]:
            for sql in (bad, canonical(bad)):
                report = json.loads(invoke(["--assurance", "contract"], stdin=sql).stdout)
                assert (report["status"], report["diagnostic"]["code"]) == ("invalid", "postgresql.42601"), report
                native(pg, sql, "42601")
        misplaced = "WITH src AS (SELECT 1 INTO made) SELECT * FROM src"
        for sql in [misplaced, canonical(misplaced)]:
            report = json.loads(invoke(["--assurance", "contract"], stdin=sql).stdout)
            assert (report["status"],report["diagnostic"]["code"]) == ("invalid","postgresql.42601"), report
            native(pg,sql,"42601")
    print("PASS: standalone SELECT INTO catalogs, row counts, typmods, collations, namespace and persistence for 15 creation cases,"
          " 7 native target errors, 3 stored-view refusals and 3 misplaced targets, original and canonical SQL.")


if __name__=="__main__":
    main()
