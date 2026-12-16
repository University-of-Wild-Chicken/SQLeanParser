#!/usr/bin/env python3
"""Check CREATE SCHEMA child order, catalog effects, grammar actions and schema ownership on PG16."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import STATE, canonical, native
from check_postgresql_cli import connection

CATALOG = """SELECT coalesce(json_agg(json_build_array(c.relname,c.relkind,pg_get_userbyid(c.relowner))
          ORDER BY c.relname),'[]') FROM pg_class c WHERE relnamespace='bundle'::regnamespace"""
COLUMNS = """SELECT coalesce(json_agg(json_build_array(c.relname,a.attname,format_type(a.atttypid,a.atttypmod))
          ORDER BY c.relname,a.attnum),'[]') FROM pg_attribute a JOIN pg_class c ON c.oid=a.attrelid
          WHERE relnamespace='bundle'::regnamespace AND c.relkind IN ('r','v') AND attnum>0 AND NOT attisdropped"""
SEQUENCES = """SELECT coalesce(json_agg(json_build_array(c.relname,format_type(s.seqtypid,NULL),s.seqincrement,
          s.seqstart,s.seqmin,s.seqmax,s.seqcache,s.seqcycle,c.relpersistence) ORDER BY c.relname),'[]')
          FROM pg_sequence s JOIN pg_class c ON c.oid=s.seqrelid WHERE relnamespace='bundle'::regnamespace"""


def check(pg, path, statement, expected="valid", state=None):
    for text in (statement, canonical(statement)):
        assert canonical(text) == canonical(statement)
        proc = invoke(["--assurance","contract","--schema",str(path)],stdin=text)
        out = json.loads(proc.stdout)
        assert (out["status"],proc.returncode,out["profile"]) == (
            expected,EXIT_CODES[expected],"sqlean-pg16-schema-elements-v0.1"), (text,out)
        if state:
            assert out["diagnostic"]["code"] == "postgresql."+state, (text,out)
            native(pg, "BEGIN;" + text.rstrip(";") + ";ROLLBACK",state)
        if expected != "valid":
            continue
        final = native(pg, "BEGIN;" + text.rstrip(";") + ";" + CATALOG + ";" + COLUMNS + ";" + SEQUENCES + ";ROLLBACK")
        classes,columns,sequences = [json.loads(line) for line in final.splitlines()]
        owner = next(item["owner"] for item in out["outputNamespaces"] if item["name"] == "bundle")
        assert out["schemaCreated"] and all(sc=="bundle" for sc,n in out["schemaRelations"])
        assert sorted(n for _,n in out["schemaRelations"]) == [n for n,k,o in classes]
        assert all(o==owner for n,k,o in classes)
        assert sorted(out["schemaIndexes"]) == [n for n,k,o in classes if k=="i"]
        predicted = {v["name"]:v["columns"] for v in out["schemaViews"]}
        predicted.update({t["name"]:[c["name"] for c in t["columns"]] for t in out["schemaTables"]["tables"]})
        assert sorted(predicted) == [n for n,k,o in classes if k in ("v","r")]
        assert all(cols==[c for n,c,t in columns if n==name] for name,cols in predicted.items())
        converted = []
        for s in out["schemaSequences"]:
            p=s["parameters"]
            converted.append([s["name"],p["type"],p["increment"],p["start"],p["min"],p["max"],p["cache"],
                              p["cycle"],s["persistence"]])
        assert sorted(converted)==sequences,(text,converted,sequences)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as directory:
        path=Path(directory)/"catalog.json"
        native(pg,"CREATE ROLE owner_b")
        schema=json.loads(native(pg,STATE))
        outer={"creationSchema":"public","namespaces":["pg_catalog","public"],"searchPath":["pg_catalog","public"],
               "createSchemas":["public"],"relations":[],"types":[]}
        path.write_text(json.dumps({"tables":[],"schemaState":schema,"tableNamespace":outer}))
        header="CREATE SCHEMA bundle AUTHORIZATION owner_b "
        positives = [
            "CREATE SEQUENCE seq INCREMENT BY 2 START 3 CACHE 4",
            "CREATE VIEW v AS SELECT 'CREATE TABLE Ω'::text AS msg",
            "CREATE VIEW v AS SELECT id FROM bundle.account CREATE TABLE account(id integer)",
            "CREATE VIEW v AS SELECT id FROM account CREATE TABLE account(id integer)",
            "CREATE INDEX ix ON account(id) CREATE VIEW v AS SELECT id FROM account "
            "CREATE TABLE account(id integer) CREATE SEQUENCE seq AS smallint INCREMENT 2",
            "CREATE VIEW first_v AS SELECT 1 AS i CREATE VIEW second_v AS SELECT i FROM first_v",
        ]
        layout={"database":native(pg,"SELECT current_database()"),"databaseSpace":"pg_default","effectiveSpace":"pg_default",
                "spaces":[{"name":"pg_default","canCreate":True}]}
        path.write_text(json.dumps({"tables":[],"schemaState":schema,"tableNamespace":outer,"indexLayout":layout}))
        positives.append("CREATE UNIQUE INDEX expr ON account ((id+1)) WHERE id>0 CREATE TABLE account(id integer)")
        for tail in positives:
            check(pg,path,header+tail)
        for text,code in [
            ("CREATE SCHEMA IF NOT EXISTS bundle CREATE SEQUENCE seq","0A000"),
            (header+"CREATE SEQUENCE public.seq","42P15"),
            (header+"CREATE TABLE account(id int) CREATE VIEW public.v AS SELECT 1 AS v","42P15"),
            (header+"CREATE SEQUENCE seq CREATE SEQUENCE seq","42P07"),
            (header+"CREATE SEQUENCE seq INCREMENT 0","22023"),
            (header+"CREATE TEMP SEQUENCE seq START -10","22023"),
            (header+"CREATE SEQUENCE seq CACHE 2 CACHE 3","42601"),
            (header+"CREATE INDEX CONCURRENTLY ix ON account(id) CREATE TABLE account(id int)","25001"),
        ]:
            check(pg,path,text,"invalid",code)
        check(pg,path,header+"CREATE VIEW v AS SELECT x FROM public.external_table","unsupported")
        native(pg,"BEGIN; CREATE TEMP TABLE account(conflict text); ROLLBACK")
        outer["namespaces"].append("pg_temp_9")
        outer["relations"]=[["pg_temp_9","account"]]
        path.write_text(json.dumps({"tables":[],"schemaState":schema,"tableNamespace":outer}))
        check(pg,path,header+"CREATE VIEW v AS SELECT id FROM account CREATE TABLE account(id int)","unsupported")
    print("Checked seven multistatement schema creations and eight native errors in original and canonical SQL, "
          "including child execution order, owners, columns, indexes, and sequence parameters.")


if __name__=="__main__":
    main()
