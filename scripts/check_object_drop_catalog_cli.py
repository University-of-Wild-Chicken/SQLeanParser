#!/usr/bin/env python3
"""Check typed DROP TYPE, DOMAIN, EXTENSION and relation lists against PostgreSQL 16 catalogs."""
import argparse
import json
import re
import subprocess
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, ROOT
from check_create_schema_cli import native
import object_drop_fixture as fixture
from check_postgresql_grammar_cli import load_cases, run_batch
from check_postgresql_cli import connection
from check_object_owner_cli import ROLES
from check_routine_drop_catalog_cli import (
    SEARCH, canonical, cli, covers, edge_key, inventory, key, observe_sql,
    queries, state_for, surviving_sql,
)

PROFILE = "sqlean-pg16-object-drop-catalog-v0.1"
SETUP = """
CREATE ROLE drop_guest;
CREATE SCHEMA r_drop; CREATE SCHEMA r_alt; CREATE SCHEMA r_denied;
CREATE SCHEMA r_owned AUTHORIZATION drop_guest;
GRANT USAGE ON SCHEMA r_drop,r_alt TO PUBLIC;
CREATE TYPE r_drop.shade AS ENUM ('blue');
CREATE TYPE r_alt.shade AS ENUM ('orange');
CREATE TYPE r_drop."odd name" AS ENUM ('quoted');
CREATE DOMAIN r_drop.fee AS int CHECK (VALUE >= 0);
CREATE TABLE r_drop.goods (id integer PRIMARY KEY, colour r_drop.shade, cost r_drop.fee);
CREATE TABLE r_drop.child (id integer REFERENCES r_drop.goods);
CREATE VIEW r_drop.colours AS SELECT colour FROM r_drop.goods;
CREATE TABLE r_drop.parts (k integer) PARTITION BY RANGE (k);
CREATE TABLE r_drop.part1 PARTITION OF r_drop.parts FOR VALUES FROM (0) TO (3);
CREATE TABLE r_owned.mytable(i int);
CREATE INDEX colour_index ON r_drop.goods(colour);
CREATE INDEX parts_index ON r_drop.parts(k);
CREATE MATERIALIZED VIEW r_drop.prices AS SELECT cost FROM r_drop.goods;
CREATE VIEW r_drop.price_view AS SELECT cost FROM r_drop.prices;
CREATE FOREIGN DATA WRAPPER empty_fdw; CREATE SERVER remote_server FOREIGN DATA WRAPPER empty_fdw;
CREATE FOREIGN TABLE r_drop.remote_goods(i integer) SERVER remote_server;
CREATE FUNCTION r_drop.in_pl() RETURNS integer LANGUAGE plpgsql AS $$BEGIN RETURN 1; END$$;
"""
CASES = [
    ("INDEX colour_index",None), ("INDEX parts_index",None), ("INDEX goods_pkey","2BP01"),
    ("INDEX IF EXISTS r_drop.missing,colour_index",None), ("INDEX missing","42704"), ("INDEX goods","42809"),
    ("MATERIALIZED VIEW prices","2BP01"), ("MATERIALIZED VIEW prices CASCADE",None),
    ("MATERIALIZED VIEW IF EXISTS missing,prices CASCADE",None), ("MATERIALIZED VIEW missing","42P01"),
    ("MATERIALIZED VIEW r_drop.colours","42809"), ("FOREIGN TABLE remote_goods",None),
    ("FOREIGN TABLE missing","42704"), ("FOREIGN TABLE goods","42809"), ("TABLE r_drop.remote_goods","42809"),
    ("INDEX CONCURRENTLY IF EXISTS missing,colour_index","25001"),
    ("TYPE shade", "2BP01"), ("TYPE r_drop.shade CASCADE", None),
    ("TYPE r_alt.shade, r_drop.shade CASCADE", None), ('TYPE "odd name"', None),
    ("TYPE r_drop.shade[] CASCADE","2BP01"), ("TYPE IF EXISTS missing, r_alt.shade, missing", None),
    ("TYPE postgresql_unseen", "42704"), ("TYPE int", "2BP01"),
    ("TYPE SETOF integer","2BP01"), ("DOMAIN SETOF integer","42809"),
    ("TYPE postgres.pg_catalog.int4","2BP01"), ("TYPE otherdb.pg_catalog.int4","0A000"),
    ("TYPE a.b.c.d","42601"), ("TYPE pg_catalog.numeric(1+2)","42601"),
    ("TYPE pg_catalog.numeric(1234)","22023"), ("TYPE IF EXISTS r_drop.shade(1)","42601"),
    ("TYPE r_drop.goods CASCADE","2BP01"), ("TYPE r_drop.fee CASCADE",None),
    ("DOMAIN IF EXISTS r_drop.shade", "42809"), ("DOMAIN int", "42809"),
    ("DOMAIN fee", "2BP01"), ("DOMAIN r_drop.fee CASCADE", None),
    ("DOMAIN IF EXISTS absent_schema.x", None), ("DOMAIN absent_schema.x", "3F000"),
    ("EXTENSION plpgsql", "2BP01"), ("EXTENSION plpgsql CASCADE", None),
    ("EXTENSION IF EXISTS missing, plpgsql, plpgsql CASCADE", None),
    ("EXTENSION missing", "42704"), ("TABLE r_drop.goods", "2BP01"),
    ("TABLE r_drop.goods CASCADE", None), ("TABLE r_drop.colours","42809"),
    ("TABLE IF EXISTS r_drop.colours","42809"), ("TABLE r_drop.child, r_drop.goods","2BP01"),
    ("TABLE r_drop.child, r_drop.parts",None), ("TABLE r_drop.parts CASCADE",None),
    ("TABLE r_drop.part1",None), ("TABLE r_drop.child, r_drop.child",None),
    ("TABLE IF EXISTS r_drop.child,missing,missing",None), ("TABLE missing,r_drop.child","42P01"),
    ("TABLE IF EXISTS absent_schema.x,r_drop.child",None), ("TABLE absent_schema.x,r_drop.child","3F000"),
    ("TABLE otherdb.r_drop.goods, r_drop.child","0A000"), ("TABLE postgres.r_drop.child",None),
]
GUEST = [("TYPE r_alt.shade","42501"),("TYPE IF EXISTS r_denied.missing","42501"),
         ("EXTENSION plpgsql CASCADE","42501"),("TABLE r_owned.mytable",None),
         ("TABLE IF EXISTS r_denied.missing","42501"),("TABLE r_drop.child","42501")]


def source_rows():
    corpus=[r for r in load_cases() if re.search(r"\bdrop\s",r["sql"],re.I)]
    originals=[]
    for start in range(0,len(corpus),128):
        batch=corpus[start:start+128]
        originals.extend(r["sql"] for r,g in zip(batch,run_batch(batch),strict=True)
                         if "DropStmt" in g.get("statementFamilies",[]))
    witnesses=[json.loads(line) for line in (ROOT/"fixtures/postgresql_grammar/production_witnesses.jsonl").read_text().splitlines()]
    drops=[r for r in witnesses if r["mode"]=="default" and r["sql"].lstrip().upper().startswith("DROP ")]
    generated=[r["sql"] for r,g in zip(drops,run_batch(drops),strict=True) if "DropStmt" in g.get("statementFamilies",[])]
    assert len(originals)==101 and len(generated)==36
    return originals+generated


def closed_names(pg,objects,source):
    keys = {(o["catalog"], o["name"]) for o in objects}
    for cat in ["pg_type","pg_class","pg_extension","pg_namespace"]+[r[0] for r in fixture.CATALOGS+fixture.ATTACHED]:
        keys.update((cat,n) for n in ("missing","x","postgresql_unseen"))
    keys.add(("pg_namespace","absent_schema"))
    # Verify corpus target absence from actual catalogs. Candidate words are
    # only added to the closed-name ledger after comparing all matching OIDs.
    words=sorted(set(re.findall(r"[a-z_][a-z_0-9]*"," ".join(source).lower())))
    literals=",".join("'"+w+"'" for w in words)
    for cat,field in [("pg_type","typname"),("pg_namespace","nspname"),("pg_class","relname"),("pg_extension","extname")]+[(r[0],r[1]) for r in fixture.CATALOGS+fixture.ATTACHED]:
        full=json.loads(native(pg,f"SELECT coalesce(json_agg(json_build_array({field},oid::bigint)),'[]') FROM {cat} WHERE {field} IN ({literals})"))
        present={(name,oid) for name,oid in full}
        seen={(o["name"],o["oid"]) for o in objects if o["catalog"]==cat}
        keys.update((cat,w) for w in words if all(pair in seen for pair in present if pair[0]==w))
    return sorted(keys)


def report(exe,path,sql,status,tier="contract"):
    p=cli(exe,["--schema",str(path),"--assurance",tier],sql)
    result=json.loads(p.stdout)
    assert (p.returncode,result["status"],result["profile"])==(EXIT_CODES[status],status,PROFILE),(sql,result)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    parser.add_argument("--sqlean",type=Path,default=ROOT/".lake/build/bin/sqlean")
    opts=parser.parse_args()
    exe=str(opts.sqlean.resolve())
    source=source_rows()
    with connection(opts) as pg,tempfile.TemporaryDirectory(prefix="object-drop-") as tmp:
        path=Path(tmp)/"catalog.json"
        native(pg,SETUP+fixture.SETUP)
        def roots(objects):
            return {(o["catalog"],o["oid"],0) for o in objects
                    if o["schema"] in {"r_drop","r_owned","r_alt","dispose"} or o["catalog"] in {r[0] for r in fixture.CATALOGS}|{"pg_extension"}
                    or (o["catalog"]=="pg_namespace" and o["name"] in {"r_drop","r_owned","r_alt","dispose"})
                    or (o["catalog"]=="pg_type" and o["oid"]==23)}
        inv=inventory(pg,fixture.object_queries(), roots)
        count=0
        for actor,cases in [("sqlean_test",CASES+fixture.CASES),("drop_guest",GUEST+fixture.GUEST)]:
            graph=state_for(pg,actor,inv)
            fixture.add_members(pg,graph)
            objects=graph["names"]["owners"]["objects"]
            names=set(closed_names(pg,objects,source))
            names.update((m["catalog"],m["name"]) for m in graph["names"]["members"])
            state=dict(graph=graph,closedNames=sorted(names),inTransactionBlock=True,**fixture.encodings(pg))
            path.write_text(json.dumps({"tables":[],"objectDropState":state}))
            tracked={key(a) for a in graph["additional"]+graph["closed"]}
            tracked.update((o["catalog"],o["oid"],0) for o in objects)
            tracked.update(("pg_class",c["relation"],c["number"]) for c in graph["columns"])
            observation=observe_sql(surviving_sql(tracked),graph["dependencies"])
            initial=json.loads(native(pg,observation))
            before=set(map(tuple,initial["nodes"]))
            assert before==tracked and set(map(tuple,initial["edges"]))==set(map(edge_key,graph["dependencies"]))
            for clause,code in cases:
                original="DROP "+clause
                normalized=canonical(exe,original)
                assert canonical(exe,normalized)==normalized,original
                for sql in (original,normalized):
                    pre="BEGIN;"+SEARCH+"SET LOCAL ROLE "+actor+";"+sql+";"
                    if code:
                        native(pg,pre,code)
                        r=report(exe,path,sql,"invalid")
                        assert r["diagnostic"]["code"]=="postgresql."+code,(sql,r["diagnostic"])
                    else:
                        observed=json.loads(native(pg,pre+"RESET ROLE; SET LOCAL search_path=pg_catalog;"+observation+"; ROLLBACK;"))
                        r=report(exe,path,sql,"valid")
                        after=set(map(tuple,observed["nodes"]))
                        removed=set(map(key,r["removedAddresses"]))
                        assert before-after=={a for a in before if covers(removed,a)},(sql,before-after,removed)
                        post=r["outputObjectDropState"]["graph"]
                        assert set(map(edge_key,post["dependencies"]))==set(map(tuple,observed["edges"])),sql
                        assert set(map(key,post["additional"]))=={key(a) for a in graph["additional"] if key(a) in after},sql
                        assert {(o["catalog"],o["oid"],0) for o in post["names"]["owners"]["objects"]}=={
                            (o["catalog"],o["oid"],0) for o in objects if (o["catalog"],o["oid"],0) in after},sql
                        assert {("pg_class",c["relation"],c["number"]) for c in post["columns"]}=={
                            ("pg_class",c["relation"],c["number"]) for c in graph["columns"]
                            if ("pg_class",c["relation"],c["number"]) in after},sql
                        def surviving_members():
                            return [m for m in graph["names"]["members"] if (m["catalog"],m["oid"],m["subId"]) in after]
                        assert post["names"]["members"]==surviving_members(),sql
                        assert r["outputObjectDropState"]["collationEncodings"]==[
                            item for item in state["collationEncodings"] if ("pg_collation",item[0],0) in after],sql
                        if any(a[0] in {"pg_namespace","pg_foreign_data_wrapper"} for a in removed):
                            ctx=json.loads(native(pg,pre+"SELECT json_build_object('path',current_schemas(true),'usable',"
                                "ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(current_user,oid,'USAGE')),"
                                "'roles',("+ROLES.replace("ACTOR","current_user")+"));ROLLBACK;"))
                            ledger=post["names"]["owners"]
                            assert ctx["path"]==ledger["searchPath"] and set(ctx["usable"])==set(ledger["usableSchemas"]),sql
                            def privileges(rows):
                                return {row["name"]:(set(row["createSchemas"]),set(row["useWrappers"])) for row in rows}
                            assert privileges(ctx["roles"])==privileges(ledger["roles"]),sql
                        assert r["outputColumns"]==[] and r.get("catalogUnchanged", False)==(not removed),sql
                    count+=1
            if actor=="sqlean_test":
                for sql in source:
                    for text in (sql,canonical(exe,sql)):
                        result=subprocess.run([*pg,"-XqAt","-v","VERBOSITY=verbose","-v","ON_ERROR_STOP=1","-c",
                            "BEGIN;"+SEARCH+text.rstrip(";")+";ROLLBACK;"],capture_output=True,text=True)
                        r=report(exe,path,text,"invalid" if result.returncode else "valid")
                        if result.returncode:
                            code=r["diagnostic"]["code"].removeprefix("postgresql.")
                            assert "ERROR:  "+code+":" in result.stderr,(text,r,result.stderr)
                standalone={**state,"inTransactionBlock":False}
                path.write_text(json.dumps({"tables":[],"objectDropState":standalone}))
                for text,code in [("DROP INDEX CONCURRENTLY IF EXISTS missing",None),
                                  ("DROP INDEX CONCURRENTLY IF EXISTS missing,colour_index","0A000"),
                                  ("DROP INDEX CONCURRENTLY missing CASCADE","0A000"),
                                  ("DROP INDEX CONCURRENTLY r_drop.parts_index","0A000"),
                                  ("DROP INDEX CONCURRENTLY r_drop.goods_pkey","2BP01")]:
                    native(pg,text,code)
                    r=report(exe,path,text,"invalid" if code else "valid")
                    if code:
                        assert r["diagnostic"]["code"]=="postgresql."+code,text
                report(exe,path,"DROP TYPE r_alt.shade","checked","checked")
                report(exe,path,"DROP EXTENSION IF EXISTS unknown_name","unsupported")
                path.write_text(json.dumps({"tables":[],"objectDropState":{**state,"graph":{**graph,"closed":[]}}}))
                report(exe,path,"DROP TYPE r_alt.shade","unsupported")
        # Real concurrent deletion must run as a standalone command. Recreate
        # the index and harvest its fresh OID before each spelling.
        text="DROP INDEX CONCURRENTLY r_drop.concurrent_oid"
        for sql in (text,canonical(exe,text)):
            native(pg,"CREATE INDEX concurrent_oid ON r_drop.goods(id)")
            fresh=inventory(pg,fixture.object_queries(),roots)
            graph=state_for(pg,"sqlean_test",fresh)
            obs=dict(graph=graph,closedNames=closed_names(pg,graph["names"]["owners"]["objects"],[sql]),
                     inTransactionBlock=False)
            path.write_text(json.dumps({"tables":[],"objectDropState":obs}))
            r=report(exe,path,sql,"valid")
            oid=int(native(pg,"SELECT 'r_drop.concurrent_oid'::regclass::oid"))
            assert list(map(key,r["removedAddresses"]))==[("pg_class",oid,0)]
            native(pg,sql)
            assert native(pg,f"SELECT count(*) FROM pg_class WHERE oid={oid}")=="0"
            edges=observe_sql("SELECT '[]'::json",graph["dependencies"])
            after=json.loads(native(pg,edges))
            assert set(map(edge_key,r["outputObjectDropState"]["graph"]["dependencies"]))==set(map(tuple,after["edges"]))
        print(f"PASS: {count} original and canonical PostgreSQL object-drop catalog/SQLSTATE comparisons plus {len(source)} exact corpus records and their renders")


if __name__=="__main__":
    main()
