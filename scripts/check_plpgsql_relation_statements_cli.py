#!/usr/bin/env python3
"""Check relation commands and field destinations inside PL/pgSQL bodies on PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import tempfile

from check_assurance_cli import ROOT
from check_callable_definitions_cli import SETUP as CALLABLE_SETUP, snap as callable_snapshot
from check_create_schema_cli import native
from check_plpgsql_source_bodies import definitions
from check_postgresql_cli import connection
from check_prepared_materialization_cli import canon, invoke


def table(name, fields):
    return {"name": name, "columns":[{"name": n, "type": t, "nullable": True} for n,t in fields]}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sqlean", type=Path, default=ROOT/".lake/build/bin/sqlean")
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    exe = args.sqlean.resolve()
    all_sources = {(Path(p).name, i): sql for p,i,_,sql in definitions()}
    controls = 0
    with connection(args) as pg, tempfile.TemporaryDirectory() as wd:
        path = Path(wd)/"ctx.json"

        def check(ddl, metadata, call, result, setup="", state=None, status="valid"):
            nonlocal controls
            path.write_text(json.dumps(metadata))
            for text in (ddl, canon(exe, ddl)):
                r = invoke(exe, ["--assurance","contract","--schema",str(path)],text)
                doc = json.loads(r.stdout)
                assert doc["status"] == status, (ddl,text,doc)
                if state and doc["diagnostic"]["code"].startswith("postgresql."):
                    assert doc["diagnostic"]["code"] == "postgresql."+state, (ddl,doc)
                actual = native(pg,"BEGIN; "+setup+"; "+text.rstrip(";")+"; "+call+"; ROLLBACK",state)
                if not state:
                    assert actual == result, (text,actual,result)
                controls += 1

        check(all_sources["event_trigger.sql",35], {"tables":[]}, "SELECT f1(); SELECT to_regclass('event_trigger_fire6')", "0\nevent_trigger_fire6")
        check(all_sources["event_trigger.sql",37], {"tables":[]}, "CALL p1(); SELECT to_regclass('event_trigger_fire7')", "event_trigger_fire7")
        check(all_sources["copy2.sql",120], {"tables":[table("vistest",[("s","text")])]},
              "SELECT truncate_in_subxact(); SELECT count(*) FROM vistest", "0", "CREATE TABLE vistest(s text); INSERT INTO vistest VALUES('before')")
        check(all_sources["transactions.sql",262], {"tables":[table("revalidate_bug",[("id","int")])]},
              "SELECT inverse(4),inverse(0)","0.25|0","CREATE TABLE revalidate_bug(id int)")
        meta = {"tables":[], "materializationState":{"actor":native(pg,"SELECT current_user"),"superuser":True,
                "ownedRoles":[],"schemas":["public","pg_catalog"],"usableSchemas":["public","pg_catalog"],
                "createSchemas":["public"],"creationSchema":"public","searchPath":["pg_catalog","public"],
                "closedNames":["mvtest1","mvtest2"],"otherRelations":[],"types":[],"stores":[]}}
        check(all_sources["matview.sql",148],meta,"SELECT mvtest_func(); SELECT relname,relispopulated FROM pg_class "
              "WHERE relname IN ('mvtest1','mvtest2') ORDER BY relname", "mvtest1|t\nmvtest2|f")
        plan = """CREATE FUNCTION explain_rows() RETURNS SETOF text LANGUAGE plpgsql AS $$
            DECLARE ln text; BEGIN FOR ln IN EXPLAIN (COSTS OFF) SELECT 1 LOOP
            RETURN NEXT ln; END LOOP; END$$"""
        check(plan, {"tables":[]}, "SELECT * FROM explain_rows()", "Result")
        plan_json = plan.replace("SETOF text","SETOF json").replace("ln text","ln json").replace("COSTS OFF","FORMAT JSON, COSTS OFF")
        check(plan_json, {"tables":[]}, "SELECT x->0->'Plan'->>'Node Type' FROM explain_rows() AS t(x)", "Result")
        check(all_sources["select_parallel.sql",111], {"tables":[table("tenk1",[("ten","int")])]},
              "SELECT count(*) > 0 FROM explain_parallel_sort_stats()", "t",
              "CREATE TABLE tenk1(ten int); INSERT INTO tenk1 VALUES(2),(5)")
        index_meta = {"tables":[dict(table("data",[("a","int"),("b","int")]),schema="public",exposeUnqualified=True)],
                      "indexState":{"indexes":[],"otherRelations":[]}}
        key = "DO $$ BEGIN ALTER TABLE data ADD PRIMARY KEY (a); ALTER TABLE public.data ADD CONSTRAINT distinct_b UNIQUE (b); END$$"
        check(key,index_meta,
              "SELECT conname,contype FROM pg_constraint WHERE conrelid='data'::regclass ORDER BY conname",
              "data_pkey|p\ndistinct_b|u", "CREATE TABLE data(a int,b int)")
        check("DO $$ BEGIN CREATE INDEX ON public.data(b); END$$",index_meta,
              "SELECT indexname FROM pg_indexes WHERE tablename='data'","data_b_idx", "CREATE TABLE data(a int,b int)")
        check("DO $$ BEGIN CREATE INDEX CONCURRENTLY ON public.data(b); END$$", index_meta, "SELECT 1", "",
              "CREATE TABLE data(a int,b int)","25001","invalid")
        bad_key = "DO $$ BEGIN ALTER TABLE data ADD PRIMARY KEY (a); ALTER TABLE data ADD PRIMARY KEY (b); END$$"
        check(bad_key,index_meta,"SELECT 1", "", "CREATE TABLE data(a int,b int)","42P16","invalid")
        view = """CREATE FUNCTION make_view() RETURNS integer LANGUAGE plpgsql AS $$
             BEGIN CREATE TEMPORARY VIEW value_view AS SELECT 17 AS v; RETURN v FROM value_view; END$$"""
        check(view,{"tables":[]},"SELECT make_view(); SELECT * FROM value_view","17\n17")
        trigger_meta = {"tables":[dict(table("trigger_ddl_table",[("col1","int"),("col2","int")]),schema="public",exposeUnqualified=True)],
                        "triggerInvocation":{"schema":"public","table":"trigger_ddl_table","operation":"insert","timing":"before","rowLevel":True},
                        "indexState":{"indexes":[],"otherRelations":[]}}
        for n in (425,428):
            check(all_sources["triggers.sql",n],trigger_meta,
                  "CREATE TRIGGER ddl_t BEFORE INSERT ON trigger_ddl_table FOR EACH ROW EXECUTE FUNCTION trigger_ddl_func(); "
                  "INSERT INTO trigger_ddl_table VALUES(1,2)", "", "CREATE TABLE trigger_ddl_table(col1 int,col2 int)",
                  "55006","invalid")
        ddl = """CREATE FUNCTION field_tg() RETURNS trigger LANGUAGE plpgsql AS $$
            DECLARE local_id int; BEGIN SELECT 6,7 INTO local_id,NEW.result;
            INSERT INTO logs VALUES (local_id+NEW.result) RETURNING value INTO NEW.result;
            RETURN NEW; END$$"""
        meta = {"tables":[dict(table("samples",[("id","int"),("result","int")]),schema="public",exposeUnqualified=True),
                          dict(table("logs",[("value","int")]),schema="public",exposeUnqualified=True)],
                "triggerInvocation":{"schema":"public","table":"samples","operation":"insert","timing":"before","rowLevel":True}}
        check(ddl,meta, "CREATE TRIGGER t BEFORE INSERT ON samples FOR EACH ROW EXECUTE FUNCTION field_tg(); "
              "INSERT INTO samples VALUES(1,2) RETURNING result; SELECT value FROM logs","13\n13",
              "CREATE TABLE samples(id int,result int); CREATE TABLE logs(value int)")
        wrong = ddl.replace("RETURNING value INTO NEW.result", "RETURNING value INTO NEW.absent_field")
        check(wrong,meta, "CREATE TRIGGER t BEFORE INSERT ON samples FOR EACH ROW EXECUTE FUNCTION field_tg(); "
              "INSERT INTO samples VALUES(1,2)", "", "CREATE TABLE samples(id int,result int); CREATE TABLE logs(value int)",
              "42703","invalid")
        creation = {"tables":[], "routineRegistry":{"searchPath":["public","pg_catalog"],"definitions":[]},
                    "routineCreation":{"currentSchema":"public","namespaces":["pg_catalog","public"],"writableSchemas":["public"],"mayReplaceAll":False}}
        nested = """DO $outer$ BEGIN CREATE FUNCTION public.nested_adder(x integer) RETURNS integer
            LANGUAGE plpgsql AS $inner$ BEGIN RETURN x+1; END $inner$; END $outer$"""
        check(nested,creation,"SELECT nested_adder(3)","4")
        nested2 = """DO $outer$ BEGIN CREATE PROCEDURE p_outer() LANGUAGE plpgsql AS $mid$ BEGIN
            CREATE FUNCTION n_leaf() RETURNS int LANGUAGE plpgsql AS $inner$ BEGIN RETURN 8; END $inner$;
            END $mid$; END $outer$"""
        check(nested2,creation,"CALL p_outer(); SELECT n_leaf()", "8")
        actor = native(pg,"SELECT current_user")
        database = native(pg,"SELECT current_database()")
        ext = {"tables":[], "extensionState":{"database":database,"actor":actor,"superuser":True,"databaseCreate":True,
               "ownedRoles":[],"schemas":["pg_catalog","public"],"creationSchema":"public","usableSchemas":["pg_catalog","public"],
               "searchPath":["pg_catalog","public"],"closedPackages":["plpgsql"],"packages":[],"closedObjects":[],"objects":[],
               "installed":[{"name":"plpgsql","owner":actor,"schema":"pg_catalog","version":"1.0","relocatable":False,
                             "requires":[],"comment":"PL/pgSQL procedural language","config":[]}]}}
        check("DO $$ BEGIN CREATE EXTENSION IF NOT EXISTS plpgsql; END$$",ext,
              "SELECT extversion FROM pg_extension WHERE extname='plpgsql'", "1.0")
        # The operator snapshot and implementation come from the same PostgreSQL session catalog.
        native(pg,CALLABLE_SETUP)
        op = "CREATE OPERATOR app.%~% (RIGHTARG=integer, FUNCTION=pg_catalog.int4um)"
        inv = json.loads(native(pg,"SET search_path=app; "+callable_snapshot()))
        oid = native(pg,"BEGIN; SET LOCAL search_path=app; "+op+"; SELECT 'app.%~%(NONE,integer)'::regoperator::oid; ROLLBACK")
        inv["freshOids"]=[int(oid)]
        check("DO $$ BEGIN "+op+"; END$$",{"tables":[],"callableDefinitionState":inv},
              "SELECT OPERATOR(app.%~%) 3","-3","SET LOCAL search_path=app")
    print(f"PASS: {controls} source/canonical native PL/pgSQL relation effects, field assignments and SQLSTATE comparisons")


if __name__ == "__main__":
    main()
