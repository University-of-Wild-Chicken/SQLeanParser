#!/usr/bin/env python3
"""Verify PG16 DROP routine identity lookup, permissions and real pg_depend deletion closures."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_assurance_cli import EXIT_CODES, ROOT
from check_create_schema_cli import native
from check_object_owner_cli import catalog_row, ROLES
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import run_batch

PROFILE = "sqlean-pg16-routine-drop-catalog-v0.1"
SEARCH = "SET search_path=r_drop, r_alt, pg_catalog, public;"
SCHEMAS = "'r_drop','r_alt','r_denied','r_owned','pg_catalog','public'"
USER_SCHEMAS = "'r_drop','r_alt','r_denied','r_owned'"
SETUP = r"""
CREATE ROLE drop_guest; CREATE ROLE drop_member; GRANT drop_member TO drop_guest;
CREATE SCHEMA r_drop; CREATE SCHEMA r_alt; CREATE SCHEMA r_denied;
CREATE SCHEMA r_owned AUTHORIZATION drop_guest;
GRANT USAGE ON SCHEMA r_drop,r_alt TO PUBLIC;
SET search_path=r_drop,r_alt,pg_catalog,public;
CREATE TABLE source_types(i integer, txt text);
CREATE FUNCTION overloaded(integer) RETURNS integer RETURN $1;
CREATE FUNCTION overloaded(text) RETURNS text RETURN $1;
CREATE FUNCTION bare() RETURNS integer RETURN 2;
CREATE FUNCTION r_alt.bare() RETURNS integer RETURN 3;
CREATE FUNCTION r_owned.as_guest() RETURNS integer RETURN 1;
CREATE FUNCTION memberfn() RETURNS integer RETURN 1;
ALTER FUNCTION memberfn() OWNER TO drop_member;
CREATE FUNCTION r_denied.blocked() RETURNS integer RETURN 1;
CREATE FUNCTION first_node(integer) RETURNS integer RETURN $1;
CREATE FUNCTION second_node(integer) RETURNS integer RETURN first_node($1);
CREATE FUNCTION last_node(integer) RETURNS integer RETURN second_node($1);
CREATE VIEW uses_first AS SELECT first_node(1) AS value;
CREATE FUNCTION free_node(integer) RETURNS int RETURN $1;
CREATE FUNCTION pair_node(integer) RETURNS int RETURN free_node($1);
CREATE FUNCTION a_trig() RETURNS trigger LANGUAGE plpgsql AS $$BEGIN RETURN NEW; END$$;
CREATE TRIGGER used_trigger BEFORE INSERT ON source_types FOR EACH ROW EXECUTE FUNCTION a_trig();
CREATE PROCEDURE mixed(IN i integer, OUT response text) LANGUAGE sql AS 'SELECT i::text';
CREATE PROCEDURE mixed(IN i integer, IN msg text) LANGUAGE sql AS 'SELECT 1';
CREATE PROCEDURE mixedout(IN i integer, OUT r text) LANGUAGE sql AS 'SELECT i::text';
CREATE PROCEDURE empty_proc() LANGUAGE sql AS 'SELECT 1';
CREATE FUNCTION vari(VARIADIC xs integer[]) RETURNS int RETURN 0;
CREATE AGGREGATE total(integer) (sfunc=int4pl, stype=integer);
CREATE FUNCTION extmember() RETURNS int RETURN 1;
ALTER EXTENSION plpgsql ADD FUNCTION extmember();
CREATE FUNCTION autodep() RETURNS int RETURN 1;
ALTER FUNCTION autodep() DEPENDS ON EXTENSION plpgsql;
CREATE TYPE r_drop.text AS ENUM ('test');
CREATE FUNCTION shadowed(r_drop.text) RETURNS int RETURN 1;
CREATE FUNCTION shadowed(pg_catalog.text) RETURNS int RETURN 1;
CREATE FUNCTION "odd name"(int) RETURNS int RETURN 1;
CREATE FUNCTION fmod(numeric) RETURNS int RETURN 1;
CREATE FUNCTION fmod(timestamptz) RETURNS int RETURN 2;
CREATE FUNCTION fmod(varchar) RETURNS int RETURN 3;
CREATE FUNCTION fmod(bit) RETURNS int RETURN 4;
CREATE FUNCTION U&"\0061lias"() RETURNS int RETURN 1;
"""
# Every comparison runs in its own transaction and rolls back. Cases that ask
# for two nonidentical overloads use the same object names in every iteration.
CASES = [
    ("FUNCTION fmod(postgres.pg_catalog.numeric)",None),
    ("FUNCTION fmod(otherdb.pg_catalog.numeric)","0A000"),("FUNCTION fmod(a.b.c.d)","42601"),
    ("FUNCTION fmod(postgres.pg_catalog.numeric(3,-1))",None),("FUNCTION fmod(numeric(1,2,3))","22023"),
    ("FUNCTION fmod(numeric(2,-1))",None),("FUNCTION fmod(DEC(18,4))",None),
    ("FUNCTION fmod(numeric(2001,-5000))","22023"),("FUNCTION fmod(numeric(1+2))","42601"),
    ("FUNCTION fmod(numeric(no_col))","22P02"),("FUNCTION fmod(timestamp(99) with time zone)",None),
    ("FUNCTION fmod(numeric(0xA,-2))",None),(r"FUNCTION fmod(numeric(U&'\0032'))",None),
    ("FUNCTION fmod(numeric($tag$4$tag$))",None),
    ("FUNCTION fmod(national char varying(3))",None),("FUNCTION fmod(nchar varying)",None),
    ("FUNCTION fmod(varchar(0))","22023"),("FUNCTION fmod(varchar(10485761))","22023"),
    ("FUNCTION fmod(bit(0))","22023"),("FUNCTION shadowed(r_drop.text(1+2))","42601"),
    ("FUNCTION IF EXISTS fmod(numeric(2000))","22023"),
    ("FUNCTION r_drop.*","42601"),("FUNCTION bad[1:2].fn","42601"),("FUNCTION missing, bad.*","42601"),
    ("FUNCTION shadowed(text)",None),("FUNCTION shadowed(pg_catalog.text)",None),
    ('FUNCTION "odd name"(int)',None),(r'FUNCTION U&"\0061lias"()',None),
    ("FUNCTION bare",None),("FUNCTION bare()",None),("FUNCTION postgres.r_drop.bare()",None),
    ("FUNCTION otherdb.r_drop.bare()","0A000"),("FUNCTION overloaded","42725"),
    ("FUNCTION IF EXISTS overloaded","42725"),("FUNCTION missing()","42883"),("FUNCTION IF EXISTS missing()",None),
    ("ROUTINE overloaded(int), overloaded(pg_catalog.text)",None),("ROUTINE bare(), bare, bare()",None),
    ("FUNCTION IF EXISTS missing, bare, missing2(r_drop.missing)",None),
    ("FUNCTION bare(), missing","42883"),("FUNCTION IF EXISTS no_schema.no_such_func()",None),
    ("FUNCTION no_schema.no_such_func()","3F000"),("FUNCTION missing(no_such_type)","42704"),
    ("FUNCTION IF EXISTS missing(no_type_schema.no_type)",None),("FUNCTION missing(no_type_schema.no_type)","3F000"),
    ("FUNCTION vari(VARIADIC xs int ARRAY[2])",None),("FUNCTION vari(IN int[3][]) ",None),
    ("FUNCTION overloaded(IN nominal integer, OUT ignored no_such_type)",None),
    ("FUNCTION overloaded(IN OUT i pg_catalog.text)",None),("FUNCTION overloaded(i IN integer)",None),
    ("FUNCTION overloaded(SETOF integer)",None),("FUNCTION overloaded(r_drop.source_types.txt%TYPE)",None),
    ("FUNCTION overloaded(SETOF source_types.i%TYPE)",None),("FUNCTION overloaded(source_types.missing%TYPE)","42703"),
    ("FUNCTION IF EXISTS overloaded(missing_table.missing%TYPE)",None),
    ("PROCEDURE mixed","42725"),("PROCEDURE mixed(integer,pg_catalog.text)","42725"),
    ("PROCEDURE IF EXISTS mixed(integer,pg_catalog.text)","42725"),("PROCEDURE mixed(IN integer, IN pg_catalog.text)",None),
    ("PROCEDURE mixed(IN a integer, OUT text)",None),("ROUTINE mixedout(integer,pg_catalog.text)",None),
    ("PROCEDURE mixedout(integer)",None),("PROCEDURE empty_proc",None),
    ("FUNCTION IF EXISTS empty_proc()","42809"),("PROCEDURE IF EXISTS bare()","42809"),
    ("FUNCTION total(integer)","42809"),("ROUTINE total(integer)",None),
    ("FUNCTION pg_catalog.abs(int)","2BP01"),("FUNCTION extmember() CASCADE","2BP01"),
    ("FUNCTION autodep() RESTRICT",None),("FUNCTION first_node(int) RESTRICT","2BP01"),
    ("FUNCTION first_node(int) CASCADE",None),("FUNCTION first_node(int), second_node(int)","2BP01"),
    ("FUNCTION free_node(int), pair_node(int) RESTRICT",None),("FUNCTION pair_node(int) RESTRICT",None),
    ("ROUTINE a_trig CASCADE",None),("ROUTINE a_trig RESTRICT","2BP01")]
GUEST = [("FUNCTION bare()","42501"),("FUNCTION r_owned.as_guest()",None),
         ("FUNCTION memberfn()",None),("FUNCTION r_denied.blocked()","42501"),
         ("FUNCTION IF EXISTS r_denied.missing()","42501")]


def queries():
    by_ns = f"IN (SELECT oid FROM pg_namespace WHERE nspname IN ({USER_SCHEMAS}))"
    funcs = f"pronamespace {by_ns} OR (pronamespace='pg_catalog'::regnamespace AND proname='abs')"
    types = (f"typnamespace {by_ns} OR (typnamespace='pg_catalog'::regnamespace AND typname IN "
             "('int4','int8','text','_int4','varchar','numeric','bit','timestamptz','name','bool','anyelement','anycompatiblearray','trigger','record'))")
    return [catalog_row("pg_namespace","nspname","nspowner",f"nspname IN ({SCHEMAS})"),
            catalog_row("pg_proc","proname","proowner",funcs,ns="pronamespace",kind="prokind",args="proargtypes::oid[]"),
            catalog_row("pg_type","typname","typowner",types,ns="typnamespace",kind="typtype",array_oid="nullif(typarray,0)"),
            catalog_row("pg_class","relname","relowner",f"relnamespace {by_ns}",ns="relnamespace",kind="relkind")]


def addr(c,o,i=0):
    return {"catalog":c,"oid":int(o),"subId":int(i)}


def key(a):
    return a["catalog"],a["oid"],a["subId"]


def covers(roots,a):
    c,o,i=a
    return a in roots or (c,o,0) in roots


def inventory(pg, object_queries=None, roots=None):
    objects = json.loads(native(pg,"SELECT json_agg(obj) FROM ("+" UNION ALL ".join(queries() if object_queries is None else object_queries)+") q"))
    proc_ids = [o["oid"] for o in objects if o["catalog"]=="pg_proc"]
    sigs = json.loads(native(pg,"SELECT json_agg(json_build_object('oid',oid::bigint,'allArgs',"
        "coalesce(proallargtypes,proargtypes::oid[])::bigint[])) FROM pg_proc WHERE oid=ANY(ARRAY["+",".join(map(str,proc_ids))+"]::oid[])"))
    class_ids = [o["oid"] for o in objects if o["catalog"]=="pg_class"]
    columns = json.loads(native(pg,"SELECT coalesce(json_agg(json_build_object('relation',attrelid::bigint,'number',attnum,"
        "'name',attname,'typeOid',atttypid::bigint)),'[]') FROM pg_attribute WHERE attnum>0 AND NOT attisdropped "
        "AND attrelid=ANY(ARRAY["+",".join(map(str,class_ids))+"]::oid[])"))
    raw = json.loads(native(pg,"SELECT json_agg(json_build_array(classid::regclass::text,objid::bigint,objsubid,"
        "refclassid::regclass::text,refobjid::bigint,refobjsubid,deptype)) FROM pg_depend"))
    edges=[(tuple(e[:3]),tuple(e[3:6]),e[6]) for e in raw]
    # Select the complete dependency component around the fixture objects. The
    # catalog comparison below independently observes which addresses disappear.
    component = {("pg_proc",o,0) for o in proc_ids} if roots is None else roots(objects)
    while True:
        seen = component | {a for a,b,k in edges if covers(component,b)} | {
            b for a,b,k in edges if covers(component,a) and k in ("i","e")}
        if seen == component:
            break
        component=seen
    incident = [(a,b,k) for a,b,k in edges if covers(component,a) or covers(component,b)]
    endpoints={x for a,b,k in incident for x in (a,b)}
    ordinary={(o["catalog"],o["oid"],0) for o in objects} | {("pg_class",c["relation"],c["number"]) for c in columns}
    graph=dict(columns=columns,temporarySchema=None,additional=[addr(*x) for x in sorted(endpoints-ordinary)],
        dependencies=[dict(dependent=addr(*a),referenced=addr(*b),kind=k) for a,b,k in incident],
        closed=[addr(*x) for x in sorted(component)],pinned=[addr(*x) for x in sorted(component) if x[1]<12000])
    return objects,sigs,graph


def state_for(pg, actor, fixture):
    objects,sigs,graph=fixture
    setup=SEARCH+" SET LOCAL ROLE "+actor+";"
    ctx=json.loads(native(pg, "BEGIN;"+setup+"""SELECT json_build_object('database',current_database(),'actor',current_user,
        'sessionUser',session_user,'roles',("""+ROLES.replace("ACTOR","current_user")+"""),
        'searchPath',current_schemas(true),'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE
        has_schema_privilege(current_user,oid,'USAGE')));ROLLBACK;"""))
    return {**graph,"names":{"owners":{**ctx,"objects":objects},"signatures":sigs,"relations":[],"members":[]}}


def surviving_sql(addresses):
    by_catalog=defaultdict(list)
    for c,o,i in addresses:
        by_catalog[c].append((o,i))
    pieces=[]
    for cat, keys in by_catalog.items():
        assert re.fullmatch(r"pg_[a-z_]+",cat),cat
        whole = [str(o) for o,i in keys if i==0]
        if whole:
            pieces.append(f"SELECT json_build_array('{cat}',oid::bigint,0) AS a FROM pg_catalog.{cat} WHERE oid IN ("+",".join(whole)+")")
        cols=[f"({o},{i})" for o,i in keys if i>0]
        if cols:
            assert cat=="pg_class",cat
            pieces.append("SELECT json_build_array('pg_class',attrelid::bigint,attnum) FROM pg_attribute "
                          "WHERE NOT attisdropped AND (attrelid,attnum) IN ("+",".join(cols)+")")
    return "SELECT coalesce(json_agg(a),'[]') FROM ("+" UNION ALL ".join(pieces)+") q"


def edge_key(edge):
    return (*key(edge["dependent"]),*key(edge["referenced"]),edge["kind"])


def observe_sql(nodes,edges):
    # Both catalogs are observed after DROP in the same rollback transaction.
    rows = []
    for c,o,i,rc,ro,ri,k in map(edge_key,edges):
        assert re.fullmatch(r"pg_[a-z_]+",c) and re.fullmatch(r"pg_[a-z_]+",rc)
        assert k in {"n","a","i","e","x","P","S"}
        rows.append(f"('{c}'::regclass,{o}::oid,{i},'{rc}'::regclass,{ro}::oid,{ri},'{k}'::\"char\")")
    dep = ("SELECT coalesce(json_agg(json_build_array(d.classid::regclass::text,d.objid::bigint,d.objsubid,"
           "d.refclassid::regclass::text,d.refobjid::bigint,d.refobjsubid,d.deptype)),'[]') FROM pg_depend d "
           "JOIN (VALUES "+",".join(rows)+") t(c,o,i,rc,ro,ri,k) ON "
           "(d.classid,d.objid,d.objsubid,d.refclassid,d.refobjid,d.refobjsubid,d.deptype)=(c,o,i,rc,ro,ri,k)")
    return f"SELECT json_build_object('nodes',({nodes}),'edges',({dep}))"


def cli(exe,args,sql):
    return subprocess.run([exe,*args],input=sql,text=True,capture_output=True,timeout=40)


def canonical(exe,sql):
    p=cli(exe,["--postgres"],sql)
    assert p.returncode==0,(sql,p.stderr)
    return p.stdout.strip().rstrip(";")


def corpus(exe):
    originals=[r for r in map(json.loads,(ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines())
               if r["grammar_family"]=="RemoveFuncStmt"]
    can=[r for r in map(json.loads,(ROOT/"fixtures/postgresql_grammar/production_witnesses.jsonl").read_text().splitlines())
         if r["mode"]=="default" and r["sql"].upper().startswith(("DROP FUNCTION","DROP ROUTINE","DROP PROCEDURE"))]
    generated=[r for r,t in zip(can,run_batch(can)) if "RemoveFuncStmt" in t.get("statementFamilies",[])]
    for r in originals+generated:
        sql=canonical(exe,r["sql"])
        assert canonical(exe,sql)==sql,r["sql"]
    print(f"PASS: {len(originals)} original and {len(generated)} production-generated DROP routine forms",flush=True)
    return originals


def report(exe,path,sql,tier,status):
    p=cli(exe,["--schema",str(path),"--assurance",tier],sql)
    r=json.loads(p.stdout)
    assert (p.returncode,r["status"],r["profile"])==(EXIT_CODES[status],status,PROFILE),(sql,r.get("diagnostic"),p.stderr,r["status"])
    return r


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--local-bin",required=True)
    p.add_argument("--sqlean",type=Path,default=ROOT/".lake/build/bin/sqlean")
    opts=p.parse_args()
    exe=str(opts.sqlean.resolve())
    originals=corpus(exe)
    with connection(opts) as pg,tempfile.TemporaryDirectory(prefix="routine-drop-") as tmp:
        native(pg,SETUP)
        inv=inventory(pg)
        tested=0
        path=Path(tmp)/"schema.json"
        for actor,cases in [("sqlean_test",CASES),("drop_guest",GUEST)]:
            state=state_for(pg,actor,inv)
            path.write_text(json.dumps({"tables":[],"routineDropState":state}))
            tracked={key(x) for x in state["additional"]+state["closed"]}
            tracked|={(o["catalog"],o["oid"],0) for o in state["names"]["owners"]["objects"]}
            tracked|={("pg_class",c["relation"],c["number"]) for c in state["columns"]}
            surviving=surviving_sql(tracked)
            observation=observe_sql(surviving,state["dependencies"])
            initial=json.loads(native(pg,observation))
            before=set(map(tuple,initial["nodes"]))
            assert set(map(tuple,initial["edges"]))==set(map(edge_key,state["dependencies"]))
            assert tracked==before
            for clause,code in cases:
                original="DROP "+clause.strip()
                for src in (original,canonical(exe,original)):
                    checked=report(exe,path,src,"contract","invalid" if code else "valid")
                    pre="BEGIN;"+SEARCH+"SET LOCAL ROLE "+actor+";"+src+";"
                    if code:
                        assert checked["diagnostic"]["code"]=="postgresql."+code,(src,checked["diagnostic"])
                        native(pg,pre,code)
                    else:
                        assert checked["outputColumns"]==[]
                        observed=json.loads(native(pg,pre+"RESET ROLE; SET LOCAL search_path=pg_catalog;"+observation+";ROLLBACK"))
                        after=set(map(tuple,observed["nodes"]))
                        removed=set(map(key,checked["removedAddresses"]))
                        assert before-after=={a for a in before if covers(removed,a)},(src,before-after,removed)
                        post=checked["outputRoutineDropState"]
                        assert set(map(edge_key,post["dependencies"]))==set(map(tuple,observed["edges"])),src
                        assert {key(x) for x in post["additional"]}=={key(x) for x in state["additional"] if key(x) in after}
                        assert {(o["catalog"],o["oid"],0) for o in post["names"]["owners"]["objects"]}=={
                            (o["catalog"],o["oid"],0) for o in state["names"]["owners"]["objects"] if (o["catalog"],o["oid"],0) in after}
                    tested+=1
            if actor=="sqlean_test":
                # Exact upstream SQL uses a fresh database without its upstream
                # setup. Compare observed SQLSTATEs in this declared fixture.
                for row in originals:
                    src=row["sql"]
                    out=subprocess.run([*pg,"-XqAt","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose","-c","BEGIN;"+SEARCH+src+" ROLLBACK;"],text=True,capture_output=True)
                    r=report(exe,path,src,"contract","invalid" if out.returncode else "valid")
                    if out.returncode:
                        assert "ERROR:  "+r["diagnostic"]["code"].split(".")[-1]+":" in out.stderr,(src,out.stderr,r)
                report(exe,path,"DROP PROCEDURE mixedout(IN int, OUT text)","checked","checked")
        print(f"PASS: {tested} source and canonical PostgreSQL routine-drop OID/dependency or SQLSTATE comparisons plus all {len(originals)} unchanged upstream sources")


if __name__=="__main__":
    main()
