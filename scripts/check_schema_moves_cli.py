#!/usr/bin/env python3
"""Check object namespace changes by their original PostgreSQL catalog OIDs."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXIT_CODES
from check_create_schema_cli import native
from check_object_owner_cli import catalog_row, ROLES, SETUP
from check_rename_cli import EXTRA, SEARCH, OBJECT_QUERIES, RELATIONS, MEMBERS, objects_sql
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import run_batch

PROFILE="sqlean-pg16-catalog-schema-moves-v0.1"
SETUP_MOVES="""
CREATE SCHEMA dst; CREATE SCHEMA occupied; CREATE SCHEMA inaccessible;
GRANT USAGE,CREATE ON SCHEMA dst TO PUBLIC;
CREATE TYPE occupied.shade AS ENUM ('red');
CREATE TYPE occupied.blocker AS ENUM ('red');
CREATE TYPE app.blocker AS (x integer);
CREATE TYPE app.conflict AS ENUM ('first');
CREATE TYPE occupied._conflict AS ENUM ('taken');
CREATE FUNCTION occupied.total(int) RETURNS int RETURN 1;
CREATE OPERATOR occupied.## (LEFTARG=integer, RIGHTARG=integer, FUNCTION=int4pl);
CREATE OPERATOR FAMILY occupied.grp USING btree;
CREATE OPERATOR FAMILY occupied.cls USING hash;
CREATE OPERATOR CLASS occupied.cls FOR TYPE integer USING hash FAMILY occupied.cls AS OPERATOR 1 =;
CREATE COLLATION occupied.cc FROM "C";
CREATE TEXT SEARCH CONFIGURATION occupied.cfg (COPY=pg_catalog.simple);
CREATE EXTENSION fuzzystrmatch WITH SCHEMA public;
CREATE SCHEMA alter1; CREATE SCHEMA alter2; CREATE SCHEMA alt_nsp2; CREATE SCHEMA test_schema;
CREATE TYPE alter1.ctype AS (v integer);
CREATE DOMAIN alter1.posint AS integer CHECK (VALUE>0);
CREATE FUNCTION alter1.same(a alter1.ctype,b alter1.ctype) RETURNS boolean RETURN a.v=b.v;
CREATE OPERATOR alter1.= (LEFTARG=alter1.ctype,RIGHTARG=alter1.ctype,FUNCTION=alter1.same);
CREATE CONVERSION alter1.latin1_to_utf8 FOR 'LATIN1' TO 'UTF8' FROM iso8859_1_to_utf8;
CREATE TEXT SEARCH PARSER alter1.prs (START=prsd_start,GETTOKEN=prsd_nexttoken,END=prsd_end,LEXTYPES=prsd_lextype);
CREATE TEXT SEARCH TEMPLATE alter1.tmpl (LEXIZE=dsimple_lexize);
CREATE TEXT SEARCH DICTIONARY alter1.dict (TEMPLATE=simple);
CREATE TEXT SEARCH CONFIGURATION alter1.cfg (COPY=pg_catalog.simple);
CREATE AGGREGATE alt_agg2(int) (sfunc=int4pl,stype=int);
CREATE FUNCTION alt_func1(int) RETURNS int RETURN 1;
CREATE COLLATION test11 FROM "C";
CREATE STATISTICS alt_stat2 ON a,b FROM pairs;
CREATE CONVERSION alt_conv2 FOR 'LATIN1' TO 'UTF8' FROM iso8859_1_to_utf8;
CREATE OPERATOR @+@ (LEFTARG=int, RIGHTARG=int, FUNCTION=int4pl);
CREATE OPERATOR FAMILY alt_opf2 USING hash;
CREATE OPERATOR CLASS alt_opc2 FOR TYPE integer USING hash FAMILY alt_opf2 AS OPERATOR 1 =;
CREATE TEXT SEARCH PARSER alt_ts_prs2 (START=prsd_start,GETTOKEN=prsd_nexttoken,END=prsd_end,LEXTYPES=prsd_lextype);
CREATE TEXT SEARCH TEMPLATE alt_ts_temp2 (LEXIZE=dsimple_lexize);
"""
# Every positive transaction is observed by object address before rollback.
CASES = [
    ("AGGREGATE total(integer)","dst",None),("AGGREGATE fun(integer)","dst","42809"),
    ("AGGREGATE total(integer)","occupied","42723"),
    ("PROCEDURE mixed(IN i integer, OUT response text)","dst",None),
    ("TYPE shade","dst",None),("DOMAIN small_id","dst",None),("TYPE small_id","dst",None),
    ("TYPE pair_type","dst",None),("TYPE pair_type","app",None),
    ("DOMAIN shade","dst","42809"),("TYPE pairs","dst","42809"),("TYPE _shade","dst","42809"),
    ("TYPE shade","occupied","42710"),("TYPE conflict","occupied","42710"),
    ("TYPE blocker","occupied","42710"),("TYPE nonexistent_schema.x","dst","3F000"),
    ("COLLATION cc","dst",None),("COLLATION cc","occupied","42710"),
    ("CONVERSION cv","dst",None),("STATISTICS st","dst",None),
    ("TEXT SEARCH DICTIONARY dict","dst",None),("TEXT SEARCH CONFIGURATION cfg","dst",None),
    ("TEXT SEARCH CONFIGURATION cfg","occupied","42710"),("TEXT SEARCH TEMPLATE tmpl","dst",None),
    ("TEXT SEARCH PARSER prs","dst",None),
    ("OPERATOR app.## (integer,integer)","dst",None),("OPERATOR app.## (integer,integer)","occupied","23505"),
    ("OPERATOR app.#+ (integer,integer)","dst","42883"),
    ("OPERATOR nonexistent_schema.## (integer,integer)","dst","42883"),
    ("OPERATOR FAMILY grp USING btree","dst",None),("OPERATOR CLASS cls USING btree","dst",None),
    ("OPERATOR CLASS cls USING btree","occupied",None),("OPERATOR FAMILY grp USING btree","occupied","42710"),
    ("OPERATOR FAMILY grp USING missing_method","dst","42704"),
    ("EXTENSION fuzzystrmatch","dst",None),("EXTENSION fuzzystrmatch","public",None),
    ("EXTENSION plpgsql","dst","0A000"),("EXTENSION plpgsql","pg_catalog",None),
    ("EXTENSION absent","dst","42704"),("COLLATION absent","dst","42704"),
    ("STATISTICS absent","dst","42704"),("TYPE shade","no_destination","3F000"),
    ('TYPE postgres.app."shade"',"dst",None),("TYPE otherdb.app.shade","dst","0A000"),
]
GUEST=[
    ("TEXT SEARCH DICTIONARY dict","dst","42501"),("TEXT SEARCH PARSER prs","dst","42501"),
    ("TYPE shade","dst","42501"),("TEXT SEARCH DICTIONARY dict","app","42501"),
    ("EXTENSION fuzzystrmatch","dst","42501"),("TYPE inaccessible.missing","dst","42501"),
]
COLUMNS=dict(pg_proc="pronamespace",pg_type="typnamespace",pg_class="relnamespace",pg_constraint="connamespace",
 pg_collation="collnamespace",pg_conversion="connamespace",pg_operator="oprnamespace",pg_opclass="opcnamespace",
 pg_opfamily="opfnamespace",pg_ts_dict="dictnamespace",pg_ts_config="cfgnamespace",
 pg_ts_template="tmplnamespace",pg_ts_parser="prsnamespace",pg_statistic_ext="stxnamespace",pg_extension="extnamespace")

def query(pg,q): return json.loads(native(pg,q))

def list_sql(cat,vals):
    return ",".join(str(o["oid"]) for o in vals if o["catalog"]==cat) or "NULL"

def location_sql(objects,members):
    selects=[]
    for cat,col in COLUMNS.items():
        ids=list_sql(cat,objects+members)
        selects.append(f"SELECT '{cat}' cat,oid AS id,{col} AS n FROM {cat} WHERE oid IN ({ids})")
    source=" UNION ALL ".join(selects)
    desc="""coalesce(json_agg(json_build_object('address',json_build_object('catalog',cat,'oid',id::bigint,'subId',0),
        'schemaOid',n::bigint) ORDER BY cat,id),'[]')"""
    return f"""WITH registered AS ({source}) SELECT json_build_object(
        'locations',(SELECT {desc} FROM registered),
        'dependencies',(SELECT {desc} FROM (
            SELECT r.cat,r.id,d.refobjid AS n FROM registered r JOIN pg_depend d
            ON d.classid=r.cat::regclass AND d.objid=r.id AND d.objsubid=0
            WHERE d.deptype='n' AND d.refclassid='pg_namespace'::regclass) deps))"""

def snapshot(pg,role,spelling):
    scopes=" IN ("+",".join("'"+name+"'::regnamespace" for name in
        ["app","dst","occupied","alter1","alter2","alt_nsp2","test_schema"])+")"
    operators=set(re.findall(r"[@#+=-]+",spelling)) | {"##","="}
    operator_sql=",".join("'"+op+"'" for op in operators)
    queries=[q.replace("='app'::regnamespace",scopes) for q in OBJECT_QUERIES
             if "FROM pg_namespace o" not in q]
    for i,q in enumerate(queries):
        if "FROM pg_proc o" in q:
            queries[i]=q+" OR (pronamespace='public'::regnamespace AND oid IN (SELECT objid FROM pg_depend WHERE " \
                "classid='pg_proc'::regclass AND refclassid='pg_extension'::regclass AND deptype='e'))"
        if "FROM pg_operator o" in q:
            queries[i]=q+f" OR (oprnamespace='pg_catalog'::regnamespace AND oprname IN ({operator_sql}))"
    queries.extend([catalog_row("pg_namespace","nspname","nspowner","true"),
                    catalog_row("pg_extension","extname","extowner","true")])
    objects=query(pg,objects_sql(queries))
    members=query(pg,MEMBERS.replace("CLASSES",list_sql("pg_class",objects)).replace("TYPES",list_sql("pg_type",objects)))
    relations=query(pg,RELATIONS.replace("c.relnamespace='app'::regnamespace","c.oid IN ("+list_sql("pg_class",objects)+")"))
    rs=query(pg,ROLES.replace("ACTOR","'"+role+"'::name"))
    sigs=query(pg,"SELECT json_agg(json_build_object('oid',oid::bigint,'allArgs',coalesce(proallargtypes,proargtypes::oid[])::bigint[])) FROM pg_proc WHERE oid IN ("+list_sql("pg_proc",objects)+")")
    usable=query(pg,"SELECT json_agg(nspname) FROM pg_namespace WHERE has_schema_privilege('"+role+"',oid,'USAGE')")
    owners=dict(database="postgres",actor=role,sessionUser=native(pg,"SELECT session_user"),roles=rs,
                searchPath=["app","pg_catalog","public"],usableSchemas=usable,objects=objects)
    words=set(re.findall(r"[a-z_][a-z0-9_]*|[@#+=-]+",spelling.lower()))
    universe={(o["catalog"],o["name"]) for o in objects} | {(c,n) for c in [*COLUMNS,"pg_namespace"] for n in words}
    # Assert closure only for names with every matching OID observed. Each object's
    # class has its own name attribute and collation lookup uses the database encoding.
    names=dict(pg_type="typname",pg_operator="oprname",pg_collation="collname",pg_proc="proname",
        pg_ts_template="tmplname",pg_ts_dict="dictname",pg_ts_parser="prsname",pg_ts_config="cfgname",
        pg_opclass="opcname",pg_opfamily="opfname",pg_class="relname",pg_statistic_ext="stxname",
        pg_extension="extname",pg_conversion="conname",pg_namespace="nspname")
    closed=[]
    for c,attr in names.items():
        requested={n for cat,n in universe if cat==c}
        terms=",".join("'"+n.replace("'","''")+"'" for n in requested)
        compatible=" AND collencoding IN (-1,pg_char_to_encoding(current_setting('server_encoding')))" if c=="pg_collation" else ""
        missing=native(pg,f"SELECT DISTINCT {attr} FROM {c} WHERE {attr} IN ({terms}) AND oid NOT IN ({list_sql(c,objects)})"+compatible)
        closed.extend((c,n) for n in requested-set(missing.splitlines()))
    inventory=dict(owners=owners,relations=relations,members=members,signatures=sigs)
    cat=dict(inventory=inventory,closedNames=sorted(closed),casts=[],transforms=[],loCompatPrivileges=False,
             descriptions=[],membership=[])
    extensions=query(pg,"""SELECT json_agg(json_build_object('oid',e.oid::bigint,'relocatable',extrelocatable,
      'members',ARRAY(SELECT json_build_object('catalog',classid::regclass::text,'oid',objid::bigint,'subId',objsubid)
          FROM pg_depend WHERE refclassid='pg_extension'::regclass AND refobjid=e.oid AND deptype='e'),
      'noRelocate',ARRAY[]::bigint[])) FROM pg_extension e""")
    q=location_sql(objects,members)
    state=dict(catalog=cat,**query(pg,q),extensions=extensions,
               defaultConversions=query(pg,"SELECT coalesce(json_agg(json_build_array(oid::bigint,json_build_array(conforencoding,contoencoding))),'[]') FROM pg_conversion WHERE condefault AND oid IN ("+list_sql("pg_conversion",objects)+")"),
               accessMethods=query(pg,"SELECT json_agg(amname) FROM pg_am"))
    return state,q

def render(exe,src):
    p=subprocess.run([exe,"--postgres"],input=src,text=True,capture_output=True,timeout=30)
    assert p.returncode==0,(src,p.stderr)
    return p.stdout.strip().rstrip(";")

def corpus(exe):
    concrete=[r for r in map(json.loads,(ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines())
              if r["grammar_family"]=="AlterObjectSchemaStmt"]
    generated=[r for r in map(json.loads,(ROOT/"fixtures/postgresql_grammar/production_witnesses.jsonl").read_text().splitlines())
               if r["mode"]=="default" and "SET SCHEMA" in r["sql"].upper() and r["sql"].upper().startswith("ALTER ")]
    generated=[r for r,tree in zip(generated,run_batch(generated)) if "AlterObjectSchemaStmt" in tree.get("statementFamilies",[])]
    assert len(concrete)==50
    synthetic=[r for r in json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text())
               if r["grammar_family"]=="AlterObjectSchemaStmt"]
    rejected=[r["sql"] for r in synthetic if r["sql"].startswith("ALTER AGGREGATE witness_1 . *")]
    assert len(synthetic)==50 and len(rejected)==1
    for sql in rejected:
        proc=subprocess.run([exe,"--postgres"],input=sql,text=True,capture_output=True,timeout=30)
        assert proc.returncode==1,(sql,proc.stdout)
    for r in concrete+generated+[r for r in synthetic if r["sql"] not in rejected]:
        canonical=render(exe,r["sql"])
        assert render(exe,canonical)==canonical,(r["sql"],canonical)
    return concrete,len(generated),rejected

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--sqlean",type=Path,default=ROOT/".lake/build/bin/sqlean")
    ap.add_argument("--local-bin",required=True);args=ap.parse_args()
    exe=args.sqlean.resolve()
    rows,generated,rejected=corpus(exe)
    print(f"PASS: 50 original and {generated} generated ALTER SET SCHEMA round trips",flush=True)
    special=re.compile(r"^alter\s+(aggregate|collation|conversion|domain|extension|operator|statistics|text|type)\s",re.I)
    unchanged=[r["sql"].rstrip(";") for r in rows if special.match(r["sql"].strip())]
    assert len(unchanged)==25
    with connection(args) as pg,TemporaryDirectory() as temp:
        for sql in rejected: native(pg,sql,"42601")
        native(pg,SETUP+SEARCH+EXTRA+SETUP_MOVES)
        path=Path(temp)/"schema.json"
        count=0
        for role,cases in [(native(pg,"SELECT session_user"),CASES),("unpriv",GUEST)]:
            sqls=[(f"ALTER {target} SET SCHEMA {dst}",error) for target,dst,error in cases]
            if role=="sqlean_test":
                for source in unchanged:
                    run=subprocess.run([*pg,"-XAtq","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose","-c",
                        "BEGIN;"+SEARCH+source+";ROLLBACK"],capture_output=True,text=True,timeout=30)
                    m=re.search(r"ERROR:\s+([A-Z0-9]{5}):",run.stderr)
                    assert (not run.returncode) or m,(source,run.stderr)
                    sqls.append((source,m[1] if m else None))
            state,observe=snapshot(pg,role," ".join(q for q,_ in sqls))
            path.write_text(json.dumps({"tables":[],"schemaMoveState":state}))
            for q,error in sqls:
                for src in (q,render(exe,q)):
                    prefix="BEGIN;"+SEARCH+"SET LOCAL ROLE "+role+";"+src+";"
                    proc=subprocess.run([exe,"--schema",str(path),"--assurance","contract"],text=True,input=src,capture_output=True,timeout=30)
                    out=json.loads(proc.stdout)
                    expected="invalid" if error else "valid"
                    assert (out["status"],out["profile"],proc.returncode)==(expected,PROFILE,EXIT_CODES[expected]),(src,out)
                    if error:
                        assert out["diagnostic"]["code"]=="postgresql."+error,(src,out)
                        native(pg,prefix,error)
                    else:
                        actual=query(pg,prefix+"RESET ROLE;"+observe+";ROLLBACK")
                        assert out["outputNamespaces"]==actual,(src,out["outputNamespaces"],actual)
                    count+=1
    print(f"PASS: {count} PostgreSQL namespace row, pg_depend edge, role and SQLSTATE comparisons, including all {len(unchanged)} upstream expanded-target sources; 49 accepted and one native grammar-action rejection in the synthetic family")

if __name__=="__main__":
    main()
