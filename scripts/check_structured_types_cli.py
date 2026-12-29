#!/usr/bin/env python3
"""Compare range constructors, casts, composite attributes and collations with stock PostgreSQL."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXIT_CODES
from check_base_types_cli import canonical, invoke, snapshot_query, sql_names
from check_create_schema_cli import native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-range-composite-types-v0.1"
BUILTINS = {"int4", "text", "varchar", "json", "anyelement", "numeric"}
TARGETS = {"r", "r_multirange", "textrange1", "textmultirange1", "m",
           "c", "collate_dep_test2", "witness_1", "missing", "diff", "canonical"}
NAMES = BUILTINS | TARGETS | {"_" + n for n in TARGETS} | {"_r_1"}
SPACES = "('app','later','pg_catalog','public','blocked')"
def aggregate(sql):
    return "(SELECT COALESCE(jsonb_agg(to_jsonb(q)), '[]'::jsonb) FROM (" + sql + ") q)"

def snapshot(names=NAMES, builtins=BUILTINS, targets=TARGETS, *, collations=("C","default","test0")):
    base = snapshot_query(names, builtins, targets)
    colls = aggregate("""SELECT c.oid::bigint,n.nspname AS schema,collname AS name,pg_get_userbyid(c.collowner) AS owner,
        CASE WHEN collencoding>=0 THEN pg_encoding_to_char(collencoding) END AS encoding,collprovider AS provider,
        collversion AS stored,NULL::text AS actual,false AS observed FROM pg_collation c JOIN pg_namespace n ON n.oid=c.collnamespace
        WHERE collname IN ('C','default','test0') ORDER BY c.oid""")
    if collations != ("C","default","test0"):
        colls = colls.replace("('C','default','test0')", "(" + sql_names(collations) + ")")
    schemas = "ARRAY(SELECT nspname FROM pg_namespace WHERE nspname IN "+SPACES+" ORDER BY oid)"
    col = f"""jsonb_build_object('database',current_database(),'encoding',current_setting('server_encoding'),
        'superuser',c->'superuser','ownedRoles',c->'owned','schemas',{schemas},
        'usable',ARRAY(SELECT nspname FROM pg_namespace WHERE nspname IN {SPACES} AND has_schema_privilege(oid,'USAGE') ORDER BY oid),
        'searchPath',current_schemas(true),'collations',{colls})"""
    classes = aggregate("""SELECT o.oid::bigint, n.nspname AS schema,opcname AS name,opcintype::bigint AS input,opcdefault AS "defaultClass"
        FROM pg_opclass o JOIN pg_namespace n ON n.oid=o.opcnamespace WHERE opcmethod=(SELECT oid FROM pg_am WHERE amname='btree') ORDER BY o.oid""")
    ranges = aggregate("""SELECT rngtypid::bigint AS oid,rngsubtype::bigint AS subtype,rngmultitypid::bigint AS multi,rngcollation::bigint AS collation,
        rngsubopc::bigint AS opclass,rngcanonical::oid::bigint AS canonical,rngsubdiff::oid::bigint AS difference
        FROM pg_range JOIN pg_type ON pg_type.oid=rngtypid WHERE typnamespace IN ('app'::regnamespace,'later'::regnamespace) ORDER BY rngtypid""")
    constructors = aggregate("""SELECT p.oid::bigint,p.prosrc AS source,p.proisstrict AS strict,p.provariadic::bigint AS variadic,d.refobjid::bigint AS parent,
        p.proowner::bigint AS owner,p.provolatile AS volatility,p.proparallel AS parallel FROM pg_proc p
        JOIN pg_depend d ON d.classid='pg_proc'::regclass AND d.objid=p.oid AND d.refclassid='pg_type'::regclass AND d.deptype='i'
        WHERE p.pronamespace IN ('app'::regnamespace,'later'::regnamespace) ORDER BY p.oid""")
    casts = aggregate("""SELECT c.oid::bigint,castsource::bigint AS source,casttarget::bigint AS target,castfunc::bigint AS function,
        castcontext AS context,castmethod AS method FROM pg_cast c JOIN pg_type t ON t.oid=castsource
        WHERE t.typnamespace IN ('app'::regnamespace,'later'::regnamespace) ORDER BY c.oid""")
    attrs = aggregate("""SELECT attname AS name,atttypid::bigint AS oid,atttypmod AS modifier,attcollation::bigint AS collation
        FROM pg_attribute WHERE attrelid=r.oid AND attnum>0 AND NOT attisdropped ORDER BY attnum""")
    composites = aggregate(f"""SELECT r.oid::bigint AS relation,reltype::bigint AS type,{attrs} AS attributes FROM pg_class r
        WHERE relkind='c' AND relnamespace IN ('app'::regnamespace,'later'::regnamespace) ORDER BY r.oid""")
    procids = "SELECT (p->>'oid')::oid AS oid FROM jsonb_array_elements(c->'routines') p"
    typeids = "SELECT (t->>'oid')::oid AS oid FROM jsonb_array_elements(c->'types') t"
    return f"""WITH catalog(c) AS (SELECT to_jsonb(rowdata) FROM ({base}) b(rowdata))
      SELECT jsonb_build_object('catalog',c,'collations',{col},
        'createSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE nspname IN {SPACES} AND has_schema_privilege(oid,'CREATE') ORDER BY oid),
        'closedCollations',ARRAY[{sql_names(collations)},'missing'],'typeUsage',ARRAY(SELECT oid::bigint FROM ({typeids}) t WHERE has_type_privilege(oid,'USAGE') ORDER BY oid),
        'classes',{classes},'closedOpclassTypes',ARRAY(SELECT oid::bigint FROM ({typeids}) t ORDER BY oid),
        'binaryCoercions',COALESCE((SELECT jsonb_agg(jsonb_build_array(castsource::bigint,casttarget::bigint) ORDER BY castsource,casttarget)
           FROM pg_cast WHERE castmethod='b' AND castcontext='i' AND castsource IN ({typeids})),'[]'::jsonb),
        'executable',ARRAY(SELECT oid::bigint FROM ({procids}) p WHERE has_function_privilege(oid,'EXECUTE') ORDER BY oid),
        'immutable',ARRAY(SELECT oid::bigint FROM pg_proc WHERE oid IN ({procids}) AND provolatile='i' ORDER BY oid),
        'ranges',{ranges},'constructors',{constructors},'casts',{casts},'composites',{composites},
        'closedRelations',ARRAY[{sql_names(targets)}],'existingRelations',COALESCE((SELECT jsonb_agg(jsonb_build_array(nspname,relname) ORDER BY r.oid)
        FROM pg_class r JOIN pg_namespace n ON r.relnamespace=n.oid WHERE nspname IN ('app','later')),'[]'::jsonb),'freshObjects','[]'::jsonb) FROM catalog"""

RANGE = 'CREATE TYPE textrange1 AS RANGE(subtype=text, collation="C")'
COMPOSITE = 'CREATE TYPE collate_dep_test2 AS (x int,y text COLLATE test0)'
DIFF = 'CREATE FUNCTION diff(int,int) RETURNS float8 IMMUTABLE LANGUAGE sql AS $$ SELECT ($1-$2)::float8 $$;'
CASES = [
    (RANGE, '', None), (COMPOSITE, '', None),
    ('CREATE TYPE r AS RANGE(subtype=int4)', '', None),
    ('CREATE TYPE r AS RANGE(subtype=varchar,subtype_opclass=text_ops)', '', None),
    ('CREATE TYPE r AS RANGE(subtype=varchar)', '', None),
    ('CREATE TYPE r AS RANGE(subtype=integer,multirange_type_name=later.m,subtype_diff=diff)', DIFF, None),
    ('CREATE TYPE r AS RANGE(subtype=int4)', 'CREATE TYPE r;', None),
    ('CREATE TYPE r AS RANGE(subtype=int4)', 'CREATE TYPE _r;', None),
    ("CREATE TYPE c AS (v numeric(5,'2'))", '', None),
    ("CREATE TYPE c AS (v numeric(5,'-2'))", '', None),
    ("CREATE TYPE c AS (v numeric(5,1+1))", '', '42601'),
    ("CREATE TYPE c AS (v numeric(0,'2'))", '', '22023'),
    ('CREATE TYPE c AS (title varchar(12) COLLATE "C",other text COLLATE app.test0)', '', None),
    ('CREATE TYPE c AS (a text COLLATE "C",a integer)', '', '42701'),
    ('CREATE TYPE c AS (a integer COLLATE "C")', '', '42804'),
    ('CREATE TYPE c AS (a text COLLATE missing)', '', '42704'),
    ('CREATE TYPE r AS RANGE(witness_1)', '', '42601'), ('CREATE TYPE r AS RANGE(collation="C")', '', '42601'),
    ('CREATE TYPE r AS RANGE(subtype=integer,subtype=text)', '', '42601'),
    ('CREATE TYPE r AS RANGE(subtype=missing)', '', '42704'),
    ('CREATE TYPE r AS RANGE(subtype=json)', '', '42704'),
    ('CREATE TYPE r AS RANGE(subtype=int4,collation="C")', '', '42809'),
    ('CREATE TYPE r AS RANGE(subtype=int4,subtype_opclass=text_ops)', '', '42804'),
    ('CREATE TYPE r AS RANGE(subtype=text,subtype_opclass=missing)', '', '42704'),
    ('CREATE TYPE r AS RANGE(subtype=text,collation=missing)', '', '42704'),
    ('CREATE TYPE r AS RANGE(subtype=int4,canonical=canonical)', '', '42P17'),
    ('CREATE TYPE r AS RANGE(subtype=int4,subtype_diff=missing)', '', '42883'),
    ('CREATE TYPE r AS RANGE(subtype=int4,subtype_diff=diff)', DIFF.replace('IMMUTABLE','STABLE'), '42P17'),
    ('CREATE TYPE r AS RANGE(subtype=int4,subtype_diff=diff)', DIFF+"REVOKE EXECUTE ON FUNCTION diff(int,int) FROM PUBLIC;SET LOCAL ROLE guest;", '42501'),
    ('CREATE TYPE r AS RANGE(subtype=int4)', 'SET LOCAL ROLE guest;', None),
    ('CREATE TYPE blocked.r AS RANGE(subtype=int4)', 'SET LOCAL ROLE guest;', '42501'),
]

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--sqlean',type=Path,default=ROOT/'.lake/build/bin/sqlean')
    cli.add_argument('--local-bin',required=True)
    args=cli.parse_args(); exe=args.sqlean.resolve()
    rows = [json.loads(line) for line in (ROOT/'fixtures/statement_families/concrete.jsonl').read_text().splitlines()]
    real=[r['sql'] for r in rows if r['grammar_family']=='DefineStmt' and re.search(r'create\s+type\s+.*\bas\s*(?:range\s*\(|\([^;]*collate\s)',r['sql'],re.I)]
    synth=json.loads((ROOT/'fixtures/postgresql_grammar/synthetic.json').read_text())
    generated=[r['sql'] for r in synth if r['grammar_family']=='DefineStmt' and 'as range' in r['sql'].lower()]
    assert len(real)==2
    for sql in real+generated:
        form=canonical(exe,sql)
        assert canonical(exe,form)==form,sql
    q=snapshot(); count=0
    with connection(args) as pg, TemporaryDirectory() as tmp:
        assert native(pg,'SHOW server_version_num')=='160015'
        native(pg,'CREATE SCHEMA app;CREATE SCHEMA later;CREATE SCHEMA blocked;CREATE ROLE guest;GRANT USAGE,CREATE ON SCHEMA app,later TO guest;CREATE COLLATION app.test0 FROM "C"')
        schema=Path(tmp)/'state.json'
        for sql,setup,expected in CASES:
            head='BEGIN; SET LOCAL search_path=app,later,pg_catalog;'+setup
            for cmd in (sql,canonical(exe,sql)):
                raw=subprocess.run(pg+['-XAtq','-v','ON_ERROR_STOP=1','-v','VERBOSITY=verbose'],
                    input=head+q+';'+cmd+';'+q+';ROLLBACK;',capture_output=True,text=True)
                error=re.search(r'ERROR:\s+([A-Z0-9]{5}):',raw.stderr)
                code=error.group(1) if error else None
                assert code==expected and (raw.returncode!=0)==bool(code),(sql,cmd,expected,raw.stderr)
                records=list(map(json.loads,raw.stdout.splitlines()))
                state=records[0]
                old={r['oid'] for r in state['catalog']['types']}
                if not code:
                    observed=records[1]
                    state['catalog']['freshOids']=[r['oid'] for r in observed['catalog']['types'] if r['oid'] not in old]
                    state['freshObjects']=sorted([r['oid'] for r in observed['constructors']+observed['casts'] if r not in state['constructors']+state['casts']]+
                        [r['relation'] for r in observed['composites'] if r not in state['composites']])
                else:
                    state['catalog']['freshOids']=list(range(900000,900010));state['freshObjects']=list(range(910000,910010))
                schema.write_text(json.dumps({'schemas':[],'tables':[],'structuredTypeState':state}))
                for tier in ('contract','checked'):
                    p=invoke(exe,['--assurance',tier,'--schema',str(schema)],cmd)
                    doc=json.loads(p.stdout);want=('invalid' if code else 'valid') if tier=='contract' else ('rejected' if code else 'checked')
                    assert (doc['profile'],doc['status'],p.returncode)==(PROFILE,want,EXIT_CODES[want]),(sql,cmd,doc,p.stderr)
                    if code:
                        assert doc['diagnostic']['code']=='postgresql.'+code,(sql,doc)
                    else:
                        after=doc['outputStructuredTypeState']
                        for key in ('types','routines'):
                            got=sorted(after['catalog'][key],key=lambda r:r['oid'])
                            assert got==observed['catalog'][key],(sql,key,[r for r in got if r not in observed['catalog'][key]],[r for r in observed['catalog'][key] if r not in got])
                        for key in ('ranges','constructors','casts','composites','existingRelations'):
                            assert after[key]==observed[key],(sql,key,after[key],observed[key])
                        assert not after['freshObjects'] and not after['catalog']['freshOids'],sql
                count+=1
    print(f'PASS: {len(real)} upstream and {len(generated)} generated round trips, {count} native range/composite SQLSTATE and catalog comparisons in both assurance tiers')

if __name__=='__main__':
    main()
