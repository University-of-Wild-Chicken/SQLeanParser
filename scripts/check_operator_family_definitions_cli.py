#!/usr/bin/env python3
"""Compare pg_opclass, pg_opfamily, pg_amop, pg_amproc and internal dependencies on PostgreSQL 16."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT
from check_base_types_cli import canonical, invoke, sql_names
from check_conversion_cli import snapshot
from check_create_schema_cli import native
from check_postgresql_cli import connection

PROFILE = 'sqlean-pg16-operator-family-definitions-v0.1'
SEARCH = 'SET search_path=app,public;'
FAMILIES = {'AlterOpFamilyStmt','CreateOpClassStmt','CreateOpFamilyStmt','DropOpClassStmt','DropOpFamilyStmt'}
TYPES = {'int2','int4','int8','internal','void','text','oid','bool','macaddr','uuid','box','ctype','myint',
         'int8alias1','int8alias2','absent','invalid_storage','float8','float4','name','bit','bpchar','varchar','numeric','interval','timestamp'}
ROUTINES = {'int8alias1cmp','btint4cmp','btint42cmp','hashint4','hashint4extended','btequalimage','btint4sortsupport','int4pl','absent',
            'my_cmp','my_op_cmp','part_hashtext_length','part_hashint4_noop','fn_opf12','fn_opf13','fn_opf14','fn_opf15',
            'test_opclass_options_func','dummy_hashint4','myinthash','my_int4_sort','at_test_sql_partop','authorization',
            'gist_box_consistent','gist_box_union','gist_box_penalty','gist_box_picksplit','gist_box_same','witness_1'}
OPS = {'<<','&<','&&','&>','>>','~=','@>','<@','&<|','<<|','|>>','|&>','<^','=^','>^','===','<','<=','=','>=','>','~','+','<->'}
CASES = [
    'CREATE OPERATOR CLASS fresh FOR TYPE SETOF integer USING btree AS STORAGE int',
    'CREATE OPERATOR CLASS fresh FOR TYPE SETOF int ARRAY[7] USING hash AS STORAGE int[]',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS FUNCTION 1 btint4cmp',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS FUNCTION 1 btint4cmp, OPERATOR 1 public.<^',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS OPERATOR 1 public.<^,OPERATOR 2 public.<^',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS FUNCTION 1 btint4cmp,FUNCTION 1 btint4cmp',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS OPERATOR 1 + (NONE, int)',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS OPERATOR 1 + (int, NONE)',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS STORAGE int, STORAGE int',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS STORAGE text',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING gist AS STORAGE text',
    'CREATE OPERATOR CLASS fresh DEFAULT FOR TYPE int USING hash AS STORAGE int',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS FUNCTION 1 hashint4',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS FUNCTION 4 (int,text) btequalimage(oid)',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS OPERATOR 1 +',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING gist AS OPERATOR 1 < FOR ORDER BY integer_ops',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS OPERATOR 1 < FOR ORDER BY absent',
    'ALTER OPERATOR FAMILY alt_opf9 USING gist ADD FUNCTION 1 (int) btint4cmp',
    'ALTER OPERATOR FAMILY alt_opf9 USING gist ADD FUNCTION 3 (int) btint4cmp',
    'ALTER OPERATOR FAMILY alt_opf9 USING gist ADD OPERATOR 2 + (int,int) FOR ORDER BY integer_ops',
    'ALTER OPERATOR FAMILY alt_opf4 USING btree DROP FUNCTION 2 (SETOF int)',
    'ALTER OPERATOR FAMILY alt_opf4 USING btree DROP FUNCTION 1 (SETOF int)',
    'ALTER OPERATOR FAMILY integer_ops USING btree DROP OPERATOR 1 (int,int)',
    'ALTER OPERATOR FAMILY alt_opf4 USING btree ADD FUNCTION 1 btint4cmp',
    'ALTER OPERATOR FAMILY alt_opf4 USING btree ADD FUNCTION 2 (int) btint4sortsupport(internal)',
    'ALTER OPERATOR FAMILY alt_opf9 USING gist ADD FUNCTION 1 btint4cmp',
    'ALTER OPERATOR FAMILY alt_opf4 USING btree DROP OPERATOR 1 (absent,int,int)',
    'DROP OPERATOR CLASS bound USING btree',
    'DROP OPERATOR CLASS IF EXISTS absent USING heap',
    'DROP OPERATOR FAMILY alt_opf4 USING btree CASCADE',
    'CREATE OPERATOR FAMILY app.fresh USING heap',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING heap AS STORAGE int',
    'ALTER OPERATOR FAMILY fresh USING heap ADD STORAGE int',
]
SETUP = """
CREATE SCHEMA app; CREATE SCHEMA alt_nsp6;
SET search_path=app,public;
CREATE ACCESS METHOD gist2 TYPE INDEX HANDLER gisthandler;
CREATE FUNCTION my_cmp(int,int) RETURNS int LANGUAGE internal IMMUTABLE AS 'btint4cmp';
CREATE FUNCTION my_op_cmp(int,int) RETURNS int LANGUAGE internal IMMUTABLE AS 'btint4cmp';
CREATE FUNCTION part_hashint4_noop(int,bigint) RETURNS bigint LANGUAGE internal IMMUTABLE AS 'hashint4extended';
CREATE FUNCTION part_hashtext_length(text,bigint) RETURNS bigint LANGUAGE internal IMMUTABLE AS 'hashtextextended';
CREATE FUNCTION dummy_hashint4(int,bigint) RETURNS bigint LANGUAGE internal IMMUTABLE AS 'hashint4extended';
CREATE OPERATOR public.<^ (FUNCTION=int4lt, LEFTARG=int,RIGHTARG=int);
CREATE OPERATOR public.=^ (FUNCTION=int4eq, LEFTARG=int,RIGHTARG=int);
CREATE OPERATOR public.>^ (FUNCTION=int4gt, LEFTARG=int,RIGHTARG=int);
CREATE OPERATOR public.=== (FUNCTION=int4eq, LEFTARG=int,RIGHTARG=int);
CREATE OPERATOR FAMILY my_op_family USING btree;
CREATE OPERATOR FAMILY alt_opf4 USING btree;
CREATE OPERATOR CLASS bound FOR TYPE int USING btree FAMILY alt_opf4 AS FUNCTION 1 btint4cmp(int,int),
FUNCTION 2 (int) btint4sortsupport(internal);
CREATE OPERATOR FAMILY alt_opf9 USING gist; CREATE OPERATOR FAMILY alt_opf10 USING btree;
CREATE OPERATOR FAMILY alt_opf11 USING gist; CREATE OPERATOR FAMILY alt_opf19 USING btree;
"""

def aggregate(query):
    return "SELECT coalesce(json_agg(row_to_json(z)),'[]') FROM ("+query+") z"

def key(ident, catalog, name, method):
    return f"json_build_object('schema',{ident}::regnamespace::text,'name',{catalog}.{name},'method',{method})"

def physical_queries():
    # Built-in sort families supply identities. Complete pg_catalog.integer_ops is needed
    # for the upstream ALTER statements that extend this family.
    interested = "(f.opfnamespace<>'pg_catalog'::regnamespace OR (a.amname='btree' AND f.opfname IN ('integer_ops','float_ops')))"
    family = key('f.opfnamespace','f','opfname','a.amname')
    cls = key('c.opcnamespace','c','opcname','a.amname')
    source = ' JOIN pg_am a ON a.oid=f.opfmethod'
    families = aggregate(f'SELECT {family} AS key,pg_get_userbyid(f.opfowner) AS owner FROM pg_opfamily f{source} WHERE '+interested)
    classes = aggregate(f'''SELECT {cls} AS key,{family} AS family,pg_get_userbyid(c.opcowner) AS owner,
        c.opcintype::bigint AS input,c.opckeytype::bigint AS storage,c.opcdefault AS "isDefault"
        FROM pg_opclass c JOIN pg_opfamily f ON f.oid=c.opcfamily{source} WHERE {interested}''')
    members = []
    for fn in [False, True]:
        table, pre, num, obj = ('pg_amproc','amproc','amprocnum','amproc') if fn else ('pg_amop','amop','amopstrategy','amopopr')
        sort = ('NULL' if fn else "CASE WHEN sf.oid IS NOT NULL THEN "+key('sf.opfnamespace','sf','opfname',"'btree'")+" END")
        members.append(f'''SELECT {family} AS family,json_build_object('isFunction',{str(fn).lower()},'number',e.{num},
            'left',e.{pre}lefttype::bigint,'right',e.{pre}righttype::bigint) AS slot,
            e.{obj}::oid::bigint AS object,{sort} AS "sortFamily",
            CASE WHEN c.oid IS NOT NULL THEN {cls} END AS "boundClass",
            coalesce(d.refclassid='pg_opfamily'::regclass,false) AS "hardFamily",
            (e.oid<12000 OR EXISTS(SELECT FROM pg_depend d2 WHERE d2.classid='{table}'::regclass AND d2.objid=e.oid AND d2.deptype='e')) AS "protectedMember",
            EXISTS(SELECT FROM pg_depend dep WHERE dep.refclassid='{table}'::regclass AND dep.refobjid=e.oid AND dep.deptype='n') AS dependents
            FROM {table} e JOIN pg_opfamily f ON f.oid=e.{pre}family{source}
            LEFT JOIN pg_depend d ON d.classid='{table}'::regclass AND d.objid=e.oid AND d.deptype='i'
              AND d.refclassid IN ('pg_opclass'::regclass,'pg_opfamily'::regclass)
            LEFT JOIN pg_opclass c ON c.oid=d.refobjid AND d.refclassid='pg_opclass'::regclass
            {'' if fn else 'LEFT JOIN pg_opfamily sf ON sf.oid=e.amopsortfamily'} WHERE {interested}''')
    defaults = "SELECT json_agg(json_build_array(a.amname,c.opcintype::bigint)) FROM pg_opclass c JOIN pg_am a ON a.oid=c.opcmethod WHERE c.opcdefault"
    return {'families':families,'classes':classes,'members':aggregate(' UNION ALL '.join(members)),'defaults':defaults}

def fixture_rows(exe):
    concrete = [json.loads(r) for r in (ROOT/'fixtures/statement_families/concrete.jsonl').read_text().splitlines()]
    synthetic = json.loads((ROOT/'fixtures/postgresql_grammar/synthetic.json').read_text())
    rows = []
    for cohort,expected in [(concrete,109),(synthetic,248)]:
        accepted = 0
        for row in cohort:
            if row['grammar_family'] not in FAMILIES:
                continue
            sql = row['sql']
            if re.search(r'OPERATOR 1 ~ \( INT \)',sql):
                assert invoke(exe,['--assurance','syntax'],sql).returncode!=0
                continue
            text = canonical(exe,sql)
            assert text==canonical(exe,text),sql
            rows.append(sql)
            accepted += 1
        assert accepted == expected,(accepted,expected)
    return rows

def state(pg,all_sql,queries):
    q=lambda sql:json.loads(native(pg,SEARCH+sql))
    ctx=q("""SELECT json_build_object('actor',current_user,'database',current_database(),'creationSchema',current_schema,
        'schemas',array(SELECT nspname FROM pg_namespace),
        'ownedSchemas',array(SELECT nspname FROM pg_namespace WHERE pg_has_role(nspowner,'USAGE')),
        'ownedRoles',array(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE')),
        'createSchemas',array(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'CREATE')))""")
    # The pg_am handler determines these IndexAmRoutine constants. This local server
    # also creates an independent access method which uses the stock GiST handler.
    descriptors={'btree':(5,5,5,False,False,'btree'),'hash':(1,3,3,False,False,'hash'),
                 'gist':(0,11,10,True,True,'gist'),'gist2':(0,11,10,True,True,'gist'),
                 'gin':(0,7,7,False,True,'gin'),'spgist':(0,7,7,True,True,'spgist'),
                 'brin':(0,15,5,False,True,'none'),'heap':(0,0,0,False,False,'none')}
    methods=q(aggregate('SELECT amname AS name,oid::bigint AS oid,amtype AS kind FROM pg_am'))
    for m in methods:
        m.update(zip(['strategies','support','optionsProc','orderByOperator','storage','adjust'],descriptors[m['name']]))
    names=set(re.findall(r'[a-zA-Z_][a-zA-Z0-9_]*',' '.join(all_sql).lower()))
    operators=q(aggregate(f"""SELECT oid::bigint AS oid,oprnamespace::regnamespace::text AS schema,oprname AS name,
        oprleft::bigint AS left,oprright::bigint AS right,oprresult::bigint AS result FROM pg_operator
        WHERE oprname IN ({sql_names(OPS)})"""))
    physical={k:q(sql) for k,sql in queries.items()}
    protected=[]
    restricted=[]
    for is_class, table, pre, items in [(False,'pg_opfamily','opf',physical['families']),(True,'pg_opclass','opc',physical['classes'])]:
        tracked=[r['key'] for r in items]
        sql=f'''SELECT {key('t.'+pre+'namespace','t',pre+'name','a.amname')} AS key,
            (t.oid<12000 OR EXISTS (SELECT FROM pg_depend d WHERE d.classid='{table}'::regclass AND d.objid=t.oid AND d.deptype='e')) AS protected,
            EXISTS (SELECT FROM pg_depend d WHERE d.refclassid='{table}'::regclass AND d.refobjid=t.oid AND d.deptype='n') AS restricted
            FROM {table} t JOIN pg_am a ON a.oid=t.{pre}method'''
        for row in q(aggregate(sql)):
            if row['key'] in tracked:
                if row['protected']:
                    protected.append([is_class,row['key']])
                if row['restricted']:
                    restricted.append([is_class,row['key']])
    return dict(ctx,methods=methods,closedNames=sorted(names),closedOperators=sorted(OPS),operators=operators,
                protectedObjects=protected,restrictedObjects=restricted,**physical)

def comparable(rows):
    return sorted(json.dumps(row,sort_keys=True,separators=(',',':')) for row in rows)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-bin',required=True)
    parser.add_argument('--exe',type=Path,default=ROOT/'.lake/build/bin/sqlean')
    args=parser.parse_args()
    exe=args.exe.resolve()
    rows=fixture_rows(exe)
    cases=list(dict.fromkeys(rows+CASES))
    successes=errors=0
    queries=physical_queries()
    with connection(args) as pg,TemporaryDirectory() as tmp:
        native(pg,SETUP)
        assert int(native(pg,'SHOW server_version_num'))//10000==16
        database=native(pg,'SELECT current_database()')
        cases.append(f'CREATE OPERATOR FAMILY {database}.app.fresh USING gist2')
        cases.extend([f'DROP OPERATOR CLASS {database}.app.bound USING btree',f'DROP OPERATOR FAMILY {database}.app.alt_opf4 USING btree'])
        cat=snapshot(pg,None,type_names=sorted(TYPES|{'_'+t for t in TYPES}),routine_names=sorted(ROUTINES))
        cat.update(casts=[],transforms=[],languages=[],identityScope={'database':database,'anchors':[]})
        st=state(pg,cases,queries)
        file=Path(tmp)/'catalog.json'
        file.write_text(json.dumps({'tables':[],'conversionState':cat,'operatorFamilyDefinitionState':st}))
        for sql in cases:
            for text in [sql,canonical(exe,sql)]:
                result=subprocess.run([*pg,'-XAtq','-v','ON_ERROR_STOP=1','-v','VERBOSITY=verbose'],
                    input='BEGIN;'+SEARCH+text.rstrip(';')+';'+';'.join(queries.values())+';ROLLBACK;',
                    text=True,capture_output=True,timeout=25)
                for tier,good,bad in [('contract','valid','invalid'),('checked','checked','rejected')]:
                    proc=invoke(exe,['--assurance',tier,'--schema',str(file)],text)
                    out=json.loads(proc.stdout)
                    status=bad if result.returncode else good
                    assert (out['profile'],out['status'],proc.returncode)==(PROFILE,status,EXIT_CODES[status]),(text,out.get('diagnostic'),result.stderr)
                    if result.returncode:
                        code=re.search(r'ERROR:  ([A-Z0-9]{5}):',result.stderr).group(1)
                        assert out['diagnostic']['code']=='postgresql.'+code,(text,code,out['diagnostic'])
                    else:
                        predicted=out['outputOperatorFamilyDefinitionState']
                        for k,v in zip(queries,result.stdout.splitlines(),strict=True):
                            a,b=comparable(json.loads(v)),comparable(predicted[k])
                            assert a==b,(text,k,set(a)-set(b),set(b)-set(a))
                errors+=bool(result.returncode)
                successes+=not result.returncode
    print(f'Passed 357 native-valid operator class/family fixtures and 2 native raw action rejections. '
          f'{successes} physical catalog and {errors} SQLSTATE comparisons passed in both tiers on PostgreSQL 16.')

if __name__=='__main__':
    main()
