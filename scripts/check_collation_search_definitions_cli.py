#!/usr/bin/env python3
"""Compare new pg_collation, pg_ts_* and pg_ts_config_map rows and rejected definitions on PostgreSQL 16."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXIT_CODES
from check_base_types_cli import canonical, invoke, sql_names
from check_create_schema_cli import native
from check_postgresql_cli import connection

SPACES = ['pg_catalog', 'app', 'alter1', 'public', 'blocked']
NAMES = {'C','POSIX','default','en-x-icu','en','english','english_stem','simple','thesaurus','x',
         'test0','testcfg','testparser','alt_ts_temp1','alt_ts_dict1','prs','coll_dup_chk','ctest_nondet',
         'absent','witness_1','copy','test','mytemplate'}
PROCS = {'prsd_start','prsd_nexttoken','prsd_end','prsd_lextype','prsd_headline','dsimple_init','dsimple_lexize',
         'thesaurus_init','thesaurus_lexize','absent','bad','duplicate','noinit'}
PATH = "SET LOCAL search_path=app,pg_catalog,public;"
SETUP = """CREATE SCHEMA app; CREATE SCHEMA alter1; CREATE SCHEMA blocked; CREATE ROLE worker;
GRANT USAGE,CREATE ON SCHEMA app TO worker; GRANT USAGE ON SCHEMA blocked TO worker;
CREATE FUNCTION app.bad(internal) RETURNS integer LANGUAGE internal AS 'int4um';
CREATE TEXT SEARCH TEMPLATE app.mytemplate (lexize=pg_catalog.dsimple_lexize);"""
PARSER = "CREATE TEXT SEARCH PARSER app.testparser (start=prsd_start,gettoken=prsd_nexttoken,end=prsd_end,lextypes=prsd_lextype);"
CASES = [
    ("CREATE COLLATION x FROM pg_catalog.\"C\"", ""), ("CREATE COLLATION x (locale='C')", ""),
    ("CREATE COLLATION x (lc_collate='POSIX',lc_ctype='C',version='test')",""),
    ("CREATE COLLATION x FROM pg_catalog.\"default\"",""), ("CREATE COLLATION x FROM absent",""),
    ("CREATE COLLATION x (locale='C',lc_ctype='C')",""), ("CREATE COLLATION x (provider=libc,locale='C',rules='rules')",""),
    ("CREATE COLLATION x (locale='C',deterministic=false)",""), ("CREATE COLLATION x (lc_ctype='C')",""),
    ("CREATE COLLATION x (provider='unknown',locale='C')",""), ("CREATE COLLATION x (locale)",""),
    ("CREATE COLLATION x (locale='foo')",""), ("CREATE COLLATION x (locale='C')","CREATE COLLATION app.x FROM \"C\";"),
    ("CREATE COLLATION IF NOT EXISTS x (locale='foo')","CREATE COLLATION app.x FROM \"C\";"),
    ("CREATE COLLATION blocked.x (locale='C')","SET LOCAL ROLE worker;"),
    ("CREATE COLLATION x (provider=icu,locale='en',deterministic=false)",""),
    ("CREATE COLLATION x FROM pg_catalog.\"en-x-icu\"",""),
    ("CREATE TEXT SEARCH TEMPLATE x (init=dsimple_init,lexize=dsimple_lexize)",""),
    ("CREATE TEXT SEARCH TEMPLATE x (init=dsimple_init)",""),
    ("CREATE TEXT SEARCH TEMPLATE x (lexize=absent)",""),
    ("CREATE TEXT SEARCH TEMPLATE x (lexize=dsimple_lexize)","SET LOCAL ROLE worker;"),
    ("CREATE TEXT SEARCH TEMPLATE x (lexize=dsimple_lexize)","CREATE TEXT SEARCH TEMPLATE app.x(lexize=dsimple_lexize);"),
    ("CREATE TEXT SEARCH PARSER x (start=prsd_start,gettoken=prsd_nexttoken,end=prsd_end,headline=prsd_headline,lextypes=prsd_lextype)",""),
    ("CREATE TEXT SEARCH PARSER x (lextypes=bad)",""), ("CREATE TEXT SEARCH PARSER x (gettoken=prsd_nexttoken)",""),
    ("CREATE TEXT SEARCH CONFIGURATION x (copy=english)","SET LOCAL ROLE worker;"),
    ("CREATE TEXT SEARCH CONFIGURATION x (copy=absent)",""),
    ("CREATE TEXT SEARCH CONFIGURATION x (parser=pg_catalog.\"default\",copy=english)",""),
    ("CREATE TEXT SEARCH DICTIONARY x (template=mytemplate)","SET LOCAL ROLE worker;"),
    ("CREATE TEXT SEARCH DICTIONARY x (template=mytemplate,a=1)",""),
    ("CREATE TEXT SEARCH DICTIONARY x (template=simple,accept=true)",""),
    ("CREATE TEXT SEARCH DICTIONARY x (template=simple,accept=false,stopwords=english)",""),
    ("CREATE TEXT SEARCH DICTIONARY x (template=simple,accept=true,accept=false)",""),
    ("CREATE TEXT SEARCH DICTIONARY x (template=simple,bogus=1)",""),
    ("CREATE TEXT SEARCH DICTIONARY x (template=absent)",""),
    ("CREATE TEXT SEARCH DICTIONARY blocked.x (template=simple)","SET LOCAL ROLE worker;"),
    ("CREATE TEXT SEARCH CONFIGURATION x (parser=app.testparser)",PARSER)
]

def json_rows(query):
    return f"(SELECT coalesce(jsonb_agg(to_jsonb(info)), '[]') FROM ({query}) info)"

def aggregate(*parts):
    return 'SELECT jsonb_build_object('+','.join("'"+n+"',"+q for n,q in parts)+')'

def snapshot(coll, object_names=NAMES):
    schemas=sql_names(SPACES)
    names=sql_names(object_names)
    functions=sql_names(PROCS)
    names_expr = aggregate(('database','current_database()'),('actor','current_user'),
        ('superuser',"(SELECT rolsuper FROM pg_roles WHERE rolname=current_user)"),
        ('schemas',f"ARRAY[{schemas}]"),('usable',f"ARRAY(SELECT nspname FROM pg_namespace WHERE nspname IN ({schemas}) AND has_schema_privilege(oid,'usage') ORDER BY nspname)"),
        ('writable',f"ARRAY(SELECT nspname FROM pg_namespace WHERE nspname IN ({schemas}) AND has_schema_privilege(oid,'create') ORDER BY nspname)"),
        ('searchPath',"current_schemas(false)"),('creationSchema','current_schema()'))
    head=[('names','('+names_expr+')'),('closedNames',f'ARRAY[{names}]'),('fresh',"'[]'::jsonb")]
    if coll:
        rows=json_rows(f"""SELECT c.oid::int,n.nspname AS schema,collname AS name,pg_get_userbyid(collowner) AS owner,
          jsonb_build_object('encoding', CASE WHEN collencoding>=0 THEN pg_encoding_to_char(collencoding) END,
           'provider',collprovider,'collate',collcollate,'ctype',collctype,'icu',colliculocale,'rules',collicurules,
           'deterministic',collisdeterministic,'version',collversion) AS locale FROM pg_collation c
           JOIN pg_namespace n ON n.oid=c.collnamespace WHERE nspname IN ({schemas}) AND collname IN ({names}) ORDER BY c.oid""")
        return aggregate(*head,('encoding',"current_setting('server_encoding')"),('rows',rows))
    funcs=json_rows(f"""SELECT p.oid::int,n.nspname AS schema,proname AS name,
        ARRAY(SELECT unnest(proargtypes)::int) AS args,prorettype::int AS result,prokind AS kind
        FROM pg_proc p JOIN pg_namespace n ON n.oid=pronamespace WHERE proname IN ({functions}) AND nspname IN ({schemas}) ORDER BY p.oid""")
    parts=[]
    for kind,table,prefix,methods,parent,settings,mapping in [
        ('parser','parser','prs',[('start','prsstart'),('gettoken','prstoken'),('end','prsend'),('headline','prsheadline'),('lextypes','prslextype')],None,None,None),
        ('template','template','tmpl',[('init','tmplinit'),('lexize','tmpllexize')],None,None,None),
        ('dictionary','dict','dict',[],'dicttemplate','dictinitoption',None),
        ('configuration','config','cfg',[],'cfgparser',None,True)]:
        method_rows=' || '.join(f"""(CASE WHEN {field}::oid>0 THEN jsonb_build_array(jsonb_build_array('{key}',{field}::oid::int)) ELSE '[]'::jsonb END)""" for key,field in methods) or "'[]'::jsonb"
        map_rows="COALESCE((SELECT jsonb_agg(jsonb_build_array(maptokentype,jsonb_build_array(mapseqno,mapdict::int)) ORDER BY maptokentype,mapseqno) FROM pg_ts_config_map WHERE mapcfg=t.oid),'[]'::jsonb)" if mapping else "'[]'::jsonb"
        owner=f'pg_get_userbyid({prefix}owner)' if parent else 'NULL::text'
        parts.append(f"""SELECT t.oid::int,n.nspname AS schema,{prefix}name AS name,'{kind}' AS kind,
        {owner} AS owner,{method_rows} AS methods,{(parent or 'NULL')}::int AS parent,
        {settings or 'NULL::text'} AS serialized,{map_rows} AS mapping FROM pg_ts_{table} t
        JOIN pg_namespace n ON n.oid={prefix}namespace WHERE nspname IN ({schemas}) AND {prefix}name IN ({names})""")
    return aggregate(*head,('closedFunctions',f'ARRAY[{functions}]'),('functions',funcs),('rows',json_rows(' UNION ALL '.join(parts)+' ORDER BY oid,kind')))

def decode(doc,coll):
    if coll:
        ref=next(r['locale'] for r in doc['rows'] if r['name']=='en-x-icu')
        doc['providers']=[dict(provider='i',collate=None,ctype=None,icu='en',rules=None,canonicalIcu='en',
                                actualVersion=ref['version'],encodingCompatible=True,loadError=None),
                          dict(provider='c',collate='foo',ctype='foo',icu=None,rules=None,canonicalIcu=None,
                               actualVersion=None,encodingCompatible=True,loadError='22023')]
    else:
        for row in doc['rows']:
            raw=row.pop('serialized') or ''
            matches=re.findall(r"""("?[a-z_]+"?) = (?:'([^']*)'|([0-9]+))""",raw)
            assert not raw or len(matches)==len(raw.split(', ')),raw
            row['options']=[dict(key=k.strip('"'),value=num or s,number=bool(num)) for k,s,num in matches]
        doc['stopLists']=['english']
        doc['thesauri']=[['thesaurus_sample',r['oid']] for r in doc['rows'] if r['schema']=='pg_catalog' and r['name']=='english_stem' and r['kind']=='dictionary']
    return doc

def run(exe,pg,file,src,setup,coll):
    profile,field=('sqlean-pg16-create-collation-v0.1','collationDefinitionState') if coll else ('sqlean-pg16-create-text-search-v0.1','searchDefinitionState')
    prefix='BEGIN;'+PATH+setup
    observation=snapshot(coll)
    before=decode(json.loads(native(pg,prefix+observation+';ROLLBACK;')),coll)
    for sql in (src,canonical(exe,src)):
        assert canonical(exe,sql)==canonical(exe,src),src
        p=subprocess.run([*pg,'-XAtq','-v','ON_ERROR_STOP=1','-v','VERBOSITY=verbose'],
            input=prefix+observation+';'+sql.rstrip().rstrip(';')+';'+observation+';ROLLBACK;',text=True,capture_output=True)
        code=None
        state={**before,'fresh':[]}
        if p.returncode:
            m=re.search(r'ERROR:  ([A-Z0-9]{5}):',p.stderr)
            assert m,(sql,p.stderr)
            code=m[1];state['fresh']=[900000]
        else:
            old,new=p.stdout.splitlines()
            state=decode(json.loads(old),coll)
            after=decode(json.loads(new),coll)
            state['fresh']=[r['oid'] for r in after['rows'] if r not in state['rows']]
        file.write_text(json.dumps({'tables':[],field:state}))
        for tier in ('contract','checked'):
            p=invoke(exe,['--assurance',tier,'--schema',str(file)],sql)
            assert p.stdout,(sql,p.stderr)
            result=json.loads(p.stdout)
            want=('invalid' if code else 'valid') if tier=='contract' else ('rejected' if code else 'checked')
            assert (p.returncode,result['status'],result['profile'])==(EXIT_CODES[want],want,profile),(sql,code,result)
            if code:
                assert result['diagnostic']['code']=='postgresql.'+code,(sql,code,result)
            else:
                predicted=result['output'+field[0].upper()+field[1:]]
                predicted['rows'].sort(key=lambda r:(r['oid'],r.get('kind','')))
                assert predicted==after,(sql,[(k,predicted[k],v) for k,v in after.items() if predicted[k]!=v][:1])
    return code

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sqlean',type=Path,default=ROOT/'.lake/build/bin/sqlean')
    parser.add_argument('--local-bin',required=True)
    args=parser.parse_args();exe=args.sqlean.resolve()
    originals=[json.loads(l) for l in (ROOT/'fixtures/statement_families/concrete.jsonl').read_text().splitlines()]
    generated=json.loads((ROOT/'fixtures/postgresql_grammar/synthetic.json').read_text())
    fixed=lambda rs:[r['sql'] for r in rs if r.get('grammar_family')=='DefineStmt' and re.match(r'^create\s+(collation|text\s+search)\b',r['sql'],re.I)]
    real=fixed(originals);synth=fixed(generated)
    assert len(real)==11
    total=created=0
    with connection(args) as pg, TemporaryDirectory() as tmp:
        assert int(native(pg,'SHOW server_version_num'))//10000==16
        native(pg,SETUP)
        for sql,setup in CASES+[(s,PARSER if '(PARSER = testparser)' in s else '') for s in real+synth]:
            code=run(exe,pg,Path(tmp)/'state.json',sql,setup,
                     bool(re.match(r'^create\s+collation',sql,re.I)))
            total+=2;created+=2*(code is None)
    assert created>=25
    print(f'PASS: {len(real)} upstream and {len(synth)} generated definitions, {total} native original/canonical comparisons in both assurance tiers including {created} catalog successes.')

if __name__=='__main__':
    main()
