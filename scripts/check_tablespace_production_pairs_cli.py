#!/usr/bin/env python3
"""PostgreSQL 16.15 generated tablespace DDL comparisons in a private cluster."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_database_ddl_cli import normalized
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_tablespaces_cli import PROFILE, snapshot


def context(db,bins,actor,site):
    pg = [str(Path(bins)/'psql'),'-h',db.info.host,'-U',db.info.user,'-d',db.info.dbname]
    catalog,spaces = snapshot(pg,actor,[str(site)])
    return {**catalog,'tablespaceState':spaces}


def create_fixture(db,site):
    import psycopg
    require(site==Path(db.info.host).parent/'site' and site.is_dir() and not site.is_symlink() and
            not list(site.iterdir()),'unexpected storage directory')
    db.execute(psycopg.sql.SQL('CREATE TABLESPACE witness_1 LOCATION {}').format(psycopg.sql.Literal(str(site))))




RANGES = [(37,37),(79,79),(99,99),(214,214),(245,245),(355,355),(428,428),
          (1077,1119),(2144,2147),(4509,4511)]
REVIEWED = '6df5756ac86fc662204cc4686ff07a97533a927d9d9102f2112f136c3649175a'
CONTROLS = [
    "CREATE TABLESPACE witness_1 LOCATION '{site}'",
    "CREATE TABLESPACE witness_1 OWNER ts_owner LOCATION '{site}' WITH (seq_page_cost=1.25)",
    'ALTER TABLESPACE witness_1 OWNER TO ts_owner',
    'ALTER TABLESPACE witness_1 RENAME TO ts_new',
    'ALTER TABLESPACE witness_1 RESET (witness_1=NONE)',
    'ALTER TABLESPACE witness_1 SET (seq_page_cost=1.25, random_page_cost=3)',
    'ALTER TABLESPACE witness_1 SET (seq_page_cost=-1)',
    "ALTER TABLESPACE witness_1 SET (seq_page_cost='-0.00')",
    'ALTER TABLESPACE witness_1 SET (seq_page_cost=2,seq_page_cost=3)',
    'ALTER TABLESPACE witness_1 RESET (seq_page_cost,seq_page_cost)',
]+[
    f"ALTER TABLESPACE witness_1 SET ({kind}='{value}')" for kind in
    ('effective_io_concurrency','maintenance_io_concurrency') for value in
    ('01750','01751','08','0x3e8','0X3E9','+01',' 010 ','-0.50','-0.75','1000.5','1000.75','1.25')
]
CONTROL_DIGEST = 'c9b8bd299d35e850e9624db1ff1ab7c9de3ce5e098573d4acf12297fd03496ae'
NATIVE = {
    'absent': 'deb00227d04c07e13da03f34dceafe88411bb9b8af3ec017835393d38fa9539a',
    'present': '8288ad6e3962294320e2918225668b68c3e0588b42bdbb7fc3cc729e896c8b0b',
    'restricted': '2aa1e8b6d9d6a533873f5b65324ed246e3361c1410ec60eeb7f39a7bbd0494d8',
}


FIELDS = [37,1077,*range(1079,1120),30004,30006,30008]
FIELDS.extend(start+offset for start in (30010,30022) for offset in (1,2,4,8,10))
IMPOSSIBLE = {i:'tablespace.option_shape' for i in FIELDS}
IMPOSSIBLE.update({i:'tablespace.relative_location' for i in [79,1078,2144,2145,2146,2147]})
IMPOSSIBLE[428] = 'tablespace.same_name'


def role(ref):
    if isinstance(ref,dict):
        return dict(kind='named',name=ref['named']['name'])
    names = {'currentUser':'current-user','currentRole':'current-role','sessionUser':'session-user'}
    return dict(kind=names[ref]) if ref else None


def prerequisite(i,doc):
    cmd = doc['ast']['tablespaceDDL']['command']
    action,detail = next(iter(cmd['edit'].items()))
    op = ('reset' if detail['reset'] else 'set') if action=='options' else action
    owner = (detail['owner'] or 'currentUser') if action=='create' else detail.get('role')
    names = [([o['optionNamespace']] if o['optionNamespace'] else [])+[o['name']]
             for o in detail.get('options',detail.get('fields',[]))]
    required = [('schemaState','SchemaContract.Context'),('roleCatalog','RoleContract.Catalog'),
                ('tablespaceState','TablespaceContract.State')]
    from check_cluster_lookup_cli import restore
    row = restore(doc['static'])
    details = row['staticContract']
    status = 'invalid' if i in IMPOSSIBLE else 'unsupported'
    require(row['profile']==PROFILE and row['status']==details['status']==status and row['evidence']=='none' and
            row['diagnostic']['code']==IMPOSSIBLE.get(i,'tablespace.catalog') and
            row.get('refutation')==('tablespace-declaration' if i in IMPOSSIBLE else None) and
            details['kind']=='tablespace-prerequisites' and details['stage']=='catalog-check' and
            details['resolution']==('declaration-refutation' if i in IMPOSSIBLE else 'registration') and
            details['target']==cmd['name'] and details['operation']==op and details['optionNames']==names and
            details['owner']==role(owner) and details['location']==detail.get('location') and details['conditions'] and
            details['renameTarget']==detail.get('newName') and details['guarded']==detail.get('ifExists',False) and
            details['obligations']==[dict(field=f,type=t) for f,t in required] and
            not any(k.startswith('output') for k in row),('tablespace prerequisites',i,row))


def pairs(binary,path,site):
    inputs = probes()
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(ids)==len(set(ids))==57 and all(inputs[i]['mode']=='default' for i in ids),ids)
    require("'" not in str(site) and '\\' not in str(site),'unexpected private path')
    rows = [(i,inputs[i]['sql']) for i in ids]+list(enumerate([q.format(site=site) for q in CONTROLS],30000))
    docs = typed(binary,path,[q for i,q in rows],dict(tables=[]))
    items = [(i,q,r['canonical']) for (i,q),r in zip(rows,docs,strict=True)]
    controls = [(i,q.replace(str(site),'{site}'),c.replace(str(site),'{site}')) for i,q,c in items[57:]]
    require((digest(items[:57]),digest(controls))==(REVIEWED,CONTROL_DIGEST),
            ('unreviewed tablespace DDL',digest(items[:57]),digest(controls)))
    require(len(IMPOSSIBLE)==63 and sum(i<30000 for i in IMPOSSIBLE)==50,'tablespace exclusion count')
    for context in [dict(tables=[],rawModeVariables=[]),
                    dict(tables=[dict(name='witness_1',columns=[dict(name='id',type='int')])])]:
        other = typed(binary,path,[q for i,q in rows],context)
        from check_cluster_lookup_cli import restore
        baseline = [restore(x['static']) if context['tables'] else x['static'] for x in docs]
        require(baseline == [x['static'] for x in other], 'table-only tablespace projections differ')
    rendered = typed(binary,path,[c for i,q,c in items],dict(tables=[]))
    jobs = []
    for (i,q,c),doc,after in zip(items,docs,rendered,strict=True):
        require(doc['ast']==after['ast'] and doc['static']==after['static'] and c==after['canonical'],
                ('bare tablespace round trip',i))
        prerequisite(i,doc)
        jobs.extend((text,doc['static']) for text in (q,c))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda t:checked_report(binary,path,*t),jobs))
    return items


def norm(ctx):
    result = normalized(ctx)
    s = result['tablespaceState']
    s['entries'].sort(key=lambda r:r['name'])
    for row in s['entries']:
        if row['acl'] is not None:
            row['acl'].sort(key=lambda a:json.dumps(a,sort_keys=True))
    return result


def observe(db,bins,sql,ctx,site,actor):
    import psycopg
    require(re.match(r'^(?:ALTER|CREATE|DROP) TABLESPACE (?:IF EXISTS )?"?witness_1"?(?:\s|;|$)',sql,re.I),
            ('unsafe target',sql))
    require(db.autocommit and site==Path(db.info.host).parent/'site' and
            site.is_dir() and not site.is_symlink(),'unexpected tablespace storage')
    if sql.upper().startswith('CREATE'):
        require(re.findall(r"\bLOCATION\s+'([^']*)'",sql,re.I) in (['value_1'],[str(site)]),
                ('unexpected location',sql))
    try:
        if actor:
            db.execute('SET ROLE ts_plain')
        db.execute(sql)
    except psycopg.Error as e:
        return e.sqlstate,None
    finally:
        if actor:
            db.execute('RESET ROLE')
    after = context(db,bins,actor,site)
    if norm(after)!=norm(ctx):
        before = {e['name'] for e in ctx['tablespaceState']['entries']}
        for row in after['tablespaceState']['entries']:
            if row['name'] in ('witness_1','ts_new'):
                require(row['location']==str(site),'unreviewed tablespace location')
                db.execute('DROP TABLESPACE '+row['name'])
        if 'witness_1' in before:
            create_fixture(db,site)
    return '00000',after


def observations(db,bins,rows,ctx,site,actor):
    answers = {}
    for i,q,c in rows:
        a,b = (observe(db,bins,text,ctx,site,actor) for text in (q,c))
        require(a[0]==b[0] and (a[1] is None or norm(a[1])==norm(b[1])),('tablespace rendering',i,q,c,a[0],b[0]))
        answers[i] = a
    require(norm(context(db,bins,actor,site))==norm(ctx),'tablespace fixture changed')
    return answers


def compare(r,answer,ctx,case):
    code,after = answer
    require('staticContract' not in r,('overrode tablespace inventory',case))
    require(r['profile']==PROFILE and r['assurance']=='declarative',('tablespace profile',case,r.get('profile')))
    if code!='00000':
        status,error = (('unsupported','tablespace.catalog') if code=='missing' else
                        ('unsupported','tablespace.location') if code=='path' else
                        ('unsupported','tablespace.value') if code=='value' else
                        ('unsupported','tablespace.projection') if code=='projection' else
                        ('invalid','tablespace.catalog' if code=='bad' else 'postgresql.'+code))
        require(r['status']==status and r['diagnostic']['code']==error and
                not any(k.startswith('output') for k in r),('tablespace decision',case,code,r.get('diagnostic')))
        return
    require(r['status']=='valid' and r['outputColumns']==[] and r['evidence']=='declarative-derivation',
            ('tablespace result',case,r.get('diagnostic')))
    require(r['outputCatalog']['tablespaceState']==r['outputTablespaceState'] and
            norm(r['outputCatalog'])==norm(after),('tablespace successor',case))
    require(r['catalogUnchanged']==(norm(ctx)==norm(after)),('tablespace change',case))


def replay(binary,path,ctx,rows,answers):
    left = typed(binary,path,[q for i,q,c in rows],ctx)
    right = typed(binary,path,[c for i,q,c in rows],ctx)
    jobs = []
    for (i,q,c),a,b in zip(rows,left,right,strict=True):
        require('tablespaceDDL' in a['ast'] and a['ast']==b['ast'] and a['canonical']==b['canonical']==c and
                a['static']==b['static'],('tablespace round trip',i,q))
        compare(a['static'],answers[i],ctx,(i,q))
        jobs.extend((s,a['static']) for s in (q,c))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda t:checked_report(binary,path,*t),jobs))
    return {i:r['static'] for (i,q,c),r in zip(rows,left,strict=True)}


def guards(binary,path,ctx,items):
    def run(state,ids,code):
        replay(binary,path,state,[items[i] for i in ids],{i:(code,None) for i in ids})

    state = deepcopy(ctx)
    for part in [None,dict(tables=[],rawModeVariables=['x']),dict(tables=[],extra=True),
                 dict(tables=[],currentDatabase='postgres'),dict(tables=[],schemaState=ctx['schemaState'])]:
        docs = typed(binary,path,[items[i][1] for i in [37,79,99,428]],part)
        for doc in docs:
            require(doc['static'].get('staticContract',{}).get('kind')!='tablespace-prerequisites',
                    ('unexpected tablespace fallback',part is None,doc['canonical']))
    del state['tablespaceState']
    run(state,[37,99,30005],'missing')
    state = deepcopy(ctx)
    state['tablespaceState']['entries'].append(state['tablespaceState']['entries'][0])
    run(state,[37,99,30005],'missing')
    state = deepcopy(ctx)
    state['tablespaceState']['extra'] = True
    run(state,[37,99,30005],'bad')
    mixed = {**ctx,'databaseMove':dict(database='template1',destination='witness_1',
                                        present=True,createAllowed=True,occupied=False)}
    run(mixed,[99,30003],'projection')
    command = 'CREATE DATABASE ts_guard'
    row, = typed(binary,path,[command],ctx)
    result = row['static']
    require(result['status']=='unsupported' and result['diagnostic']['code']=='database.tablespace_projection'
            and 'outputCatalog' not in result,'database change left a stale tablespace inventory')
    checked_report(binary,path,command,result)
    query = "ALTER TABLESPACE witness_1 SET (effective_io_concurrency='1e2')"
    doc, = typed(binary,path,[query],ctx)
    replay(binary,path,ctx,[(0,query,doc['canonical'])],{0:('value',None)})
    # An undecoded numeric spelling cannot be refuted without the server input rules.
    texts = [query,doc['canonical']]
    for text,record in zip(texts,typed(binary,path,texts,dict(tables=[])),strict=True):
        prerequisite(0,record)
        checked_report(binary,path,text,record['static'])


def side_file(binary,path,ctx,items,results):
    storage = path.with_name('storage.json')
    storage.write_text(json.dumps(ctx['tablespaceState']))
    roles = {k:v for k,v in ctx.items() if k!='tablespaceState'}
    path.write_text(json.dumps(dict(tables=[])))
    for i in (37,99,428):
        for tier in ('contract','checked'):
            run = subprocess.run([binary,'--assurance',tier,'--schema',path,'--tablespace-state',storage],
                                 text=True,input=items[i][1],capture_output=True,timeout=30)
            answer = json.loads(run.stdout)
            require(run.returncode==3 and answer['status']=='unsupported' and
                    answer['diagnostic']['code']=='tablespace.catalog' and 'staticContract' not in answer,
                    ('partial side inventory',i,tier,answer))
    for combined in (False,True):
        path.write_text(json.dumps(ctx if combined else roles))
        for i in (99,30005,30006,30010):
            for q in items[i][1:]:
                for tier in ('contract','checked'):
                    run = subprocess.run([binary,'--assurance',tier,'--schema',path,'--tablespace-state',storage],
                                         text=True,input=q,capture_output=True,timeout=30)
                    actual = json.loads(run.stdout)
                    if combined:
                        require(run.returncode==1 and actual['diagnostic']['code']=='tablespace.catalog' and
                                'outputCatalog' not in actual,('competing inventory',i))
                        continue
                    expected = deepcopy(results[i])
                    if expected['status']=='valid':
                        del expected['outputCatalog']['tablespaceState']
                    valid = expected['status']=='valid'
                    if tier=='checked':
                        expected.update(assurance='executable',status='checked' if valid else 'rejected')
                        if valid:
                            expected.update(evidence='checker-acceptance',typePrecision='family')
                    require(run.returncode==(0 if valid else 1) and actual==expected,('side inventory',i,tier))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    counts = {}
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder)/'catalog.json'
        site = Path(db.info.host).parent/'site'
        site.mkdir()
        rows = pairs(args.binary,path,site)
        items = {i:(i,q,c) for i,q,c in rows}
        db.execute('CREATE ROLE ts_plain; CREATE ROLE ts_owner; CREATE ROLE ts_reader; CREATE ROLE ts_peer')
        failures = {i:set() for i in IMPOSSIBLE}
        outcomes = {i:set() for i in items if i<30000 and i not in IMPOSSIBLE}
        for mode in ('absent','present','restricted'):
            if mode=='present':
                create_fixture(db,site)
            actor = 'ts_plain' if mode=='restricted' else None
            ctx = context(db,args.local_bin,actor,site)
            answers = observations(db,args.local_bin,rows,ctx,site,actor)
            require(digest([(i,v[0]) for i,v in answers.items()])==NATIVE[mode],('changed SQLSTATEs',mode))
            for i in outcomes:
                outcomes[i].add(answers[i][0])
            for i in IMPOSSIBLE:
                require(answers[i][0]!='00000',('tablespace exclusion',i,mode))
                failures[i].add(answers[i][0])
            counts[mode] = [dict(Counter(x[0] for i,x in answers.items() if (i<30000)==gen)) for gen in [True,False]]
            results = replay(args.binary,path,ctx,rows,answers)
            if mode=='absent':
                state = deepcopy(ctx)
                state['tablespaceState']['locations'] = []
                replay(args.binary,path,state,[items[30000]],{30000:('path',None)})
            if mode=='present':
                guards(args.binary,path,ctx,items)
                side_file(args.binary,path,ctx,items,results)
        require(all(len(failures[i])>=2 for i in IMPOSSIBLE if i<30000),'tablespace diagnostic variation')
        require(len(outcomes)==7 and all(states-{'00000'} for states in outcomes.values()) and
                {i for i,states in outcomes.items() if '00000' not in states}=={4509},
                'unexpected tablespace lookup variation')
        db.execute('CREATE ROLE witness_1')
        ctx = context(db,args.local_bin,None,site)
        owner = [items[4509]]
        answers = observations(db,args.local_bin,owner,ctx,site,None)
        require(answers[4509][0]=='00000','named tablespace owner')
        replay(args.binary,path,ctx,owner,answers)
        db.execute('DROP ROLE witness_1')
        db.execute('CREATE TABLE occupied(i integer) TABLESPACE witness_1')
        ctx = context(db,args.local_bin,None,site)
        drops = [items[99],items[355]]
        answers = observations(db,args.local_bin,drops,ctx,site,None)
        require(all(x[0]=='55000' for x in answers.values()),'occupied storage')
        replay(args.binary,path,ctx,drops,answers)
        db.execute('DROP TABLE occupied')
        db.execute('DROP TABLESPACE witness_1')
    print(f'Passed 57 generated and {len(CONTROLS)} control tablespace pairs across three catalogs, '
          'plus a named owner and two occupied drops. All seven open generated pairs have both outcomes.',counts)


if __name__=='__main__':
    main()
