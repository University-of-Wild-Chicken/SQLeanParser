#!/usr/bin/env python3
"""Standalone PostgreSQL 16.15 generated database DDL comparisons."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_create_schema_cli import STATE
from check_database_ddl_cli import DATABASES, PROFILE, ROLE_ROWS, normalized
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_membership_cli import GRAPH, FREE
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_role_settings_cli import SETTINGS


def scalar(db,q):
    return db.execute(q).fetchone()[0]


def snapshot(db):
    schema = scalar(db,STATE)
    roles = scalar(db,ROLE_ROWS)
    settings = scalar(db,SETTINGS)
    settings['databaseInfo'] = scalar(db,DATABASES)
    graph = scalar(db,GRAPH.replace(FREE,'ARRAY[]::text[]'))
    return dict(tables=[],schemaState=schema,roleCatalog=dict(bootstrap=scalar(db,'SELECT pg_get_userbyid(10)'),
                entries=roles,settings=settings,memberships=graph))


def observe(db,sql,ctx):
    import psycopg
    # Standalone CREATE and DROP commands cannot run in a rollback block.
    # Check the pinned target against the isolated backend before execution.
    require(re.match(r'^(?:ALTER|CREATE|DROP) DATABASE (?:IF EXISTS )?"?witness_1"?(?:\s|;|$)',sql,re.I),
            ('unsafe target',sql))
    require(db.autocommit and db.info.dbname=='postgres','standalone session')
    try:
        db.execute(sql)
    except psycopg.Error as e:
        return e.sqlstate,None
    after = snapshot(db)
    initial = ctx['roleCatalog']['settings']['databases']
    if normalized(after)!=normalized(ctx):
        db.execute('RESET ROLE')
        for name in ('witness_1','d_renamed'):
            for row in after['roleCatalog']['settings']['databaseInfo']['entries']:
                if row['name']==name:
                    if row['isTemplate']:
                        db.execute('ALTER DATABASE '+name+' IS_TEMPLATE FALSE')
                    db.execute('DROP DATABASE '+name)
        if 'witness_1' in initial:
            db.execute('CREATE DATABASE witness_1')
        if ctx['schemaState']['currentUser']=='d_plain':
            db.execute('SET ROLE d_plain')
        require(normalized(snapshot(db))==normalized(ctx),('restore fixture',sql))
    return '00000',after


RANGES = [(17,18),(86,86),(103,103),(140,142),(202,202),(362,364),(384,384),(668,670),(4456,4458),(4728,4769)]
REVIEWED = 'e280d46efd62fa20ca80ed70df6931a6468bb2309cf20f1f03914763cdc6b8d0'
CONTROLS = [
    'ALTER DATABASE witness_1 CONNECTION LIMIT '+s for s in
    ('-2','-2147483648','2147483647','2147483648','0',"'5'",'3 CONNECTION LIMIT 4')
]+[
    'ALTER DATABASE witness_1 '+k+' '+v for k in ('ALLOW_CONNECTIONS','IS_TEMPLATE')
    for v in ('0','1','2','1.25','1.0',"'0'",'YES','DEFAULT')
]+[
    'ALTER DATABASE witness_1 TABLESPACE '+s for s in
    ('1','-0.5','pg_default','pg_global','pg_default CONNECTION LIMIT 5')
]+[
    'ALTER DATABASE witness_1 SET TABLESPACE pg_default',
    'ALTER DATABASE witness_1 SET TABLESPACE d_missing',
    'ALTER DATABASE witness_1 OWNER TO d_plain',
    'ALTER DATABASE witness_1 OWNER TO d_missing',
    'ALTER DATABASE witness_1 RENAME TO d_renamed',
    'ALTER DATABASE witness_1 SET enable_seqscan TO OFF',
    'CREATE DATABASE witness_1 OWNER d_plain',
    'CREATE DATABASE witness_1 OWNER d_missing',
    'CREATE DATABASE witness_1 TEMPLATE d_missing',
    'CREATE DATABASE witness_1 CONNECTION LIMIT -2',
    'CREATE DATABASE witness_1 CONNECTION LIMIT 1.25',
    'CREATE DATABASE witness_1 CONNECTION LIMIT 2147483648',
    'CREATE DATABASE witness_1 IS_TEMPLATE 1',
    'CREATE DATABASE witness_1 IS_TEMPLATE 2',
    'CREATE DATABASE witness_1 ALLOW_CONNECTIONS 0',
    "CREATE DATABASE witness_1 ALLOW_CONNECTIONS '0'",
]
CONTROL_DIGEST = 'a3381264ab1fd7271e01232314a4557ef64b9965fa291626b9f52eca7ae428a6'
NATIVE = {
    'absent': '3e85fef5135a2c44a914f0b5a7cb900abbd9a42851cfc72542b3995e633c4b2c',
    'present': '5dcd6372dba7969719fcb40968e163f31c8714e6a4f2a497d47947f7dd150d90',
    'restricted': '72b13d989af91388719d601fe42761fc43e9756c5f9c236d7d8491104391e2d0',
}


# Generated option errors come before every database lookup.
PENDING = {17,18,86,103,140,141,142,202,362,363,364,384,668,669,670,4456,4457,4458,4728,
           4741,4751,4757,4765,4766,4767,4768,4769}
EARLY_CONTROL = {i:'42601' for i in [30001,30003,30005,30006,30009,30010,30011,30012,30013,
                                    30017,30018,30019,30020,30021,30038,30039,30041,30043]}
EARLY_CONTROL.update({30000:'22023',30037:'22023'})
IMPOSSIBLE = {384:'database.same_name',30026:'database.global_destination',30027:'database.mixed_move'}


def role(ref):
    if isinstance(ref,dict):
        return dict(kind='named',name=ref['named']['name'])
    names = {'currentUser':'current-user','currentRole':'current-role','sessionUser':'session-user'}
    return dict(kind=names[ref]) if ref else None


def compact_prior(i, doc, observed=None):
    from check_cluster_lookup_cli import restore
    from check_stock_locale_analysis_cli import compare as locale_check
    row = doc['static']
    if i not in (30040, 30042):
        return restore(row)
    effect = dict(rule="database", name="witness_1", owner="sqlean_test", encoding="UTF8", provider="c",
                  collate="C", ctype="C", tablespace="pg_default", isTemplate=i==30040,
                  allowConnections=i!=30042, connectionLimit=-1)
    if observed is not None:
        state, after = observed
        require(state == '00000', ('stock template creation', i, state))
        entry, = [e for e in after['roleCatalog']['settings']['databaseInfo']['entries'] if e['name']=='witness_1']
        actual = dict(entry, **entry['layout'], rule='database')
        require(all(actual[k] == v for k, v in effect.items()), ('template projection', i, actual))
    locale_check(row, ('00000', 'CREATE DATABASE', effect), 'database.inventory', doc['ast'])
    return dict(assurance="declarative", diagnostic=row["priorDiagnostic"], evidence="none", profile=PROFILE,
                staticContract=row["staticContract"], status="unsupported")


def prerequisite(i,doc,observed=None):
    cmd = doc['ast']['databaseDDL']['command']
    edit = cmd['edit']
    action,detail = next(iter(edit.items())) if isinstance(edit,dict) else (edit,{})
    target = destination(doc)
    op = 'move' if target is not None else {'alter':'attributes','refreshVersion':'refresh-version'}.get(action,action)
    options = detail.get('options',[])
    owner = detail.get('role')
    template = None
    if action=='create':
        owner = next((opt['owner']['role'] for opt in options if 'owner' in opt),'currentUser')
        template = next((opt['template']['name'] for opt in options if 'template' in opt),'template1')
    required = [('schemaState','SchemaContract.Context'),('roleCatalog','RoleContract.Catalog'),
                ('roleCatalog.settings.databaseInfo','DatabaseInventory')]
    if op=='move':
        required.append(('databaseMove','DatabaseContract.MoveSite'))
    row = compact_prior(i,doc,observed)
    details = row['staticContract']
    status = 'invalid' if i in IMPOSSIBLE else 'unsupported'
    require(row['profile']==PROFILE and row['status']==details['status']==status and row['evidence']=='none' and
            row['diagnostic']['code']==IMPOSSIBLE.get(i,'database.inventory') and
            row.get('refutation')==('database-declaration' if i in IMPOSSIBLE else None) and
            details['kind']=='database-prerequisites' and details['stage']=='catalog-check' and
            details['resolution']==('declaration-refutation' if i in IMPOSSIBLE else 'registration') and
            details['target']==cmd['name'] and details['operation']==op and details['destination']==target and
            details['owner']==role(owner) and details['template']==template and details['conditions'] and
            details['renameTarget']==detail.get('newName') and details['guarded']==detail.get('ifExists',False) and
            details['force']==detail.get('force',False) and
            details['obligations']==[dict(field=f,type=t) for f,t in required] and
            not any(k.startswith('output') for k in row),('database prerequisites',i,row))


def destination(doc):
    edit = doc['ast']['databaseDDL']['command']['edit']
    if not isinstance(edit,dict):
        return None
    if 'move' in edit:
        return edit['move']['tablespace']
    opts = edit.get('alter',{}).get('options',[])
    if len(opts)==1 and opts[0].get('argument',{}).get('name')=='tablespace':
        v = opts[0]['argument']['value']
        return v.get('numeric',{}).get('spelling') if isinstance(v,dict) else None
    return None


def move_context(db,ctx,dest):
    if dest is None:
        return ctx
    row = db.execute("""SELECT has_tablespace_privilege(oid,'CREATE') FROM pg_tablespace
                        WHERE spcname=%s""",(dest,)).fetchone()
    require(not row or dest in ['pg_default','pg_global'],('unexpected tablespace',dest))
    present = 'witness_1' in ctx['roleCatalog']['settings']['databases']
    return {**ctx,'databaseMove':dict(database='witness_1',destination=dest,present=row is not None,
            createAllowed=bool(row and row[0]),occupied=dest=='pg_default' and present)}


def pairs(binary,path):
    inputs = probes()
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(ids)==len(set(ids))==60 and all(inputs[i]['mode']=='default' for i in ids),ids)
    rows = [(i,inputs[i]['sql']) for i in ids]+list(enumerate(CONTROLS,30000))
    documents = typed(binary,path,[q for i,q in rows],dict(tables=[]))
    for context in [dict(tables=[],rawModeVariables=[]),
                    dict(tables=[dict(name='witness_1',columns=[dict(name='id',type='int')])])]:
        other = typed(binary,path,[q for i,q in rows],context)
        baseline = [compact_prior(i,x) if context['tables'] else x['static']
                    for (i,_),x in zip(rows,documents,strict=True)]
        require(baseline == [x['static'] for x in other], 'table-only database projections differ')
    items = [(i,q,d['canonical']) for (i,q),d in zip(rows,documents,strict=True)]
    require((digest(items[:60]),digest(items[60:]))==(REVIEWED,CONTROL_DIGEST),
            ('unreviewed database DDL',digest(items[:60]),digest(items[60:])))
    return items,{i:destination(d) for (i,q,c),d in zip(items,documents,strict=True)}


def observations(db,rows,ctx):
    answers = {}
    for i,q,c in rows:
        left,right = observe(db,q,ctx),observe(db,c,ctx)
        require(left==right,('database rendering',i,q,c,left[0],right[0]))
        answers[i] = left
    require(normalized(snapshot(db))==normalized(ctx),'database context changed after replay')
    return answers


def compare(result,answer,ctx,case):
    code,after = answer
    compact = set(ctx)=={'tables'}
    profile = 'sqlean-pg16-catalog-checks-v0.1' if compact and code!='unknown' else PROFILE
    require(result['profile']==profile and result['assurance']=='declarative',('database profile',case,profile,result))
    if code!='00000':
        status,diagnostic = (('unsupported','database.inventory') if code=='unknown' else
                             ('unsupported','database.move_site') if code=='site' else ('invalid','postgresql.'+code))
        require(result['status']==status and result['diagnostic']['code']==diagnostic and
                'outputCatalog' not in result,('database decision',case,code,result.get('diagnostic')))
        if compact and code!='unknown':
            require(result.get('refutation')=='catalog-check',('option evidence',case))
        return
    require(result['status']=='valid' and result['evidence']=='declarative-derivation' and
            result['outputColumns']==[],('database decision',case,result.get('diagnostic')))
    expected = {**ctx,**after}
    require(normalized(result['outputCatalog'])==normalized(expected),('database successor',case))
    require(result['catalogUnchanged']==(normalized(ctx)==normalized(expected)),('database change',case))


def replay(binary,path,ctx,rows,answers,observed=None):
    left = typed(binary,path,[q for i,q,c in rows],ctx)
    right = typed(binary,path,[c for i,q,c in rows],ctx)
    jobs = []
    for (i,q,c),a,b in zip(rows,left,right,strict=True):
        require('databaseDDL' in a['ast'] and a['ast']==b['ast'] and a['canonical']==b['canonical']==c and
                a['static']==b['static'],('database round trip',i,q))
        if set(ctx)=={'tables'} and answers[i][0]=='unknown':
            prerequisite(i,a,observed[i] if observed is not None else None)
        else:
            compare(a['static'],answers[i],ctx,(i,q))
            require('staticContract' not in a['static'],('overrode database inventory',i))
        jobs.extend((s,a['static']) for s in (q,c))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda t:checked_report(binary,path,*t),jobs))


def guards(binary,path,ctx,items):
    def run(state,ids,code):
        replay(binary,path,state,[items[i] for i in ids],{i:(code,None) for i in ids})

    for part in [None,dict(tables=[],rawModeVariables=['x']),dict(tables=[],extra=True),
                 dict(tables=[],currentDatabase='postgres'),dict(tables=[],schemaState=ctx['schemaState'])]:
        docs = typed(binary,path,[items[i][1] for i in [17,141,384,30026]],part)
        for doc in docs:
            require(doc['static'].get('staticContract',{}).get('kind')!='database-prerequisites',
                    ('unexpected database fallback',part is None,doc['canonical']))
    run(ctx,[141,4741,4751],'site')
    wrong = dict(database='witness_1',destination='other',present=False,createAllowed=False,occupied=False)
    run({**ctx,'databaseMove':wrong},[141,4741,4751],'site')
    broken = deepcopy(ctx)
    broken['roleCatalog']['settings']['databaseInfo']['entries'].pop()
    run(broken,[17,86,4737],'unknown')


def additional_targets(db,binary,path,items,dest):
    """Resolve each named role and move site absent in the three fixed inventories."""
    import psycopg
    db.execute('RESET ROLE')
    db.execute('CREATE ROLE witness_1')
    ctx = snapshot(db)
    rows = [items[4456]]
    answers = observations(db,rows,ctx)
    require(answers[4456][0]=='00000','named database owner')
    replay(binary,path,ctx,rows,answers)
    for i,name in ((141,'witness_1'),(4741,'1.25'),(4751,'true')):
        require(dest[i]==name,('unexpected move target',i,dest[i]))
        site = Path(db.info.host).parent/f'move_{i}'
        site.mkdir()
        require(site.is_dir() and not site.is_symlink() and not list(site.iterdir()),'unexpected move directory')
        db.execute(psycopg.sql.SQL('CREATE TABLESPACE {} LOCATION {}').format(
            psycopg.sql.Identifier(name),psycopg.sql.Literal(str(site))))
        observed = db.execute("""SELECT pg_tablespace_location(oid), has_tablespace_privilege(oid,'CREATE'),
                    EXISTS(SELECT 1 FROM pg_tablespace_databases(t.oid)) FROM pg_tablespace t WHERE spcname=%s""",
                    (name,)).fetchall()
        require(observed==[(str(site),True,False)],('unverified destination',name,observed))
        state = {**ctx,'databaseMove':dict(database='witness_1',destination=name,present=True,
                                           createAllowed=True,occupied=False)}
        rows = [items[i]]
        answers = observations(db,rows,ctx)
        require(answers[i][0]=='00000',('database relocation',i,answers[i][0]))
        replay(binary,path,state,rows,answers)
        db.execute(psycopg.sql.SQL('DROP TABLESPACE {}').format(psycopg.sql.Identifier(name)))
    db.execute('DROP ROLE witness_1')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    counts = {}
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder)/'catalog.json'
        rows,dest = pairs(args.binary,path)
        items = {i:(i,q,c) for i,q,c in rows}
        db.execute('CREATE ROLE d_plain')
        failures = {i:set() for i in IMPOSSIBLE}
        outcomes = {i:set() for i in PENDING if i not in IMPOSSIBLE}
        for mode in ('absent','present','restricted'):
            if mode=='present':
                db.execute('CREATE DATABASE witness_1')
            if mode=='restricted':
                db.execute('SET ROLE d_plain')
            ctx = snapshot(db)
            answers = observations(db,rows,ctx)
            require(digest([(i,v[0]) for i,v in answers.items()])==NATIVE[mode],('changed SQLSTATEs',mode))
            for i in outcomes:
                outcomes[i].add(answers[i][0])
            for i in IMPOSSIBLE:
                require(answers[i][0]!='00000',('database exclusion',i,mode))
                failures[i].add(answers[i][0])
            counts[mode] = [dict(Counter(x[0] for i,x in answers.items() if (i<30000)==gen)) for gen in [True,False]]
            for target in dict.fromkeys(dest.values()):
                subset = [r for r in rows if dest[r[0]]==target]
                replay(args.binary,path,move_context(db,ctx,target),subset,answers)
            if mode=='absent':
                early = {i:'42601' for i in items if i<30000 and i not in PENDING}
                early.update(EARLY_CONTROL)
                require(all(answers[i][0]==state for i,state in early.items()),'database option ordering')
                compact = {i:(early.get(i,'unknown'),None) for i in items}
                require(sum(i<30000 and v[0]!='unknown' for i,v in compact.items())==33,'early option count')
                replay(args.binary,path,dict(tables=[]),rows,compact,answers)
            if mode=='present':
                guards(args.binary,path,ctx,items)
        require(failures[384]=={'3D000','42P04','42501'} and failures[30027]=={'0A000'},
                ('database diagnostic variation',failures))
        require(len(outcomes)==26 and all(states-{'00000'} for states in outcomes.values()) and
                {i for i,states in outcomes.items() if '00000' not in states}=={141,4456,4741,4751},
                'unexpected database lookup variation')
        additional_targets(db,args.binary,path,items,dest)
    print(f'Passed 60 generated and {len(CONTROLS)} control database pairs across three inventories and a '
          'table-only projection, plus four positive lookups. All 26 open generated pairs have both outcomes.',counts)


if __name__=='__main__':
    main()
