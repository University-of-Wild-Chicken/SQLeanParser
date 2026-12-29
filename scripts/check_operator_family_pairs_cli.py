#!/usr/bin/env python3
"""PostgreSQL 16 index access methods, operator classes and operator families."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_conversion_cli import snapshot_query
from check_domain_production_pairs_cli import typed
import check_family_transitions_cli as transitions
from check_initial_database_transitions_cli import local_cluster
from check_operator_families_cli import PROFILE as LEGACY
from check_operator_family_definitions_cli import PROFILE, aggregate, physical_queries
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes


RANGES = [(68,69),(71,71),(94,95),(304,304),(341,342),(2802,2811),(2813,2817),
          (2819,2824),(2828,2829),(2831,2833),(2835,2862)]
REVIEWED = '4312b5bcf62538cc2baaa5916d3fdedc76a8023afc31df958637328da225e14b'
METHOD = 'CREATE ACCESS METHOD witness_1 TYPE INDEX HANDLER bthandler'
FAMILY = 'CREATE OPERATOR FAMILY witness_1 USING witness_1'
CLASS = 'CREATE OPERATOR CLASS witness_1 FOR TYPE int USING witness_1 AS STORAGE int'
SETUPS = {
    'absent':'',
    'table':'CREATE ACCESS METHOD witness_1 TYPE TABLE HANDLER heap_tableam_handler',
    'index':METHOD,
    'family':METHOD+'; '+FAMILY,
    'class':METHOD+'; '+CLASS,
}
NAMES = ['witness_1','fresh','other']
CLOSED = ['witness_1','btree','heap','absent_am']
TYPES = ['int4','_int4','text','_text','bool','internal']
ROUTINES = ['authorization','witness_1','btint4cmp']
OPERATORS = ['<','~','=']
CONTROLS = [
    'CREATE OPERATOR FAMILY fresh USING witness_1',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING witness_1 FAMILY fresh AS STORAGE int',
    'DROP OPERATOR CLASS fresh USING witness_1',
    'DROP OPERATOR FAMILY fresh USING witness_1',
    'DROP OPERATOR CLASS IF EXISTS missing.fresh USING witness_1',
    'DROP OPERATOR FAMILY IF EXISTS missing.fresh USING witness_1 CASCADE',
    'DROP OPERATOR CLASS missing.fresh USING witness_1',
    'DROP OPERATOR FAMILY missing.fresh USING witness_1',
    'CREATE OPERATOR FAMILY missing.fresh USING heap',
    'CREATE OPERATOR FAMILY missing.fresh USING absent_am',
    'CREATE OPERATOR FAMILY missing.fresh USING btree',
    'DROP OPERATOR CLASS IF EXISTS missing.fresh USING absent_am',
    'DROP OPERATOR FAMILY IF EXISTS missing.fresh USING heap',
    'DROP OPERATOR FAMILY IF EXISTS missing.fresh USING btree',
    'DROP OPERATOR CLASS IF EXISTS missing.fresh USING btree',
    'ALTER OPERATOR FAMILY missing.fresh USING heap ADD STORAGE int',
    'ALTER OPERATOR FAMILY missing.fresh USING absent_am ADD STORAGE int',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING heap AS STORAGE int',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING btree AS STORAGE int',
    'CREATE OPERATOR FAMILY fresh USING btree',
    'DROP OPERATOR FAMILY IF EXISTS fresh USING btree',
    'DROP OPERATOR CLASS IF EXISTS fresh USING btree',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING witness_1 AS OPERATOR 1 < (int,int), FUNCTION 1 btint4cmp(int,int)',
    'ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD OPERATOR 1 < (int,int)',
    'ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD FUNCTION 1 (int) btint4cmp(int,int)',
    'ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD OPERATOR 6 < (int,int)',
    'ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD FUNCTION 0 (int) btint4cmp(int,int)',
    'CREATE OPERATOR CLASS fresh FOR TYPE int USING witness_1 AS STORAGE text',
    'CREATE OPERATOR FAMILY public.fresh USING btree',
    'CREATE OPERATOR FAMILY public.fresh USING absent_am',
    'CREATE OPERATOR FAMILY public.fresh USING heap',
]


def scalar(db,sql):
    return db.execute(sql).fetchone()[0]


def access(state):
    names = {k:state[k] for k in ('database','schemas','creationSchema','createSchemas','closedNames')}
    methods = state['methods']
    return dict(tables=[],operatorFamilyAccess=dict(namespaces=names,closedMethods=CLOSED,
                indexMethods=[m['name'] for m in methods if m['kind']=='i'],
                tableMethods=[m['name'] for m in methods if m['kind']=='t']))


def physical(db):
    raw = {k:scalar(db,q) for k,q in physical_queries().items()}
    return dict(families=[f for f in raw['families'] if f['key']['schema']!='pg_catalog'],
                classes=[c for c in raw['classes'] if c['key']['schema']!='pg_catalog'],
                members=[m for m in raw['members'] if m['family']['schema']!='pg_catalog'],
                defaults=[d for d in raw['defaults'] if d[0] in CLOSED])


def snapshot(db):
    st = scalar(db,"""SELECT json_build_object('actor',current_user,'database',current_database(),
        'creationSchema',current_schema,'schemas',array(SELECT nspname FROM pg_namespace ORDER BY nspname),
        'ownedSchemas',array(SELECT nspname FROM pg_namespace WHERE pg_has_role(nspowner,'USAGE') ORDER BY nspname),
        'ownedRoles',array(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE') ORDER BY rolname),
        'createSchemas',array(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'CREATE') ORDER BY nspname))""")
    methods = db.execute("""SELECT amname::text,oid,amtype,amhandler::regproc::text FROM pg_am
                           WHERE amname=ANY(%s) ORDER BY amname""",(CLOSED,)).fetchall()
    st.update(methods=[],closedNames=NAMES,closedOperators=OPERATORS,protectedObjects=[],restrictedObjects=[])
    for name,oid,kind,handler in methods:
        require((kind,handler) in [('i','bthandler'),('t','heap_tableam_handler')],(name,kind,handler))
        count = 5 if kind=='i' else 0
        st['methods'].append(dict(name=name,oid=oid,kind=kind,strategies=count,support=count,
                                  optionsProc=count,orderByOperator=False,storage=False,
                                  adjust='btree' if kind=='i' else 'none'))
    st['operators'] = db.execute(aggregate("""SELECT oid::bigint AS oid,oprnamespace::regnamespace::text AS schema,
          oprname AS name,oprleft::bigint AS left,oprright::bigint AS right,oprresult::bigint AS result
          FROM pg_operator WHERE oprname=ANY(%s) ORDER BY oid"""),(OPERATORS,)).fetchone()[0]
    st.update(physical(db))
    cat = snapshot_query(lambda q:scalar(db,q),TYPES,ROUTINES)
    cat.update(casts=[],transforms=[],languages=[],identityScope=dict(database=st['database'],anchors=[]))
    return dict(tables=[],conversionState=cat,operatorFamilyDefinitionState=st)


def observe(db,q):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(q)
            return '00000',physical(db)
    except psycopg.Error as e:
        return e.sqlstate,None


def comparable(rows):
    return sorted(json.dumps(r,sort_keys=True) for r in rows)


CONTROL_DIGEST = 'c56af178f9dab3ea2ef601e90a0a5d391b020595aaa225480f2874c8930f1d33'
RESULTS = {
    'absent':'479f341d1286d55f1d3e16cd502a046cad7a4d0bedb2a1f2b0dc43f61bf89c08',
    'table':'be945b7262390b1b886db0f7e2675662594d43882b3b568085e2882d67ed855b',
    'index':'c47874fee0c3c7cb5d6edbf192279bbb156e63786e796865cd9a5683415cc10a',
    'family':'93e35c1cd6e5ff5b91b9657363cafe3c2190c6fbadb932ff67b0a691c9916389',
    'class':'22a1d5a97b43eb73277b7ae5b2a6026e91a2360fe3e04ddff78a3f9873d357c6',
}
# Explicitly qualified missing namespaces and non-index access methods.
EARLY = {2802,2842,2843,2844,2851,2854,2857,2860,*range(30004,30018),30029,30030}
STOCK_INDEX = {30018,30019,30020,30021,30028}


DECLARATION = {
    'family_storage':[71,2815,2816,2817,2819,2820,2835,2836,2837,2838,2839,2843,30015,30016],
    'repeated_storage':[2810],
    'operator_types':[2811,2821,2822,2823,2824,2841],
}
IMPOSSIBLE = {i:'opfamily.'+code for code,ids in DECLARATION.items() for i in ids}
PRIOR = '09dcf5daa29f99f07e7b69d6f77ac42c94a89980dbfaebd58941a89c438e9b6b'


def original(i, row):
    # Keep the declaration-only report pinned separately from the decision
    # under the prepared catalog. Explicit snapshots below have no such seed.
    if i in IMPOSSIBLE:
        require('familyTransition' not in row,(i,row))
        return row
    if i in {2802,2842,30008,30009,30010}:
        state = '3F000'
    elif i in {30012,30017,30030}:
        state = '55000'
    elif i in {30013,30014,*STOCK_INDEX}:
        state = None
    else:
        state = '42704'
    require(row['externalConditions'] and row['familyTransition']['sqlstate']==state and
            row['status']==('invalid' if state else 'valid') and
            row.get('diagnostic',{}).get('code')==('postgresql.'+state if state else None),(i,row))
    return transitions.previous(row)


def prerequisite(i,doc):
    tag,wrapped = next(iter(doc['ast'].items()))
    cmd = wrapped['command']
    require(tag in ('opFamily','writtenOpFamily'),('unexpected family AST',i,tag))
    if tag=='opFamily':
        ref = cmd['object']
        target = ([ref['schema']] if ref['schema'] else [])+[ref['name']]
        change = cmd['action']
    else:
        target = cmd['name']
        change = cmd['change']
    action,body = next(iter(change.items())) if isinstance(change,dict) else (change,{})
    operation = {'createClass':'create-class','createFamily':'create-family',
                 'drop':'drop-class' if body.get('isClass') else 'drop-family'}.get(action,action)
    order = ['destination','index-method'] if action.startswith('create') else ['index-method','object']
    count = len(body.get('items',body.get('members',[])))
    guarded = body.get('guarded',body.get('ifExists',False))
    row = original(i,doc['static'])
    details = row['staticContract']
    status = 'invalid' if i in IMPOSSIBLE else 'unsupported'
    require(row['profile']==(LEGACY if tag=='opFamily' else PROFILE) and
            row['status']==details['status']==status and row['evidence']=='none' and
            row['diagnostic']['code']==IMPOSSIBLE.get(i,'opfamily.catalog') and
            row.get('refutation')==('operator-family-members' if i in IMPOSSIBLE else None) and
            details['kind']=='operator-family-prerequisites' and details['stage']=='catalog-check' and
            details['resolution']==('declaration-refutation' if i in IMPOSSIBLE else 'registration') and
            details['target']==target and details['method']==cmd['method'] and details['operation']==operation and
            details['guarded']==guarded and details['memberCount']==count and details['lookupOrder']==order and
            details['conditions'] and details['earlyLookup']==dict(field='operatorFamilyAccess',
                type='OperatorFamilyDefinitionContract.Access') and
            details['obligations']==[dict(field='operatorFamilyDefinitionState',type='OperatorFamilyDefinitionContract.State'),
                                     dict(field='conversionState',type='ConversionContract.State')] and
            not any(k.startswith('output') for k in row),('family prerequisites',i,row))
    return row


def pairs(binary,path):
    candidates = probes()
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(ids)==len(set(ids))==62 and all(candidates[i]['mode']=='default' for i in ids),ids)
    rows = [(i,candidates[i]['sql']) for i in ids]+list(enumerate(CONTROLS,30000))
    docs = typed(binary,path,[q for i,q in rows],dict(tables=[]))
    items = [(i,q,r['canonical']) for (i,q),r in zip(rows,docs,strict=True)]
    require((digest(items[:62]),digest(items[62:]))==(REVIEWED,CONTROL_DIGEST),
            ('unreviewed operator family statements',digest(items)))
    require(len(IMPOSSIBLE)==21 and sum(i<30000 for i in IMPOSSIBLE)==19,'family refutation count')
    raw = typed(binary,path,[q for i,q,c in items],dict(tables=[],rawModeVariables=[]))
    require([x['static'] for x in docs]==[x['static'] for x in raw],'empty operator family contexts disagree')
    forms = typed(binary,path,[c for i,q,c in items],dict(tables=[]))
    jobs, prior = [], []
    for (i,q,c),doc,rendered in zip(items,docs,forms,strict=True):
        require(doc['ast']==rendered['ast'] and doc['static']==rendered['static'] and c==rendered['canonical'],
                ('bare round trip',i,q))
        prior.append(prerequisite(i,doc))
        jobs.extend((text,doc['static']) for text in (q,c))
    require(digest(prior)==PRIOR,('family prerequisite drift',digest(prior)))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda t:checked_report(binary,path,*t),jobs))
    for part in [None,dict(tables=[],extra=True),dict(tables=[],rawModeVariables=['x'])]:
        rows = typed(binary,path,[q for i,q,c in items if i in [71,2810,2811,2835]],part)
        for doc in rows:
            require('staticContract' not in doc['static'],('unexpected fallback',part,doc['canonical']))
    return items


def projected(st):
    return {k:st[k] for k in ('families','classes','members','defaults')}


def compare(result,ctx,expected,case):
    state,after = expected
    require('staticContract' not in result,('overrode supplied inventory',case))
    require(result['profile']==PROFILE,('profile',case,result['profile']))
    if state!='00000':
        status,error = (('unsupported','opfamily.access') if state=='outside' else
                        ('invalid','opfamily.access' if state=='malformed' else 'postgresql.'+state))
        require(result['status']==status and result['diagnostic']['code']==error and
                not any(k.startswith('output') for k in result),('family diagnostic',case,status,error,result))
        if 'operatorFamilyAccess' in ctx and state not in ['outside','malformed']:
            require(result.get('refutation')=='operator-family-access',('lookup evidence',case))
        return
    require(result['status']=='valid',(case,result.get('diagnostic')))
    if 'operatorFamilyAccess' in ctx:
        require(result['catalogUnchanged'] and result['outputCatalog']==ctx and
                'outputOperatorFamilyDefinitionState' not in result,('guarded skip',case))
        return
    st = ctx['operatorFamilyDefinitionState']
    out = result['outputOperatorFamilyDefinitionState']
    for k in st:
        if k in after:
            require(comparable(out[k])==comparable(after[k]),('physical catalog',case,k))
        else:
            require(out[k]==st[k],('unrelated catalog change',case,k))
    require(result.get('catalogUnchanged',False)==(st==out),('catalog change flag',case))


def replay(binary,path,ctx,items,answers):
    left = typed(binary,path,[q for i,q,c in items],ctx)
    right = typed(binary,path,[c for i,q,c in items],ctx)
    jobs = []
    for (i,q,c),a,b in zip(items,left,right,strict=True):
        require(a['ast']==b['ast'] and {'opFamily','writtenOpFamily'} & a['ast'].keys() and
                a['canonical']==b['canonical']==c and a['static']==b['static'],('round trip',i,q))
        compare(a['static'],ctx,answers[i],(i,q))
        jobs.extend((s,a['static']) for s in (q,c))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda t:checked_report(binary,path,*t),jobs))
    return {i:a['static'] for (i,q,c),a in zip(items,left,strict=True)}


def guards(binary,path,ctx,items,full):
    def change(i,edit,code='outside'):
        part = deepcopy(access(ctx['operatorFamilyDefinitionState']))
        edit(part['operatorFamilyAccess'])
        replay(binary,path,part,[items[i]],{i:(code,None)})

    change(69,lambda a:a['closedMethods'].remove('witness_1'))
    change(69,lambda a:a['namespaces']['closedNames'].remove('witness_1'))
    change(69,lambda a:a['indexMethods'].append('heap'))
    change(69,lambda a:a['namespaces']['schemas'].append('public'))
    change(69,lambda a:a['namespaces'].update(creationSchema='missing'))
    change(69,lambda a:a.update(unknown=[]),'malformed')
    change(69,lambda a:a.pop('tableMethods'),'malformed')
    for key in ['conversionState','operatorFamilyDefinitionState']:
        part = dict(ctx)
        part.pop(key)
        for doc in typed(binary,path,[items[i][1] for i in [71,2810,2811,2835]],part):
            require('staticContract' not in doc['static'],('unexpected partial inventory fallback',key,doc['canonical']))
    # A compact inventory must never alter a complete catalog's answer.
    conflict = dict(ctx,operatorFamilyAccess={'malformed':True})
    rows = typed(binary,path,[q for i,q,c in items.values()],conflict)
    for (i,q,c),doc in zip(items.values(),rows,strict=True):
        require(doc['static']==full[i],('explicit catalog precedence',i,q))


def handoff(binary,path,db,items,k):
    with db.transaction(force_rollback=True):
        ctx = snapshot(db)
        original = deepcopy(ctx)
        frames = []
        inputs = [items[i][k] for i in range(30000,30004)]
        for q in inputs:
            frames.append(ctx)
            result, = typed(binary,path,[q],ctx)
            checked_report(binary,path,q,result['static'])
            db.execute(q)
            compare(result['static'],ctx,('00000',physical(db)),q)
            ctx = dict(ctx,operatorFamilyDefinitionState=result['static']['outputOperatorFamilyDefinitionState'])
        require(ctx==original,'family and class inverse operations')
        rows = typed(binary,path,inputs,dict(statementContexts=frames))
        for row,frame,after,q in zip(rows,frames,frames[1:]+[ctx],inputs,strict=True):
            compare(row['static'],frame,('00000',projected(after['operatorFamilyDefinitionState'])),q)
        shared = typed(binary,path,inputs,original)
        for row,q in zip(shared,inputs,strict=True):
            compare(row['static'],original,observe(db,q),q)


def restricted(binary,path,db,items):
    with db.transaction(force_rollback=True):
        db.execute('CREATE ROLE opf_plain; SET LOCAL ROLE opf_plain')
        ctx = snapshot(db)
        require('public' not in ctx['operatorFamilyDefinitionState']['createSchemas'],'unexpected CREATE privilege')
        rows = [items[i] for i in [30028,30029,30030,30008,30009,30010]]
        answers = {}
        for i,q,c in rows:
            answers[i] = observe(db,q)
            state = '3F000' if i in [30008,30009,30010] else '42501'
            require(answers[i]==observe(db,c)==(state,None),('namespace precedence',q,answers[i]))
        replay(binary,path,ctx,rows,answers)
        replay(binary,path,access(ctx['operatorFamilyDefinitionState']),rows,answers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    counts = {}
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder)/'catalog.json'
        rows = pairs(args.binary,path)
        items = {p[0]:p for p in rows}
        restricted(args.binary,path,db,items)
        changed = {i:set() for i in IMPOSSIBLE}
        for label,setup in SETUPS.items():
            with db.transaction(force_rollback=True):
                if setup:
                    db.execute(setup)
                ctx = snapshot(db)
                actual,partial = {},{}
                for i,q,c in rows:
                    actual[i] = observe(db,q)
                    require(actual[i]==observe(db,c),('native rendering',label,i))
                    if i in IMPOSSIBLE:
                        require(actual[i][0]!='00000',('universal exclusion',label,i))
                        changed[i].add(actual[i][0])
                    decidable = i in EARLY or (label in ('absent','table') and i not in STOCK_INDEX)
                    partial[i] = actual[i] if decidable else ('outside',None)
                require(digest([(i,q,actual[i][0]) for i,q,c in rows])==RESULTS[label],
                        ('changed first errors',label))
                counts[label] = [dict(Counter(x[0] for x in pop.values())) for pop in (actual,partial)]
                full = replay(args.binary,path,ctx,rows,actual)
                replay(args.binary,path,access(ctx['operatorFamilyDefinitionState']),rows,partial)
                if label=='absent':
                    guards(args.binary,path,ctx,items,full)
                if label=='family':
                    for k in (1,2):
                        handoff(args.binary,path,db,items,k)
        require(all(len(changed[i])>=2 for i in IMPOSSIBLE if i<30000),
                ('missing first-error variation',changed))
    print(f'Passed 62 generated and {len(CONTROLS)} control operator family pairs across five complete '
          'and five compact snapshots with 21 structural exclusions, guarded drops and class dependencies.',counts)


if __name__=='__main__':
    main()
