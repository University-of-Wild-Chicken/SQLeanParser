#!/usr/bin/env python3
"""Replay PostgreSQL 16 table and query destination production pairs in closed catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import check_materialization_transitions_cli as transitions
import check_definition_lookup_cli as lookup
import check_schema_materialization_cli as destinations_check
import check_prepared_projection_cli as prepared
from check_assurance_cli import EXE
from check_create_population_cli import PHYSICAL, compare as compare_heap, relation_sql
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
import check_relation_production_pairs_cli as alter
from table_creation_catalog import NAMESPACE_SQL
from check_table_shape_obligations_cli import GENERATED as ISOLATED, generated
from check_standalone_placement_cli import GENERATED as PLACEMENT, generated as placed


# IDs from the pinned grammar, including the original and parser-rendered
# spellings. No statement reaches a server until both forms are verified.
RANGES = ((311,314), (730,732), (747,747), (853,862), (909,909), (914,914),
          (916,919), (921,921), (923,923), (1149,1153), (1251,1257), (1259,1260),
          (1262,1275), (1277,1278), (1280,1293), (1295,1296), (1298,1311),
          (1313,1314), (1316,1329), (1332,1332), (1334,1347), (1350,1350),
          (1352,1353), (1355,1363), (1365,1374), (1386,1391), (1594,1617),
          (1819,1819), (2883,2883), (2898,2898),
          (56,56), (67,67), (113,113), (290,290), (301,301), (1990,2009),
          (2011,2026), (2028,2032), (2034,2035), (4873,4874),
          (365,366), (4899,4900), (4909,4928))
REVIEWED = '17fb3cbf7b51b16ce018c51df3b493aef3050d909f65c4e7c1b837353f582ec4'
STATES = {
    'absent': '4a1540a2ce2b42b534cad02665e9a984f0d5e0aceeaa953eb80684da876d8845',
    'present': '8968a8388347d988f501ac80482913e7049c2eff21b6609027ac29825cebb296',
    'other': '499ada4110b2dd372e5805063a60ebe8afac226edf306ad15bee8a43fd0d7507',
}
EMPTY = {'tables': [], 'rawModeVariables': []}
# These compact declarations have no possible successful registration
# under the stock heap option inventory. First errors remain contextual.
DECLARATIONS = {
    'ddl.check_default': (1365, 1368, 1369, 1371, 1372, 1374),
    'ddl.bound_default': (1149, 1150, 1151, 1152, 1153),
    'ddl.repeated_parent': (1819,),
    'ddl.repeated_override': (1363, 1370),
    'ddl.temporary_parent': (*range(1323, 1329), 1337, 1338, 1339),
    'ddl.heap_option': (1263, 1299, 1335),
}
# These can succeed only when the supplied table list changes. Unlike
# DECLARATIONS, the parent failures are specific to the empty table list.
PARENT_REFUTED = {313, 1260, 1329, 1332, 1334, 1336, 1340}
REFUTED = {i: reason for reason, ids in DECLARATIONS.items() for i in ids}


def digest(rows):
    return hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()


def reviewed(binary, path):
    inputs = probes() + probes(True)
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(set(ids)) == len(ids) == 246 and all(inputs[i]['mode']=='default' for i in ids), ids)
    texts = [inputs[i]['sql'] for i in ids]
    left = typed(binary,path,texts,EMPTY)
    pairs = [(i,s,x['canonical']) for i,s,x in zip(ids,texts,left,strict=True)]
    require(digest(pairs)==REVIEWED,('unreviewed pairs',digest(pairs)))
    right = typed(binary,path,[c for _,_,c in pairs],EMPTY)
    for (i,sql,_),a,b in zip(pairs,left,right,strict=True):
        require(a['ast']==b['ast'] and a['canonical']==b['canonical'] and a['static']==b['static'],
                ('empty replay',i,sql))
    return pairs,{i:x['static'] for i,x in zip(ids,left,strict=True)}


def family(sql):
    if sql.startswith('ALTER TABLE'):
        return 'alter'
    if sql.startswith('DROP TABLE'):
        return 'drop'
    if ' AS ' in sql or sql.startswith('REFRESH '):
        return 'destination'
    return 'create'


def heaps(db):
    return db.execute(relation_sql(include_public=True)).fetchone()[0]


def inventory(db):
    namespace, = db.execute(NAMESPACE_SQL).fetchone()
    storage, = db.execute(PHYSICAL).fetchone()
    require(namespace['creationSchema']=='public' and storage['tempPrivilege'] and
            namespace['searchPath']==[storage['tempSchema'],'pg_catalog','public'] and
            storage['builtinNamespace'], 'expected private public and temporary namespaces')
    tables = []
    for h in heaps(db):
        require(h['kind']=='r' and h['persistence']=='p' and h['id']==['public','witness_1'] and
                h['columns'] in [[['witness_1','integer',True]],[['different','integer',True]]] and
                db.execute("SELECT NOT EXISTS(TABLE public.witness_1)").fetchone()==(True,),h)
        tables.append(dict(schema='public',name='witness_1',exposeUnqualified=True,namedKeys={},primaryKey=[],uniqueKeys=[],
                           columns=[dict(name=n,type=t,nullable=k) for n,t,k in h['columns']]))
        storage['simpleParents'].append(h['id'])
        storage['stored'].append(dict(id=h['id'],persistence='p',onCommit=None,ofType=None,parents=[],
            properties=dict(bound=None,partition=None,attributes=[],constraints=[],sequences=[],options=[])))
    state = dict(tables=tables,tableNamespace=namespace,tableStorage=storage)
    compare_heap(state,heaps(db),namespace)
    return state


def destinations(db, before):
    ns = before['tableNamespace']
    site, = db.execute("""SELECT jsonb_build_object(
      'database',current_database(),
      'temporarySchema',(SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()),
      'temporaryPrivilege',has_database_privilege(current_user,current_database(),'TEMP'),
      'databaseSpace',dattablespace::bigint,'permanentSpace',dattablespace::bigint,'temporarySpace',dattablespace::bigint,
      'accessMethods',(SELECT json_agg(json_build_array(amname,amtype='t')) FROM pg_am),
      'defaultMethod',current_setting('default_table_access_method'),
      'tablespaces',(SELECT json_agg(json_build_object('name',spcname,'oid',oid::bigint,
        'create',has_tablespace_privilege(current_user,oid,'CREATE'))) FROM pg_tablespace),
      'otherPrepared',ARRAY(SELECT name FROM pg_prepared_statements))
      FROM pg_database WHERE datname=current_database() AND current_setting('default_tablespace')=''
         AND current_setting('temp_tablespaces')=''""").fetchone()
    require(site['otherPrepared']==[] and site['defaultMethod']=='heap' and
            all(s=='public' for s,n in ns['relations'] if n=='witness_1'),site)
    state, = db.execute("""SELECT jsonb_build_object(
        'actor',current_user,'superuser',rolsuper,
        'ownedRoles',ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE')),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE nspname=ANY(current_schemas(true))
             AND has_schema_privilege(oid,'USAGE'))) FROM pg_roles WHERE rolname=current_user""").fetchone()
    state.update({k:ns[k] for k in ['creationSchema','searchPath','createSchemas']})
    state.update(schemas=ns['namespaces'], closedNames=['witness_1'],otherRelations=[],
                 types=[dict(schema=s,name=n) for s,n in ns['types'] if n in ('witness_1','_witness_1')], stores=[])
    for t in before['tables']:
        cols = [dict(name=c['name'],type='INTEGER',nullable=True,collation=None) for c in t['columns']]
        state['stores'].append(dict(id=dict(schema=t['schema'],name=t['name']),
            owner=state['actor'],readers=[],columns=cols,rows=[],definition=None,
            aliases=[],populated=True,indexes=[]))
    return dict(tables=[],materializationState=state,executeIntoState=site)


def materialized(db):
    from psycopg import sql
    result = []
    for ns,kind,persist,owner,populated,method,space,opts,cols,definition in db.execute("""
        SELECT nspname,relkind,relpersistence,pg_get_userbyid(relowner),relispopulated,
            amname,reltablespace,coalesce(reloptions,'{}'),relnatts,
            CASE WHEN relkind='m' THEN pg_get_viewdef(c.oid,true) END
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace JOIN pg_am a ON a.oid=relam
        WHERE relname='witness_1' AND (nspname='public' OR n.oid=pg_my_temp_schema()) ORDER BY c.oid""").fetchall():
        require(kind in ('r','m') and cols in (0,1), (ns,kind,cols))
        count = db.execute(sql.SQL('SELECT count(*) FROM {}.witness_1').format(
            sql.Identifier(ns))).fetchone()[0] if populated else 0
        result.append([ns,kind,persist,owner,populated,method,space,opts,cols,definition,count])
    return result


def observe(db, key, sql):
    import psycopg
    if key=='alter':
        return alter.observe(db,sql)
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            if key=='destination':
                return '00000',materialized(db)
            rels = heaps(db)
            # OIDs are allocated separately between rolled-back observations.
            for r in rels:
                del r['relOid'],r['rowType']
            return '00000',(rels,db.execute(NAMESPACE_SQL).fetchone()[0]) if key=='create' else rels
    except psycopg.Error as exc:
        return exc.sqlstate,None


def snapshots(db):
    db.execute(alter.OPTIONS)
    changes = alter.snapshot(db)
    db.execute('CREATE TEMP TABLE activate_session(); DROP TABLE activate_session')
    created = inventory(db)
    return {'alter':changes,'create':created,'drop':{'tables':created['tables']},
            'destination':destinations(db,created)}


def compare_destination(model, rows, case, state):
    before = state['materializationState']
    result = model.get('outputMaterializationState')
    if result is None:
        require(model.get('catalogUnchanged') and case[0] in (4899,4900), case)
        result = before
    require(len(rows)==len(result['stores']),case)
    for r,stored in zip(rows,result['stores'],strict=True):
        ns,kind,persist,owner,populated,method,space,opts,cols,definition,count = r
        name = dict(schema=ns,name='witness_1')
        require(stored['id']==name and stored['owner']==owner and stored['populated']==populated and
                len(stored['columns'])==cols and len(stored['rows'])==count and
                not stored['indexes'] and not stored['aliases'] and not stored['readers'], (case,stored,r))
        require((kind=='m') == (definition is not None) == (stored['definition'] is not None), case)
        if kind=='m':
            require(definition.strip().rstrip(';')==stored['definition'].strip().rstrip(';').strip()=='SELECT',case)
        if cols:
            require(stored in before['stores'], (case,stored))
        else:
            # A source-free, zero-column SELECT contributes one empty tuple,
            # independently of its width. WITH NO DATA creates the descriptor only.
            require(stored['rows']==[[]]*count and name in result['types'] and
                    dict(schema=ns,name='_witness_1') in result['types'], case)
        if ns!='public' or persist!='p' or case[0] in (2014,):
            require(model.get('outputTablePlacement')==dict(schema=ns,name='witness_1',
                    persistence=persist,accessMethod=method,tablespace=space,options=opts,onCommit=None),
                    (case,model.get('outputTablePlacement')))
        else:
            require((method,space,opts)==('heap',0,[]), case)


def compare(model, observation, case, key, state, checked=False):
    if key=='alter':
        return alter.compare(model,observation,case,checked)
    code,result = observation
    require(model['assurance']==('executable' if checked else 'declarative'),case)
    if code!='00000':
        # The logical materialization API predates SQLSTATE diagnostics.
        # Its classification is narrower here than the class name alone:
        # the only failing stored-column condition is excess aliases.
        equivalents = {'materialization.exists':'42P07','materialization.kind':'0A000',
                       'materialization.target':'42P01','materialization.columns':'42601'}
        diag = model.get('diagnostic',{}).get('code')
        require(model['status']==('rejected' if checked else 'invalid') and
                (diag=='postgresql.'+code or (key=='destination' and equivalents.get(diag)==code)) and
                'outputCatalog' not in model and 'outputMaterializationState' not in model and
                'outputTablePlacement' not in model, (case,code,model['status'],diag))
        if key=='create':
            require(model['refutation']=='table-storage-derivation', case)
        return
    require(model['status']==('checked' if checked else 'valid') and
            model['evidence']==('checker-acceptance' if checked else 'declarative-derivation') and
            model['externalConditions'], (case,model['status'],model.get('diagnostic')))
    if key=='destination':
        compare_destination(model,result,case,state)
    elif key=='drop':
        require(not result and model['outputCatalog']['tables']==[] and
                model['catalogUnchanged']==(not state['tables']),case)
    else:
        compare_heap(model['outputCatalog'],*result)
        require(model['catalogUnchanged']==(len(result[0])==len(state['tables'])),case)


def replay(binary, path, pairs, contexts, outcomes):
    for key,state in contexts.items():
        selected = [x for x in pairs if family(x[1])==key]
        left = typed(binary,path,[s for _,s,_ in selected],state)
        right = typed(binary,path,[c for _,_,c in selected],state)
        for (i,sql,canonical),a,b in zip(selected,left,right,strict=True):
            require(a['ast']==b['ast'] and a['canonical']==canonical==b['canonical'] and
                    a['static']==b['static'], ('rendering',i))
            compare(a['static'],outcomes[i],(i,sql),key,state)
            if i in (311,731,856,914,921,1251,1262,1277,1332,1365,1367,1594,2019,1990,365,113,4873):
                for text in (sql,canonical):
                    run = subprocess.run([binary,'--assurance','checked','--schema',path],
                                         text=True,input=text,capture_output=True,timeout=30)
                    require(run.returncode==(0 if outcomes[i][0]=='00000' else 1), (i,run.stdout[:300]))
                    compare(json.loads(run.stdout),outcomes[i],(i,text),key,state,True)


# These cells previously required physical placement information. Keep the
# original decision digests below and independently pin the added judgments
# with their native SQLSTATE and the scope of each refutation.
REGISTRATIONS = {
    'absent': '7814f047800b055cabcae63b7dee213f4d95cc69c5b5e3b6cda167c434560849',
    'present': 'e46f082a2d710617ba53d3e5f4ab13e3a82cd68cda3b84685e53fad438febad1',
    'other': '150af0ae50993e0653470fa6f391508f6b9031b97edc7ed41a9c8454d57559ed',
}


def namespace_only(binary, path, pairs, supplied, outcomes, label):
    from check_creation_lookup_cli import compare as registration

    absent = label == 'absent'
    added = []
    state = {k:v for k,v in supplied.items() if k!='tableStorage'}
    selected = [row for row in pairs if family(row[1])=='create']
    left = typed(binary,path,[s for _,s,_ in selected],state)
    right = typed(binary,path,[c for _,_,c in selected],state)
    decisions = []
    for (i,sql,canonical),a,b in zip(selected,left,right,strict=True):
        require(a['ast']==b['ast'] and a['canonical']==canonical==b['canonical'] and
                a['static']==b['static'], ('namespace rendering',i))
        model = a['static']
        require(model['profile']=='sqlean-pg16-schema-table-create-v0.1', (i,model['profile']))
        if model['status']=='unsupported':
            require('outputCatalog' not in model,i)
            continue
        code, result = outcomes[i]
        # Without tableStorage an ordinary table can still be registered.
        # Compare its complete logical namespace, columns and persistence.
        if (model.get('refutation') == 'table-registration' or
                (code == '00000' and not model['catalogUnchanged']) or
                (not absent and i in (1257, 1264))):
            verdict = registration(model, state, (code, result, []), (label, i))
            if code == '00000':
                require(verdict == 'created' and absent, ('namespace creation', label, i))
            added.append([i, code, model.get('refutation', 'created'), model.get('diagnostic', {}).get('code')])
            continue
        decisions.append(i)
        if code=='00000':
            require(model['status']=='valid' and model['catalogUnchanged'] and
                    model['outputCatalog']['tableNamespace']==state['tableNamespace'] and
                    'tableStorage' not in model['outputCatalog'], ('namespace skip',i))
        else:
            require(model['status']=='invalid' and model['diagnostic']['code']=='postgresql.'+code and
                    'outputCatalog' not in model, ('namespace error',i,code,model.get('diagnostic')))
    require(len(added) == (8 if absent else 51) and digest(added) == REGISTRATIONS[label],
            ('namespace registrations', label, added))
    # No allocation, storage method or temporary-schema premise is silently
    # inferred. The supported decision set is pinned separately from errors.
    expected = ('a1172533c3d084786525ac94fdb375567c580e310fddd5e01d2a3fcd38ddfeed' if absent else
                'fd60225e118b4134013fec742d9442a5a523bb0644fa0b94f8f73b8b656ee6b6')
    require(len(decisions)==(98 if absent else 61) and digest(sorted(decisions))==expected,
            ('namespace-only decisions',decisions))


def fresh(binary, path, pairs, outcomes):
    left = typed(binary,path,[s for _,s,_ in pairs],None)
    right = typed(binary,path,[c for _,_,c in pairs],None)
    for (i,s,c),a,b in zip(pairs,left,right,strict=True):
        require(a['ast']==b['ast'] and a['canonical']==c==b['canonical'] and a['static']==b['static'],
                ('fresh rendering',i))
        code = outcomes[i][0]
        model = a['static']
        if code=='00000':
            require(model['status']=='valid' and model['evidence']=='declarative-derivation', (i,s,model['status']))
        else:
            require(model['status']=='invalid' and model['diagnostic']['code']=='postgresql.'+code,
                    ('fresh first error',i,s,code,model.get('diagnostic')))


def stock_guards(binary, path, db):
    from check_system_protection_cli import confirm
    texts = ['ALTER TABLE pg_class ALTER relname SET NOT NULL', 'DROP TABLE IF EXISTS pg_class CASCADE']
    stock = typed(binary,path,texts,EMPTY)
    forms = [x['canonical'] for x in stock]
    prior = confirm(stock[0]['static'])
    drop = stock[1]['static']
    require(prior['status']=='unsupported' and prior['diagnostic']['code']=='ddl_shape' and
            drop['status']=='invalid' and drop['diagnostic']['code']=='postgresql.42501' and
            drop['profile']=='sqlean-pg16-initial-administration-v0.1' and drop['externalConditions'] and
            drop['snapshotObligation']==prior['diagnostic'] and drop['evidence']=='none' and
            'outputCatalog' not in drop, ('stock drop protection',drop))
    rich = dict(EMPTY,rawModeVariables=['bound'])
    for state,left in [(EMPTY,stock), (rich,typed(binary,path,texts,rich))]:
        right = typed(binary,path,forms,state)
        for sql,form,a,b in zip(texts,forms,left,right,strict=True):
            require(a['ast']==b['ast'] and a['canonical']==form==b['canonical'] and a['static']==b['static'],
                    ('stock guard rendering',sql))
            if state==EMPTY:
                for text in (sql,form):
                    require(observe(db,family(sql),text)==('42501',None), ('stock protection',text))
            else:
                # In a caller-supplied environment neither command can assume the stock inventory.
                require(a['static']==prior, ('stock protection escaped profile',sql,a['static']))


def guards(binary, path, pairs, contexts):
    # Explicit omissions must not be interpreted as complete empty inventories.
    texts = {i:s for i,s,_ in pairs}
    for key,i,edit in [
        ('alter',730,lambda s:s['relationAlterState'].update(closedNames=[])),
        ('alter',732,lambda s:s['relationAlterState']['relationships'].pop('environment')),
        ('alter',921,lambda s:s['relationAlterState']['relationships']['environment'].update(stockScalars=False)),
        ('create',1262,lambda s:s['tableStorage'].pop('indexAccessMethods')),
        ('create',1251,lambda s:s['tableStorage'].update(tempSchema=None)),
        ('create',311,lambda s:s.pop('tableNamespace')),
        ('destination',365,lambda s:s.pop('executeIntoState')),
        ('destination',4910,lambda s:s['executeIntoState'].update(temporarySchema=None)),
        ('destination',56,lambda s:s.pop('materializationState'))]:
        state = deepcopy(contexts[key])
        edit(state)
        record, = typed(binary,path,[texts[i]],state)
        model = record['static']
        require(model['status']=='unsupported' and not any(k.startswith('output') for k in model),
                (i,model['status'],model.get('diagnostic')))


# Distinct destination names test failure order independently of the
# same-name lookup and placement conflicts in the grammar witnesses.
CONTROLS = [
    ('CREATE TEMP TABLE departed PARTITION OF witness_1 (missing) DEFAULT', '42809'),
    ('CREATE TABLE departed PARTITION OF witness_1 (missing) DEFAULT WITH (mismatch)', '22023'),
    ('CREATE TABLE departed PARTITION OF witness_1 (missing) DEFAULT TABLESPACE nowhere', '42704'),
    ('CREATE TABLE departed PARTITION OF witness_1 (missing) DEFAULT USING mismatch', '42703'),
    ('CREATE TABLE witness_1 PARTITION OF witness_1 (missing) DEFAULT USING mismatch', '42703'),
    ('CREATE UNLOGGED TABLE departed PARTITION OF witness_1 DEFAULT', '42P17'),
    ('CREATE TEMP TABLE departed PARTITION OF witness_1 DEFAULT USING missing', '42809'),
    ('CREATE TEMP TABLE departed PARTITION OF witness_1 DEFAULT TABLESPACE missing', '42704'),
    ('CREATE TEMP TABLE departed PARTITION OF witness_1 DEFAULT WITH (missing)', '22023'),
    ('CREATE TABLE departed PARTITION OF witness_1 FOR VALUES IN (DEFAULT)', '42P17'),
    ('CREATE TABLE departed PARTITION OF witness_1 FOR VALUES FROM (DEFAULT) TO (DEFAULT)', '42P17'),
    ('CREATE TABLE departed PARTITION OF witness_1 DEFAULT', '42P17'),
    ('CREATE TABLE departed PARTITION OF witness_1 (missing) DEFAULT', '42703'),
    ('CREATE TEMP TABLE departed PARTITION OF witness_1 DEFAULT', '42809'),
    ('CREATE TABLE departed PARTITION OF witness_1 DEFAULT USING missing_method', '42704'),
    ('CREATE TABLE departed PARTITION OF witness_1 DEFAULT WITH (missing_opt)', '22023'),
    ('CREATE TABLE departed OF witness_1 ON COMMIT DROP', '42809'),
    ('CREATE TABLE departed OF missing_type ON COMMIT PRESERVE ROWS', '42704'),
    ('CREATE TABLE witness_1 OF missing_type ON COMMIT DELETE ROWS', '42704'),
    ('CREATE TABLE IF NOT EXISTS witness_1 OF missing_type ON COMMIT DELETE ROWS', '00000'),
    ('CREATE TABLE witness_1 (LIKE missing)', '42P01'),
    ('CREATE TABLE departed (LIKE witness_1, LIKE witness_1)', '42701'),
    ('CREATE TABLE witness_1 PARTITION OF missing DEFAULT', '42P01'),
    ('CREATE TABLE witness_1 ( ) INHERITS (missing)', '42P01'),
    ('CREATE TABLE IF NOT EXISTS witness_1 PARTITION OF missing DEFAULT', '00000'),
    ('CREATE TABLE departed ( ) INHERITS (missing)', '42P01'),
    ('CREATE TABLE departed (LIKE missing)', '42P01'),
    ('CREATE TABLE witness_1 ( ) USING unavailable', '42704'),
    ('CREATE TABLE witness_1 ( ) WITH (missing_opt)', '22023'),
    ('CREATE TABLE witness_1 ( ) TABLESPACE unavailable', '42704'),
    ('CREATE TABLE departed (CONSTRAINT checked CHECK (DEFAULT))', '42601'),
]
CONTROL_REVIEW = '7550528b135b1ddfa4fcc2fbf275d3aeffd76ce5dee2b9940d2fce10c0b12f07'


def controls(binary, path, db, state):
    raw = typed(binary,path,[s for s,_ in CONTROLS],state)
    inputs = [(s,x['canonical'],code) for (s,code),x in zip(CONTROLS,raw,strict=True)]
    require(digest(inputs)==CONTROL_REVIEW,('control spellings changed',digest(inputs)))
    canonical = typed(binary,path,[c for _,c,_ in inputs],state)
    for (s,c,code),first,last in zip(inputs,raw,canonical,strict=True):
        require(first['ast']==last['ast'] and first['static']==last['static'] and last['canonical']==c, s)
        actual = observe(db,'create',s)
        require(actual[0]==code and observe(db,'create',c)==actual, (s,code,actual[0]))
        compare(first['static'],actual,('control',s),'create',state)


def sequence(binary, path, db, pairs, contexts, outcomes):
    """Explicit statement inputs consume a prior certified poststate."""
    forms = {i:(s,c) for i,s,c in pairs}
    for key,ids,field in [('create',[1251,1305,1251],'outputCatalog'),
                          ('alter',[914,730],'outputRelationAlterState')]:
        initial = contexts[key]
        for side in (0,1):
            sql = [forms[i][side] for i in ids]
            first, = typed(binary,path,[sql[0]],initial)
            compare(first['static'],outcomes[ids[0]],(ids[0],sql[0]),key,initial)
            after = first['static'][field]
            state = after if key=='create' else {'tables':[], 'relationAlterState':after}
            snapshots = [initial]+[state]*(len(sql)-1)
            with db.transaction(force_rollback=True):
                db.execute(sql[0])
                observed = [outcomes[ids[0]]]+[observe(db,key,q) for q in sql[1:]]
            expected = ['00000','00000','42P07'] if key=='create' else ['00000','42703']
            require([v[0] for v in observed]==expected, (key,ids))
            results = typed(binary,path,sql,{'statementContexts':snapshots})
            for i,text,model,ctx,actual in zip(ids,sql,results,snapshots,observed,strict=True):
                compare(model['static'],actual,(i,text),key,ctx)
            # A shared snapshot does not apply the earlier edit automatically.
            shared = typed(binary,path,sql,initial)
            for i,text,model in zip(ids,sql,shared,strict=True):
                compare(model['static'],outcomes[i],(i,text),key,initial)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    require(digest([alter.OPTIONS,alter.PROJECTION,alter.CATALOGS])==
            'c5d24c41ebf51d47e1e133eb72376b71afda064f8a14302487194de4a8cff211','fixture changed')
    with TemporaryDirectory() as directory:
        path = Path(directory)/'schema.json'
        pairs,bare = reviewed(args.binary,path)
        counts = {}
        for label,setup in alter.CATALOGS.items():
            with local_cluster(args.local_bin) as db, db.transaction(force_rollback=True):
                if setup:
                    db.execute(setup)
                if label=='absent':
                    stock_guards(args.binary,path,db)
                contexts = snapshots(db)
                outcomes = {}
                for i,sql,canonical in pairs:
                    key = family(sql)
                    obs = observe(db,key,sql)
                    require(obs==observe(db,key,canonical), ('native rendering',i,label))
                    outcomes[i] = obs
                require(digest(sorted((i,x[0]) for i,x in outcomes.items()))==STATES[label],
                        ('native first errors',label))
                counts[label] = dict(sorted(Counter(x[0] for x in outcomes.values()).items()))
                replay(args.binary,path,pairs,contexts,outcomes)
                namespace_only(args.binary,path,pairs,contexts['create'],outcomes,label)
                if label=='present':
                    controls(args.binary,path,db,contexts['create'])
                    sequence(args.binary,path,db,pairs,contexts,outcomes)
                    guards(args.binary,path,pairs,contexts)
                if label=='absent':
                    fresh(args.binary,path,pairs,outcomes)
                    for i,sql,_ in pairs:
                        key = family(sql)
                        if key=='alter' or i in (1265,1266,1267,1283,1284,1285,2019,2023):
                            require(bare[i]['status']=='invalid' and bare[i]['diagnostic']['code']=='postgresql.'+outcomes[i][0],
                                    (i,bare[i]['status'],bare[i].get('diagnostic')))
                        elif i in (2011,2013,2015,2016,2017,2028,2030):
                            reason = 'aliases' if i in (2011,2028) else 'heap-flag' if i in (2013,2030) else 'on-commit'
                            require(bare[i]['status']=='invalid' and bare[i]['diagnostic']['code']=='destination.'+reason
                                    and bare[i]['refutation']=='query-destination'
                                    and bare[i]['staticContract']['resolution']==reason
                                    and outcomes[i][0]!='00000', (i,bare[i]))
                        elif i in (113,2032,2034,2035):
                            plan = bare[i]['staticContract']
                            require(sql.startswith('REFRESH ') and outcomes[i][0]=='42P01'
                                    and bare[i]['status']==plan['status']=='invalid'
                                    and bare[i]['diagnostic']['code']==plan['obstruction']=='destination.missing_relation'
                                    and bare[i]['refutation']=='closed-destination-relation'
                                    and plan['operation']=='refresh' and plan['resolution']=='closed-relations'
                                    and plan['missingRelation']==plan['target']==['witness_1']
                                    and not plan['obligations'], (i,bare[i]))
                        elif i in prepared.GENERATED:
                            cert = bare[i]['preparedProjection']
                            require(bare[i]['status'] == 'valid' and bare[i]['externalConditions'] and
                                    cert['sqlstate'] is None and cert['run'] == (i not in (4899, 4900)) and
                                    bare[i]['catalogUnchanged'] != cert['run'], (i, bare[i]))
                            if cert['run']:
                                require(cert['placement'] and len(cert['after']['stores']) == 1, cert)
                            else:
                                require(cert['placement'] is None and cert['after'] is None, cert)
                        elif i in transitions.EMPTY_PROJECTIONS:
                            require(outcomes[i][0] == "00000", (i, outcomes[i]))
                            transitions.empty_projection(bare[i])
                        elif i in REFUTED:
                            require(bare[i]['status']=='invalid' and bare[i]['diagnostic']['code']==REFUTED[i] and
                                    bare[i]['refutation']=='table-declaration' and outcomes[i][0]!='00000', (i,bare[i]))
                        elif i in PARENT_REFUTED:
                            require(bare[i]['status']=='invalid' and bare[i]['diagnostic']['code']=='ddl.parent_table'
                                    and bare[i]['refutation']=='table-parent' and outcomes[i][0]!='00000', (i,bare[i]))
                        elif i == PLACEMENT:
                            placed(bare[i])
                            state, (heaps_after, _) = outcomes[i]
                            require(state == '00000' and len(heaps_after) == 1 and
                                    heaps_after[0]['columns'] == [] and
                                    heaps_after[0]['persistence'] == bare[i]['tableRegistration']['persistence'],
                                    (i, outcomes[i]))
                        elif i in ISOLATED:
                            generated(i, bare[i])
                            state, (heaps_after, _) = outcomes[i]
                            require(state == '00000' and len(heaps_after) == 1 and
                                    heaps_after[0]['columns'] == [] and
                                    heaps_after[0]['persistence'] == bare[i]['isolatedHeap']['persistence'],
                                    (i, outcomes[i]))
                        elif i in lookup.TABLES:
                            require(lookup.reviewed(i,bare[i])['status']=='unsupported' and
                                    (bare[i]['definitionLookup']['sqlstate'] or '00000')==outcomes[i][0], (i,bare[i]))
                        elif i in destinations_check.DESTINATIONS:
                            require(destinations_check.original(i,bare[i])['status']=='unsupported',i)
                        elif 'tableDeclarationAction' in bare[i]:
                            from check_table_declaration_actions_cli import legacy_control
                            assert legacy_control(bare[i])['status'] == 'unsupported'
                        elif key=='drop':
                            compare(bare[i],outcomes[i],(i,sql),key,EMPTY)
                        else:
                            require(bare[i]['status']=='unsupported',(i,bare[i]['status']))
    print(f'PASS: {len(pairs)} PostgreSQL 16.15 table production pairs, three supplied snapshots, '
          f'fresh, namespace-only, both spellings, checked controls and open metadata guards. {counts}')


if __name__=='__main__':
    main()
