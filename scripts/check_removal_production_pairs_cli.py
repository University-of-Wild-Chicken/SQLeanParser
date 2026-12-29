#!/usr/bin/env python3
"""Pinned DROP productions on an isolated PostgreSQL 16.15 rollback cluster."""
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
from check_closed_drop_cli import GENERATED as CLOSED_RELATIONS, lookup as closed_drop, qualified
from check_object_removal_effects_cli import inspect as inspect_object_effect
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import ROLES, catalog_row
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_routine_drop_catalog_cli import addr, covers, edge_key, key, observe_sql, surviving_sql
from object_drop_fixture import ATTACHED, CATALOGS

RANGES = {
    'objectDropState': [(344,353),(2870,2870),(2872,2882),(2885,2885),(2887,2897),
                        (2900,2947),(2955,2958),(2967,2977),(16162,16162)],
    'routineDropState': [(122,122),(376,380),(3537,3540),(3542,3545),(3547,3547),
                         (3549,3552),(3555,3578),(4075,4091)],
    'operatorObjectState': [(121,121),(375,375),(3768,3779),(3781,3782),(4092,4096),(4108,4130)],
}
REVIEWED = '9ff4b81c54ce1ac124e0dcf87b6b3f3030bea6cff022522d3d0d836aaf7e6db6'
SETUPS = {
    'absent': '',
    'present': """
      CREATE SCHEMA witness_1;
      CREATE TABLE public.witness_1(a int,b int);
      CREATE TABLE witness_1.witness_1(a int);
      CREATE POLICY witness_1 ON public.witness_1 USING(true);
      CREATE RULE witness_1 AS ON DELETE TO public.witness_1 DO INSTEAD NOTHING;
      CREATE FUNCTION public.ignore_update() RETURNS trigger LANGUAGE plpgsql AS $$BEGIN RETURN NEW; END$$;
      CREATE TRIGGER witness_1 BEFORE UPDATE ON public.witness_1 FOR EACH ROW EXECUTE FUNCTION public.ignore_update();
      CREATE FUNCTION public.witness_1(int) RETURNS int RETURN $1;
      CREATE FUNCTION public.witness_1(int,int) RETURNS int RETURN $1;
      CREATE PROCEDURE public."authorization"() LANGUAGE SQL AS 'SELECT 1';
      CREATE COLLATION public.witness_1 FROM "C";
      CREATE STATISTICS public.witness_1 ON a,b FROM public.witness_1;
      CREATE TEXT SEARCH DICTIONARY public.witness_1 (TEMPLATE=pg_catalog.simple);
      CREATE TEXT SEARCH CONFIGURATION public.witness_1 (COPY=pg_catalog.simple);
      CREATE OPERATOR public.~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq);
      CREATE AGGREGATE public.witness_1(*) (SFUNC=int8inc,STYPE=bigint,INITCOND='0');
    """,
    'overloaded': """
      CREATE SCHEMA witness_1;
      CREATE SEQUENCE public.witness_1;
      CREATE FUNCTION public."authorization"() RETURNS int RETURN 0;
      CREATE FUNCTION public.needs_auth() RETURNS int RETURN public."authorization"();
      CREATE AGGREGATE public.witness_1(int) (SFUNC=int4pl,STYPE=int,INITCOND='0');
      CREATE AGGREGATE public.witness_1(*) (SFUNC=int8inc,STYPE=bigint,INITCOND='0');
      CREATE OPERATOR public.~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq);
      CREATE VIEW public.uses_op AS SELECT 1 OPERATOR(public.~) 2 AS result;
    """,
}
RESULTS = {
    'absent':'a50f63c437b9520fa383490a08592559c63d59b0f450e6029d54b5223b9f2687',
    'present':'a3fd5debd77aafd370797519195068a05cec02517ede8bcfa1a227b02d42f6cc',
    'overloaded':'4bf93655aa04df36a668b18ef7c7fe8f17458ff7ab580ef525b47ab9980d3c0e',
}
# Close all overloads for keyword identities as well as user-defined routines.
FUNCTIONS = """authorization witness_1 binary collation concurrently cross current_schema freeze
full ilike inner is isnull join left like natural notnull outer overlaps right similar tablesample
verbose abort between needs_auth missing""".split()
NAMES = ['witness_1','missing']
SCHEMAS = NAMES + ['pg_catalog','public']
TYPES = ['int4','_int4','missing','numeric']
ACTORS = ROLES.replace('ACTOR','current_user') + " WHERE rolname IN (current_user,'pg_database_owner')"


def scalar(db,sql):
    row, = db.execute(sql).fetchone()
    return row


def read_graph(db):
    # Complete lookup keys are separate from closed dependency addresses.
    queries,closed = [],[]
    def include(cat,field,owner,ns,values=NAMES,**extra):
        closed.extend([cat,v] for v in values)
        names = ','.join(repr(v) for v in values)
        q = catalog_row(cat,field,owner or 'unused',f'{field} IN ({names})',ns=ns,**extra)
        queries.append(q if owner else q.replace('pg_get_userbyid(o.unused)','session_user'))
    include('pg_namespace','nspname','nspowner',None,SCHEMAS)
    include('pg_extension','extname','extowner',None)
    include('pg_class','relname','relowner','relnamespace',kind='relkind')
    include('pg_proc','proname','proowner','pronamespace',FUNCTIONS,kind='prokind',args='proargtypes::oid[]')
    include('pg_type','typname','typowner','typnamespace',TYPES+['int8','bool'],kind='typtype',array_oid='nullif(typarray,0)',
            implicit="typsubscript='array_subscript_handler'::regproc")
    for cat,field,owner,ns in CATALOGS:
        include(cat,field,owner,ns,kind='collprovider' if cat=='pg_collation' else "''")
    objects = scalar(db,"SELECT json_agg(obj) FROM ("+" UNION ALL ".join(queries)+") q")
    proc = [o['oid'] for o in objects if o['catalog']=='pg_proc']
    sigs = db.execute("SELECT oid::bigint, coalesce(proallargtypes,proargtypes::oid[])::bigint[] "
                      "FROM pg_proc WHERE oid=ANY(%s::oid[])",(proc,)).fetchall()
    rels = [o['oid'] for o in objects if o['catalog']=='pg_class']
    columns = db.execute("""SELECT attrelid::bigint,attnum,attname,atttypid::bigint
        FROM pg_attribute WHERE attrelid=ANY(%s::oid[]) AND attnum>0 AND NOT attisdropped""",(rels,)).fetchall()
    members = []
    for cat,field,parent in ATTACHED:
        closed.extend([cat,n] for n in NAMES)
        for oid,rel,name in db.execute(f"SELECT oid,{parent},{field} FROM {cat} WHERE {parent}=ANY(%s::oid[])",(rels,)):
            members.append(dict(catalog=cat,oid=oid,subId=0,parentCatalog='pg_class',parent=rel,name=name,
                                inheritedCount=0,inheritable=False,index=None))
    authorities = scalar(db,"""SELECT json_build_object('database',current_database(),'actor',current_user,
        'sessionUser',session_user,'roles',("""+ACTORS+"""),'searchPath',current_schemas(true),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')))""")
    require(authorities['searchPath']==['pg_catalog','public'] and any(r['superuser'] and r['name']==authorities['actor'] for r in authorities['roles'])
            and scalar(db,'SELECT pg_my_temp_schema()=0'),'wrong namespace assumptions')
    names = dict(owners=dict(authorities,objects=objects,closedNames=closed),members=members,relations=[],
                 signatures=[dict(oid=oid,allArgs=args) for oid,args in sigs])
    edges = [((a,b,c),(x,y,z),k) for a,b,c,x,y,z,k in db.execute("""
        SELECT classid::regclass::text,objid,objsubid,refclassid::regclass::text,refobjid,refobjsubid,deptype
        FROM pg_depend""")]
    known = {(o['catalog'],o['oid'],0) for o in objects}
    component = known - {('pg_namespace',o['oid'],0) for o in objects if
                         o['catalog']=='pg_namespace' and o['name'] in ('pg_catalog','public')}
    component.update(key(m) for m in members)
    while True:
        seen = component | {d for d,r,_ in edges if covers(component,r)} | {
            r for d,r,t in edges if covers(component,d) and t in ('i','e')}
        if seen==component:
            break
        component = seen
    incident = [(d,r,t) for d,r,t in edges if covers(component,d) or covers(component,r)]
    nodes = known | {('pg_class',oid,n) for oid,n,_,_ in columns}
    additional = ({v for d,r,t in incident for v in [d,r]} | component)-nodes
    graph = dict(names=names,temporarySchema=None,additional=[addr(*v) for v in sorted(additional)],
                 columns=[dict(relation=oid,number=n,name=name,typeOid=t) for oid,n,name,t in columns],
                 dependencies=[dict(dependent=addr(*d),referenced=addr(*r),kind=t) for d,r,t in incident],
                 closed=[addr(*v) for v in sorted(component)],pinned=[addr(*v) for v in sorted(component) if v[1]<12000])
    encodings = db.execute("SELECT oid::bigint,collencoding FROM pg_collation WHERE collname=ANY(%s)",(NAMES,)).fetchall()
    state = dict(graph=graph,closedNames=closed,inTransactionBlock=True,
                 databaseEncoding=scalar(db,"SELECT pg_char_to_encoding(current_setting('server_encoding'))"),
                 collationEncodings=[list(pair) for pair in encodings])
    subset = surviving_sql(nodes|additional)
    obs = (observe_sql(subset,graph["dependencies"]) if incident else
           f"SELECT json_build_object('nodes',({subset}),'edges','[]'::json)")
    raw = scalar(db,obs)
    require(set(map(tuple,raw['nodes']))==nodes|additional and
            set(map(tuple,raw['edges']))==set(map(edge_key,graph['dependencies'])),'unobserved dependency')
    return state,obs,raw


def read_operator(db):
    state = scalar(db,"""SELECT json_build_object('superuser',rolsuper,'searchPath',current_schemas(true),
        'identityScope',json_build_object('database',current_database(),'anchors','[]'::json),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY 1))
        FROM pg_roles WHERE rolname=current_user""")
    state.update(closedTypes=TYPES,closedFunctions=NAMES,casts=[],transforms=[],languages=[])
    state['types'] = scalar(db,"""SELECT json_agg(json_build_object('oid',t.oid::bigint,'schema',nspname,
        'name',typname,'kind',typtype,'owned',pg_has_role(typowner,'USAGE'),'usage',has_type_privilege(t.oid,'USAGE'),
        'defined',typisdefined,'pinned',t.oid<12000,'arrayOid',nullif(typarray,0)::bigint,
        'isArray',typsubscript='array_subscript_handler'::regproc AND typelem<>0,
        'length',typlen,'byValue',typbyval,'alignment',typalign) ORDER BY t.oid)
        FROM pg_type t JOIN pg_namespace n ON n.oid=typnamespace WHERE typname IN ('int4','_int4','missing','numeric')""")
    state['functions'] = scalar(db,"""SELECT coalesce(json_agg(json_build_object('oid',p.oid::bigint,
        'schema',nspname,'name',proname,'args',ARRAY(SELECT a::bigint FROM unnest(proargtypes) a),
        'result',prorettype::bigint,'kind',prokind,'setResult',proretset,'volatility',provolatile,
        'owned',pg_has_role(proowner,'USAGE'),'executable',has_function_privilege(p.oid,'EXECUTE'),
        'pinned',p.oid<12000) ORDER BY p.oid),'[]') FROM pg_proc p JOIN pg_namespace n ON n.oid=pronamespace
        WHERE proname IN ('witness_1','missing')""")
    def deps(cat,oid):
        return f"""'dependents',EXISTS(SELECT FROM pg_depend d WHERE d.refclassid='{cat}'::regclass AND d.refobjid={oid}),
          'protectedObject',({oid}<12000 OR EXISTS(SELECT FROM pg_depend d WHERE d.classid='{cat}'::regclass
           AND d.objid={oid} AND d.deptype='e'))"""
    operators = scalar(db,f"""SELECT json_agg(json_build_object('oid',o.oid::bigint,'schema',nspname,
        'name',oprname,'left',oprleft::bigint,'right',oprright::bigint,'result',oprresult::bigint,
        'implementation',oprcode::oid::bigint,'commutator',oprcom::bigint,'negator',oprnegate::bigint,
        'restriction',oprrest::oid::bigint,'joinEstimator',oprjoin::oid::bigint,'canHash',oprcanhash,
        'canMerge',oprcanmerge,'owned',pg_has_role(oprowner,'USAGE'),{deps('pg_operator','o.oid')}) ORDER BY o.oid)
        FROM pg_operator o JOIN pg_namespace n ON n.oid=oprnamespace WHERE oprname IN ('~','!~')""")
    aggregates = scalar(db,f"""SELECT coalesce(json_agg(json_build_object('oid',p.oid::bigint,'kind',a.aggkind,
        'directCount',a.aggnumdirectargs,{deps('pg_proc','p.oid')}) ORDER BY p.oid),'[]')
        FROM pg_aggregate a JOIN pg_proc p ON p.oid=a.aggfnoid WHERE proname IN ('witness_1','missing')""")
    # usableSchemas alone cannot distinguish a missing schema from denied USAGE.
    schemas = scalar(db,"SELECT ARRAY(SELECT nspname FROM pg_namespace ORDER BY nspname)")
    owned = scalar(db,"""SELECT ARRAY(SELECT nspname FROM pg_namespace
                                     WHERE pg_has_role(nspowner,'USAGE') ORDER BY nspname)""")
    return dict(catalog=state,closedOperators=['~','!~'],ownedSchemas=owned,
                operators=operators,aggregates=aggregates,schemas=schemas)


def observe(db,query,sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            return '00000',read_operator(db) if query is None else scalar(db,query)
    except psycopg.Error as error:
        return error.sqlstate,None


CONTROLS = {
    'objectDropState': [
        'DROP TYPE int, missing',
        'DROP INDEX CONCURRENTLY IF EXISTS missing CASCADE',
        'DROP TABLE public.witness_1, missing',
        'DROP TABLE IF EXISTS public.witness_1, missing',
        'DROP POLICY missing ON witness_1',
        'DROP TRIGGER IF EXISTS missing ON witness_1',
        'DROP TYPE pg_catalog.int4[]',
        'DROP SCHEMA witness_1 CASCADE',
    ],
    'routineDropState': [
        'DROP FUNCTION witness_1(missing)',
        'DROP FUNCTION IF EXISTS witness_1(missing)',
        'DROP FUNCTION witness_1(witness_1.a%TYPE)',
        'DROP ROUTINE witness_1(integer)',
        'DROP ROUTINE public."authorization"() CASCADE',
        'DROP FUNCTION left, missing',
        'DROP FUNCTION IF EXISTS public."authorization"()',
        'DROP PROCEDURE public."authorization"()',
        'DROP FUNCTION IF EXISTS public.witness_1(int), public.witness_1(int)',
        'DROP FUNCTION missing.witness_1(int)',
        'DROP FUNCTION IF EXISTS missing.witness_1(int)',
    ],
    'operatorObjectState': [
        'DROP OPERATOR IF EXISTS ~(missing,int)',
        'DROP OPERATOR IF EXISTS ~(missing,missing)',
        'DROP OPERATOR IF EXISTS ~(int,missing)',
        'DROP OPERATOR IF EXISTS ~(int,NONE)',
        'DROP OPERATOR IF EXISTS ~(missing,numeric(2000))',
        'DROP OPERATOR ~(numeric(2000),NONE)',
        'DROP OPERATOR ~(missing,NONE)',
        'DROP OPERATOR ~(int,missing)',
        'DROP OPERATOR ~(NONE,int), ~(int,int)',
        'DROP OPERATOR ~(NONE,int), ~(int,NONE)',
        'DROP OPERATOR ~(NONE,int) CASCADE',
        'DROP OPERATOR otherdb.public.~(int,NONE)',
        'DROP OPERATOR otherdb.public.~(missing,NONE)',
        'DROP OPERATOR IF EXISTS missing.~(int,NONE)',
        'DROP AGGREGATE IF EXISTS missing(int)',
        'DROP OPERATOR ~(int,int), ~(int,int)',
        'DROP OPERATOR IF EXISTS ~(missing,INT[])',
    ],
}
CONTROL_ROWS = [(k,q) for k,rows in CONTROLS.items() for q in rows]


def control_family(i):
    return CONTROL_ROWS[i-30000][0]
CONTROL_HASH = '42fbc202908b4157313577365a2cf97526c02bc615aa84693f24170f4ddc09fb'
CONTROL_RESULTS = {
    'absent':'61e359a00586cc631baeefd5aee02a2ec4c86cbe75903b983d813a71f6104b65',
    'present':'8f062a332684d84ff080d35e817cc9fbd4aa3131072e1846bb35860200c9829c',
    'overloaded':'637e64b984290933185d56313992005696a0c99423d1dfb0ce4729d893613550',
}
PROFILES = {
    'objectDropState':'sqlean-pg16-object-drop-catalog-v0.1',
    'routineDropState':'sqlean-pg16-routine-drop-catalog-v0.1',
    'operatorObjectState':'sqlean-pg16-operator-aggregate-ddl-v0.1',
}
DIAGNOSTICS = {'objectDropState':'object_drop.catalog','routineDropState':'routine_drop.catalog',
               'operatorObjectState':'operator_object.catalog'}
FAMILY = {i:k for k,ranges in RANGES.items() for a,b in ranges for i in range(a,b+1)}
FAMILY.update({30000+i:k for i,(k,_) in enumerate(CONTROL_ROWS)})


def schema_for(state,operators):
    common = deepcopy(state)
    require(common.pop('closedNames')==common['graph']['names']['owners']['closedNames'],'duplicate closure changed')
    shared = {'tables':[],'removalState':common}
    return dict(objectDropState=shared,routineDropState=shared,
                operatorObjectState={'tables':[],'operatorObjectState':operators})


def omitted(contexts):
    for i,cat,n in [
        (347,'pg_class','witness_1'),(346,'pg_policy','witness_1'),(348,'pg_type','int4'),
        (350,'pg_namespace','pg_catalog'),(2922,'pg_namespace','witness_1'),
        (3537,'pg_proc','witness_1'),(3537,'pg_type','int4'),(30009,'pg_type','missing'),
        (30010,'pg_class','witness_1'),(30018,'pg_namespace','missing'),(376,'pg_proc','authorization')
    ]:
        ctx = deepcopy(contexts[FAMILY[i]])
        ctx['removalState']['graph']['names']['owners']['closedNames'].remove([cat,n])
        yield i,ctx
    for i,k in [(352,'inTransactionBlock'),(2875,'collationEncodings')]:
        ctx = deepcopy(contexts[FAMILY[i]])
        ctx['removalState'].pop(k)
        yield i,ctx
    yield 3537,without_routine_dependencies(contexts)
    for i,k in [(30019,'closedTypes'),(4125,'closedTypes'),(121,'closedFunctions'),(4119,'closedOperators')]:
        ctx = deepcopy(contexts[FAMILY[i]])
        state = ctx['operatorObjectState']
        (state if k=='closedOperators' else state['catalog'])[k] = []
        yield i,ctx
    ctx = deepcopy(contexts['operatorObjectState'])
    ctx['operatorObjectState'].pop('schemas')
    yield 30032,ctx


def without_routine_dependencies(contexts):
    ctx = deepcopy(contexts['routineDropState'])
    graph = ctx['removalState']['graph']
    graph['closed'] = [a for a in graph['closed'] if a['catalog']!='pg_proc']
    return ctx


def inconsistent(contexts):
    for i,key in [(344,'objectDropState'),(3537,'routineDropState')]:
        ctx = deepcopy(contexts[key])
        ctx[key] = {}
        yield i,ctx
    ctx = deepcopy(contexts['routineDropState'])
    ctx['removalState']['graph']['pinned'] = []
    yield 3559,ctx


def compare(model,expected,before,initial,case,checked=False):
    _,i,q = case
    group = FAMILY[i]
    code,result = expected
    require(model['profile']==PROFILES[group] and
            model['assurance']==('executable' if checked else 'declarative'),case)
    if code!='00000':
        require(model['status']==('rejected' if checked else 'invalid') and
                model['diagnostic']['code']=='postgresql.'+code and
                not any(k.startswith('output') for k in model),
                (case,code,model['status'],model.get('diagnostic')))
        return
    require(model['status']==('checked' if checked else 'valid') and model['outputColumns']==[] and
            model['evidence']==('checker-acceptance' if checked else 'declarative-derivation')
            and model['externalConditions'],case)
    if group=='operatorObjectState':
        require(model['outputOperatorObjectState']==result,('links and signatures',case))
        return
    after = set(map(tuple,result['nodes']))
    removed = set(map(key,model['removedAddresses']))
    nodes = set(map(tuple,initial['nodes']))
    require(removed<=nodes and nodes-after=={a for a in nodes if covers(removed,a)},('removed',case))
    if group=='objectDropState':
        obj = model['outputObjectDropState']
        require(obj['closedNames']==before['graph']['names']['owners']['closedNames'] and
                obj['inTransactionBlock']==before['inTransactionBlock'] and
                obj['databaseEncoding']==before['databaseEncoding'] and
                obj['collationEncodings']==[x for x in before['collationEncodings'] if
                    ('pg_collation',x[0],0) in after],('scope',case))
        out = obj['graph']
        selected = set(key(a) for a in model['resolvedObjectAddresses'] if a is not None)
    else:
        out = model['outputRoutineDropState']
        selected = {('pg_proc',n,0) for n in model['resolvedRoutineOids'] if n is not None}
    require(selected<=removed and bool(selected)==bool(removed),('roots',case))
    old = before['graph']
    require(set(map(edge_key,out['dependencies']))==set(map(tuple,result['edges'])),('dependencies',case))
    for field in ['additional','pinned','closed']:
        require(out[field]==[a for a in old[field] if key(a) in after],(field,case))
    require(out['columns']==[c for c in old['columns'] if ('pg_class',c['relation'],c['number']) in after],
            ('columns',case))
    owners = old['names']['owners']
    live = out['names']['owners']
    require(live['objects']==[o for o in owners['objects'] if (o['catalog'],o['oid'],0) in after]
            and live['closedNames']==owners['closedNames'],('objects',case))
    require(out['names']['signatures']==[r for r in old['names']['signatures'] if ('pg_proc',r['oid'],0) in after]
            and out['names']['members']==[m for m in old['names']['members'] if key(m) in after],
            ('signatures or attached objects',case))
    schemas = {o['name'] for o in owners['objects'] if o['catalog']=='pg_namespace' and
               ('pg_namespace',o['oid'],0) in removed}
    for field in ['searchPath','usableSchemas']:
        require(live[field]==[n for n in owners[field] if n not in schemas],(field,case))
    require(live['roles']==[dict(r,createSchemas=[n for n in r['createSchemas'] if n not in schemas])
                            for r in owners['roles']],('namespace authority',case))


CONCURRENT_CONFLICT = {2942,2943,2945,2946}
ARRAY_ROOT = {2968,2969,2970,2971}


# Ordinary application objects with a live and a denied deletion witness.
# The repeated names in 2907, 2917 and 16162 must retain their positions.
OBJECT_EFFECTS = {344,345,*range(2875,2882),*range(2890,2897),*range(2900,2920),2955,16162}


def conditional(i, item):
    if i in OBJECT_EFFECTS:
        inspect_object_effect(item)
    elif i == 2927:
        qualified(item['static'], [['witness_1', 'witness_1']])
    else:
        return False
    return True


def removal_requirements(binary,path,i,s,c,item):
    model = item['static']
    plan = model['staticContract']
    if conditional(i, item):
        require(plan['kind']=='object-drop-prerequisites' and plan['stage']=='catalog-check' and
                plan['obligations']==[{'field':'objectDropState','type':'ObjectDropContract.State'}] and
                plan['status']=='unsupported' and plan['targetCount']==s.count(',')+1 and
                plan['ifExists']==('IF EXISTS' in s) and plan['cascade']==('CASCADE' in s) and
                not plan['requiresTopLevel'] and plan['conditions'], (i,s,model))
        if i in {344, 2907, 2917, 2927, 16162}:
            for text in (s,c):
                checked_report(binary,path,text,model)
        return
    if i in CLOSED_RELATIONS:
        closed_drop(model, 'IF EXISTS' in s)
        require(plan['targetCount']==s.count(',')+1 and plan['catalog'].startswith('pg_') and
                plan['cascade']==('CASCADE' in s) and plan['requiresTopLevel']==('CONCURRENTLY' in s),
                (i,s,model))
        if i == 352:
            for text in (s,c):
                checked_report(binary,path,text,model)
        return
    blocked = i in CONCURRENT_CONFLICT or i in ARRAY_ROOT
    from check_object_visibility_cli import GENERATED, restore
    if i in GENERATED:
        model = restore(model, '42809' if s.startswith('DROP DOMAIN ') else '2BP01')
    require(plan['kind']=='object-drop-prerequisites' and plan['stage']=='catalog-check' and
            plan['resolution']==('concurrent-mode' if i in CONCURRENT_CONFLICT else
                                 'array-ownership' if i in ARRAY_ROOT else 'lookup') and
            plan['conditions'] and plan['obligations']==[{'field':'objectDropState','type':'ObjectDropContract.State'}]
            and plan['status']==model['status']==('invalid' if blocked else 'unsupported')
            and plan['catalog'].startswith('pg_') and plan['targetCount']==s.count(',')+1
            and plan['ifExists']==('IF EXISTS' in s) and plan['cascade']==('CASCADE' in s)
            and plan['requiresTopLevel']==('CONCURRENTLY' in s)
            and model['diagnostic']['code']==('object_drop.impossible' if blocked else 'object_drop.catalog')
            and model.get('refutation')==('object-removal' if blocked else None)
            and model['evidence']=='none' and 'outputObjectDropState' not in model, (i,s,model))
    if i in {344,348,2942,2943,2946,2968,2971,2977}:
        for text in (s,c):
            checked_report(binary,path,text,item['static'])


# Put public before pg_catalog so a user-defined prefix operator can be
# selected even if a pinned unary operator shares its argument type.
REMOVABLE = """
    SET LOCAL search_path=public,pg_catalog;
    CREATE FUNCTION public.acc3(int,int,int) RETURNS int LANGUAGE SQL AS 'SELECT $1';
    CREATE FUNCTION public.acc4(int,int,int,int) RETURNS int LANGUAGE SQL AS 'SELECT $1';
    CREATE AGGREGATE public.witness_1(*) (SFUNC=int8inc,STYPE=bigint,INITCOND='0');
    CREATE AGGREGATE public.witness_1(int) (SFUNC=int4pl,STYPE=int);
    CREATE AGGREGATE public.witness_1(int,int) (SFUNC=acc3,STYPE=int);
    CREATE AGGREGATE public.witness_1(int,int,int) (SFUNC=acc4,STYPE=int);
    CREATE FUNCTION public.binary_left(int[],int) RETURNS bool LANGUAGE SQL AS 'SELECT true';
    CREATE FUNCTION public.binary_right(int,int[]) RETURNS bool LANGUAGE SQL AS 'SELECT true';
    CREATE FUNCTION public.unary_array(int[]) RETURNS bool LANGUAGE SQL AS 'SELECT true';
    CREATE OPERATOR public.~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq);
    CREATE OPERATOR public.~ (LEFTARG=int[],RIGHTARG=int,FUNCTION=binary_left);
    CREATE OPERATOR public.~ (LEFTARG=int,RIGHTARG=int[],FUNCTION=binary_right);
    CREATE OPERATOR public.~ (RIGHTARG=int[],FUNCTION=unary_array);
    CREATE OPERATOR public.~ (RIGHTARG=int,FUNCTION=int4abs);
"""
WRONG_KIND = "CREATE FUNCTION public.witness_1() RETURNS int LANGUAGE SQL AS 'SELECT 1'"


POSTFIX = set(range(4125,4131))


def operator_prerequisites(binary,path,i,s,c,report):
    import check_operator_transitions_cli as transitions
    # Check the projected result and the original lookup obligations independently.
    model = report
    if i == 4094:
        from check_role_routine_lookup_cli import restore
        require(model["roleRoutineLookup"]["skipped"] == 2, model)
        model = restore(model, "00000")
    if i in transitions.GENERATED:
        success = i in {121, 375, 4092, 4093, 4095, 4096, 4108} or 3768 <= i <= 3772
        state = None if success else '2BP01' if i in {4119, 4120} else '42883'
        step = report['operatorTransition']
        require(report['externalConditions'] and step['sqlstate'] == state
                and report['status'] == ('valid' if success else 'invalid')
                and report.get('diagnostic', {}).get('code') == (None if success else 'postgresql.' + state)
                and (step['before'] == step['after']) == (not success or 'IF EXISTS' in s),
                ('conditional operator or aggregate drop', i, report))
        model = transitions.previous(report)
    blocked = i in POSTFIX
    plan = model['staticContract']
    operator = s.startswith('DROP OPERATOR')
    require(plan['kind']=='operator-drop-prerequisites' and plan['stage']=='catalog-check'
            and plan['resolution']==('postfix' if blocked else 'lookup') and plan['conditions']
            and plan['status']==model['status']==('invalid' if blocked else 'unsupported')
            and plan['catalog']==('pg_operator' if operator else 'pg_proc')
            and plan['ifExists']==('IF EXISTS' in s) and plan['cascade']==('CASCADE' in s)
            and plan['obligations']==[{'field':'operatorObjectState','type':'OperatorObjectContract.State'}]
            and model['diagnostic']['code']==('operator_object.postfix' if blocked else 'operator_object.catalog')
            and model.get('refutation')==('postfix-operator' if blocked else None)
            and model['evidence']=='none' and 'outputOperatorObjectState' not in model, (i,s,model))
    if operator:
        require(plan['targets']==[dict(path=['~'],left='( NONE' not in s,right=not blocked)], (i,s,plan))
    else:
        require(len(plan['targets'])==s.count('witness_1 (') and
                all(row['path']==['witness_1'] for row in plan['targets']), (i,s,plan))
    if blocked or i in {121,375,3775,3782,4094,4120}:
        for text in (s,c):
            checked_report(binary,path,text,report)


def alternate_signatures(db,binary,path,pairs,observed):
    selected = [row for row in pairs if row[0]<30000 and FAMILY[row[0]]=='operatorObjectState']
    require(len(selected)==44,'changed DROP identities')
    for label,setup in [('removable',REMOVABLE),('wrong-kind',WRONG_KIND)]:
        with db.transaction(force_rollback=True):
            db.execute(setup)
            env = dict(tables=[],operatorObjectState=read_operator(db))
            actual = {}
            for i,s,c in selected:
                actual[i] = observe(db,None,s)
                require(actual[i]==observe(db,None,c), ('alternate identity rendering',label,i))
                observed[i].add(actual[i][0]=='00000')
                if label=='removable':
                    require(actual[i][0]==('42601' if i in POSTFIX else '00000'),(i,s,actual[i][0]))
            replay(binary,path,label,selected,{'operatorObjectState':env},actual,None)
    for i,s,c in selected:
        require(observed[i]==({False} if i in POSTFIX else {False,True}), (i,s,observed[i]))


def qualified_postfix(db,binary,path,pairs):
    # LookupOperName checks the namespace before IF EXISTS skips a postfix
    # signature. The first two worlds have identical partial inventories.
    pair, = [row for row in pairs if row[0]==30032]
    i,s,c = pair
    require(s=='DROP OPERATOR IF EXISTS missing.~(int,NONE)', 'qualified operator control drift')
    with db.transaction(force_rollback=True):
        db.execute('CREATE ROLE namespace_reader NOLOGIN')
        partial = None
        for label,setup,code in [('absent','', '00000'),
                                 ('denied','CREATE SCHEMA missing','42501'),
                                 ('usable','GRANT USAGE ON SCHEMA missing TO namespace_reader','00000')]:
            if setup:
                db.execute(setup)
            db.execute('SET LOCAL ROLE namespace_reader')
            state = read_operator(db)
            require(('missing' in state['schemas']) == (label!='absent') and
                    ('missing' in state['catalog']['usableSchemas']) == (label=='usable'), label)
            expected = code,state if code=='00000' else None
            require(observe(db,None,s)==observe(db,None,c)==expected, ('schema lookup',label))
            env = dict(tables=[],operatorObjectState=state)
            replay(binary,path,label,[pair],{'operatorObjectState':env},{i:expected},None)
            if label!='usable':
                incomplete = deepcopy(env)
                incomplete['operatorObjectState'].pop('schemas')
                if partial is None:
                    partial = incomplete
                else:
                    require(partial==incomplete, 'partial inventories distinguish namespace presence')
                    for text,row in zip((s,c),typed(binary,path,[s,c],partial),strict=True):
                        model = row['static']
                        checked_report(binary,path,text,model)
                        require(model['status']=='unsupported' and model['diagnostic']['code']=='operator_object.feature'
                                and 'outputOperatorObjectState' not in model, ('open namespace',text))
            db.execute('RESET ROLE')


def reviewed(binary,path):
    catalog = probes()+probes(True)
    ids = [i for i in FAMILY if i<30000]
    require(len(ids)==202 and all(catalog[i]['mode']=='default' for i in ids),ids)
    sources = [(i,catalog[i]['sql']) for i in ids]+[(30000+i,q) for i,(_,q) in enumerate(CONTROL_ROWS)]
    bare = {'tables':[]}
    left = typed(binary,path,[s for _,s in sources],bare)
    pairs = [(i,s,a['canonical']) for (i,s),a in zip(sources,left,strict=True)]
    require(digest(pairs[:202])==REVIEWED and digest(pairs[202:])==CONTROL_HASH,
            ('unreviewed DROP commands',digest(pairs[:202]),digest(pairs[202:])))
    right = typed(binary,path,[c for _,_,c in pairs],bare)
    for (i,s,c),a,b in zip(pairs,left,right,strict=True):
        require(a['ast']==b['ast'] and a['canonical']==c==b['canonical'] and a['static']==b['static'],
                ('bare rendering',s,c))
        if i<30000:
            m = a['static']
            if FAMILY[i]=='operatorObjectState':
                operator_prerequisites(binary,path,i,s,c,m)
                continue
            if FAMILY[i]=='objectDropState':
                removal_requirements(binary,path,i,s,c,a)
                continue
            if FAMILY[i] == 'routineDropState':
                from check_routine_drop_actions_cli import generated
                m = generated(i, a)
            require(m['status']=='unsupported' and m['diagnostic']['code']==DIAGNOSTICS[FAMILY[i]],
                    ('incomplete scope',i,s,m))
    return pairs


def check_guards(binary,path,contexts,texts,actual):
    # The user routine in 3537 requires a closed dependency component.
    # The built-in in 3559 is protected by its identity before traversal.
    partial = without_routine_dependencies(contexts)
    require(actual[3559][0]=='2BP01' and actual[3537][0]=='00000', 'routine protection controls')
    rows = typed(binary,path,texts[3559],partial)
    for q,row in zip(texts[3559],rows,strict=True):
        model = row['static']
        checked_report(binary,path,q,model)
        require(model['status']=='invalid' and model['diagnostic']['code']=='postgresql.2BP01'
                and not any(k.startswith('output') for k in model), ('protected routine',q,model))
    for gen,status in [(omitted,'unsupported'),(inconsistent,'invalid')]:
        for i,ctx in gen(contexts):
            rows = typed(binary,path,texts[i],ctx)
            for q,row in zip(texts[i],rows,strict=True):
                model = row['static']
                checked_report(binary,path,q,model)
                require(model['status']==status and not any(k.startswith('output') for k in model),
                        ('partial inventory',i,q,model.get('diagnostic')))
                if status=='invalid':
                    require(model['diagnostic']['code']==DIAGNOSTICS[FAMILY[i]],('inventory',i))


def replay(binary,path,label,pairs,contexts,actual,initial):
    before = contexts['objectDropState']['removalState'] if 'objectDropState' in contexts else None
    for k,env in contexts.items():
        cases = [row for row in pairs if FAMILY[row[0]]==k]
        left = typed(binary,path,[s for _,s,_ in cases],env)
        right = typed(binary,path,[c for _,_,c in cases],env)
        def check_one(entry):
            (i,s,c),a,b = entry
            require(a['ast']==b['ast'] and a['canonical']==c==b['canonical'] and a['static']==b['static'],
                    ('rendering',label,i))
            compare(a['static'],actual[i],before,initial,(label,i,s))
            for q in (s,c):
                checked = checked_report(binary,path,q,a['static'])
                compare(checked,actual[i],before,initial,(label,i,q),True)
        with ThreadPoolExecutor(max_workers=2) as workers:
            list(workers.map(check_one,zip(cases,left,right,strict=True)))
        require(path.read_bytes()==json.dumps(env).encode(),('changed snapshot',label,k))


def advance(ctx,m):
    new = deepcopy(ctx)
    next_state = new['removalState']
    if m['status']=='valid':
        if 'outputObjectDropState' in m:
            next_state.update(deepcopy(m['outputObjectDropState']))
            del next_state['closedNames']
        else:
            next_state['graph'] = m['outputRoutineDropState']
    return new


CHAIN = [30003,30010,3537,3537]


def sequence_observations(db,query,statements):
    # A deleted table breaks %TYPE. Dropping by concrete signature
    # then succeeds exactly once, using the graph output by the table drop.
    results = []
    with db.transaction(force_rollback=True):
        for q in statements:
            previous = scalar(db,query)
            result = observe(db,query,q)
            if result[0]=='00000':
                db.execute(q)
                require(scalar(db,query)==result[1],('successor replay',q))
            results.append((previous,result))
    require([r[0] for _,r in results]==['00000','42P01','00000','42883'],'sequence')
    return results


def sequence(binary,path,db,query,texts,initial):
    for side in [0,1]:
        sql = [texts[i][side] for i in CHAIN]
        results = sequence_observations(db,query,sql)
        ctx = initial
        environments,models = [],[]
        for i,q,(before,expected) in zip(CHAIN,sql,results,strict=True):
            row, = typed(binary,path,[q],ctx)
            model = row['static']
            compare(model,expected,ctx['removalState'],before,('sequence',i,q))
            checked_report(binary,path,q,model)
            models.append(model)
            environments.append(ctx)
            ctx = advance(ctx,model)
        script = typed(binary,path,sql,{'statementContexts':environments})
        require([r['static'] for r in script]==models,'explicit successor handoff')
        original = typed(binary,path,sql,initial)
        require(all(r['static']['status']=='valid' for r in original),'shared snapshot changed')


def top_level(db,binary,path,pairs):
    """Separate single-command execution from the transaction-block checks."""
    import psycopg
    selected = [row for row in pairs if row[0] in {352,353,*range(2942,2948)}]
    require(len(selected)==8 and db.autocommit and scalar(db,"SELECT to_regclass('witness_1') IS NULL"),
            'expected an empty private namespace')
    state,query,initial = read_graph(db)
    state['inTransactionBlock'] = False
    ctx = schema_for(state,read_operator(db))
    actual = {}
    for i,s,c in selected:
        expect = '0A000' if i in CONCURRENT_CONFLICT else '00000' if 'IF EXISTS' in s else '42704'
        for text in (s,c):
            try:
                db.execute(text)
                outcome = '00000',scalar(db,query)
            except psycopg.Error as e:
                outcome = e.sqlstate,None
            require(outcome[0]==expect and actual.setdefault(i,outcome)==outcome, (i,text,outcome[0],expect))
    replay(binary,path,'top-level',selected,{'objectDropState':ctx['objectDropState']},actual,initial)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    counts = {}
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'schema.json'
        pairs = reviewed(args.binary,path)
        with local_cluster(args.local_bin) as db:
            require(scalar(db,'SHOW allow_system_table_mods')=='off','unsafe cluster settings')
            top_level(db,args.binary,path,pairs)
            observed = {i:set() for i,s,c in pairs}
            for label,setup in SETUPS.items():
                with db.transaction(force_rollback=True):
                    if setup:
                        db.execute(setup)
                    state,query,initial = read_graph(db)
                    contexts = schema_for(state,read_operator(db))
                    actual = {}
                    for i,s,c in pairs:
                        q = None if FAMILY[i]=='operatorObjectState' else query
                        actual[i] = observe(db,q,s)
                        observed[i].add(actual[i][0]=='00000')
                        if i in CONCURRENT_CONFLICT or i in ARRAY_ROOT:
                            require(actual[i][0]==('25001' if i in CONCURRENT_CONFLICT else '2BP01'),
                                    ('DROP ordering',label,i,actual[i][0]))
                        require(actual[i]==observe(db,q,c),('native rendering',label,i))
                    require(digest([(i,r[0]) for i,r in actual.items() if i<30000])==RESULTS[label]
                            and digest([(i,r[0]) for i,r in actual.items() if i>=30000])==CONTROL_RESULTS[label],
                            ('native results',label))
                    counts[label] = dict(sorted(Counter(s for s,_ in actual.values()).items()))
                    replay(args.binary,path,label,pairs,contexts,actual,initial)
                    if label=='present':
                        texts = {i:(s,c) for i,s,c in pairs}
                        check_guards(args.binary,path,contexts,texts,actual)
                        sequence(args.binary,path,db,query,texts,contexts['objectDropState'])
            alternate_signatures(db,args.binary,path,pairs,observed)
            qualified_postfix(db,args.binary,path,pairs)
    print('PASS: 202 DROP productions and 36 controls across three PG16.15 catalogs, both spellings, '
          'declarative and checked, dependency and operator successors, 21 partial and three '
          'conflicting snapshots, explicit table-to-routine handoff, 88 alternate identity cases '
          'and three qualified operator namespace setups.',counts)


if __name__=='__main__':
    main()
