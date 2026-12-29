#!/usr/bin/env python3
"""Native PostgreSQL sequence DDL with inline inventories and independent physical counter reads."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_create_schema_cli import STATE
from check_default_privileges_cli import PROFILE as DEFAULT, TEMPLATES
from check_supplied_utility_cli import PROFILE as EARLY_PROFILE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_membership_cli import GRAPH, FREE
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_role_ddl_cli import FLAG_SQL
from check_sequence_ddl_cli import PROFILE


RANGES = [(34,34),(75,75),(223,223),(309,309),(2036,2042),(2044,2051),
          (2053,2053),(2055,2055),(2057,2058),(2060,2119)]
SETUPS = {
    'absent': '',
    'table': ("CREATE TABLE public.witness_1(witness_1 int); CREATE TEMP TABLE witness_1(witness_1 int); "
              "CREATE TYPE pg_temp.int8 AS ENUM ('shadow')"),
    'sequence': "CREATE SEQUENCE public.witness_1; SELECT nextval('witness_1')",
}
REVIEWED = '445158a1a1936e526b871b087aeb85a348d46bf9b4e26e45f8ff53aab67777af'
EXTRA = '6ae548b127cae0462c69d3439cc6f76d3947ca37941ea2485fab2a3f564356c4'
STATES = {
    'absent':'18bac9c9ee6ce7f3aa04d57f4cd479fe00d37ff9912d5d2350ab7754c8ba672f',
    'table':'b7997ecee162c41d78c4aa97a0a09d53af7b4d3adf25f9068d30530022e55229',
    'sequence':'a5343a2a95a0d8aa3a2cc8514ae013b375dcabcfe474fbeb6461aec7cc2991e0',
}
CONTROLS = [
    'ALTER SEQUENCE IF EXISTS witness_1 CACHE 0',
    'ALTER SEQUENCE IF EXISTS public.witness_1 INCREMENT 0',
    'ALTER SEQUENCE missing.witness_1 NO CYCLE',
    'ALTER SEQUENCE IF EXISTS missing.witness_1 NO CYCLE',
    'ALTER SEQUENCE witness_1 AS text',
    'ALTER SEQUENCE witness_1 OWNED BY NONE',
    'ALTER SEQUENCE witness_1 START 3 MAXVALUE 6 RESTART 3',
    'ALTER SEQUENCE witness_1 INCREMENT 0',
    'ALTER SEQUENCE witness_1 MAXVALUE 0',
    'ALTER SEQUENCE witness_1 CACHE 0',
    'CREATE SEQUENCE witness_1 INCREMENT 0',
    'CREATE SEQUENCE IF NOT EXISTS witness_1 INCREMENT 0',
    'CREATE SEQUENCE IF NOT EXISTS witness_1 CYCLE NO CYCLE',
    'CREATE SEQUENCE witness_1 CACHE 1.25',
    'CREATE TEMP SEQUENCE witness_1 CACHE -1.25',
    'CREATE UNLOGGED SEQUENCE witness_1 CACHE 1.25',
    'CREATE SEQUENCE witness_1 START 3 MAXVALUE 6 RESTART 3',
    'CREATE SEQUENCE witness_1 LOGGED',
    'CREATE SEQUENCE witness_1 SEQUENCE NAME witness_1',
    'CREATE SEQUENCE witness_1 AS BIT',
    'CREATE SEQUENCE witness_1 AS VARCHAR',
    'CREATE SEQUENCE witness_1 AS INTERVAL',
    'CREATE SEQUENCE witness_1 AS TIMESTAMP',
    'CREATE SEQUENCE witness_1 OWNED BY witness_1',
    'CREATE SEQUENCE missing.witness_1 CYCLE CYCLE',
    'CREATE SEQUENCE missing.witness_1 CACHE 1.25',
    'CREATE SEQUENCE witness_1 CACHE 9223372036854775808',
    'CREATE SEQUENCE witness_1 CACHE 0',
    'CREATE SEQUENCE witness_1 INCREMENT BY 0',
    'CREATE SEQUENCE witness_1 OWNED BY witness_1.witness_1',
    'CREATE SEQUENCE IF NOT EXISTS witness_1 CACHE 1.25',
    'CREATE TEMP SEQUENCE witness_1 START 120',
    'ALTER SEQUENCE IF EXISTS witness_1 CACHE 1.25',
    'ALTER SEQUENCE witness_1 AS pg_catalog.int4',
    'ALTER SEQUENCE witness_1 OWNED BY public.witness_1.witness_1',
    'ALTER SEQUENCE witness_1 OWNED BY public.anchor.ident',
    'ALTER SEQUENCE witness_1 OWNED BY public.anchor.absent',
    'ALTER SEQUENCE witness_1 AS smallint MINVALUE -2 MAXVALUE 4 START -2 RESTART',
    'ALTER SEQUENCE witness_1 CACHE 9223372036854775808',
    'ALTER SEQUENCE witness_1 AS public.absent',
    'CREATE SEQUENCE fresh AS SMALLINT START 2 RESTART 3 CACHE 6 CYCLE OWNED BY public.anchor.ident',
    'CREATE SEQUENCE fresh AS BIGINT INCREMENT -2',
    'CREATE TEMP SEQUENCE fresh INCREMENT -3 CACHE 5',
    'ALTER SEQUENCE IF EXISTS fresh OWNED BY missing',
    'CREATE SEQUENCE IF NOT EXISTS missing.witness_1 CYCLE CYCLE',
    'CREATE SEQUENCE IF NOT EXISTS missing.witness_1 CACHE 0',
    'CREATE SEQUENCE missing.witness_1',
    'ALTER SEQUENCE IF EXISTS missing.witness_1 CACHE 0',
    'ALTER SEQUENCE witness_1 AS VARCHAR',
    'ALTER SEQUENCE witness_1 START 123 RESTART',
    'ALTER SEQUENCE public.witness_1 AS text',
    'CREATE SEQUENCE fresh OWNED BY nobody',
    'CREATE SEQUENCE fresh OWNED BY nonexistent.x',
    'ALTER SEQUENCE IF EXISTS fresh OWNED BY public.anchor.missing',
    'CREATE TEMP SEQUENCE IF NOT EXISTS witness_1 AS text',
    'CREATE SEQUENCE fresh START 1.25 CACHE 0 CACHE 2',
    'CREATE SEQUENCE fresh CACHE 0 START 1.25',
    'CREATE SEQUENCE fresh START -1.25 LOGGED',
    'CREATE SEQUENCE fresh START 1.25 SEQUENCE NAME fresh',
    'CREATE SEQUENCE fresh INCREMENT 0 START 1.25',
    'CREATE SEQUENCE fresh INCREMENT 0 AS absent',
    'CREATE SEQUENCE fresh CACHE 9223372036854775808 AS absent',
    'CREATE SEQUENCE fresh CACHE 0x8000_0000',
    'CREATE SEQUENCE fresh CACHE 1_000_000_000_000',
    'CREATE SEQUENCE fresh CACHE 18446744073709551616.0',
    'CREATE SEQUENCE fresh CACHE 9223372036854775808.0',
    'CREATE SEQUENCE fresh CACHE -9223372036854775809.0',
    'CREATE SEQUENCE fresh CACHE 1e100000',
    'CREATE SEQUENCE fresh AS VARCHAR CACHE 1.25',
    'CREATE SEQUENCE fresh CACHE 1.25 AS VARCHAR',
    'CREATE SEQUENCE fresh OWNED BY missing.x.y',
    'CREATE SEQUENCE fresh AS missing.abc',
    'CREATE SEQUENCE fresh OWNED BY nonexistent.x OWNED BY bad',
    'ALTER SEQUENCE witness_1 AS missing.abc',
    'ALTER SEQUENCE witness_1 CACHE 1.25 AS VARCHAR',
    'ALTER SEQUENCE witness_1 OWNED BY missing.x.y',
    'CREATE SEQUENCE fresh AS SMALLINT MAXVALUE 40000 CACHE 1.25',
    'CREATE SEQUENCE fresh RESTART 0 CACHE 1.25',
    'CREATE SEQUENCE fresh CACHE 1.25 LOGGED CYCLE CYCLE',
    'CREATE SEQUENCE fresh CACHE 1.25 CYCLE CYCLE LOGGED',
    'CREATE SEQUENCE fresh START 1.25 INCREMENT 9223372036854775808',
    'CREATE UNLOGGED SEQUENCE fresh CACHE 0',
    'CREATE TEMP SEQUENCE fresh MINVALUE 1 MAXVALUE 1',
    'CREATE SEQUENCE fresh CACHE 1.25 INCREMENT 0',
    'CREATE SEQUENCE fresh CACHE 1.25 MINVALUE 2 MAXVALUE 1',
    'CREATE SEQUENCE fresh AS SMALLINT START 100 CACHE 11 MAXVALUE 500',
    'ALTER SEQUENCE fresh RESTART 13',
    'ALTER SEQUENCE fresh CACHE 100',
    'CREATE SEQUENCE IF NOT EXISTS busy CACHE -1',
    'CREATE SEQUENCE IF NOT EXISTS busy',
    'CREATE SEQUENCE IF NOT EXISTS busy OWNED BY x',
    'CREATE SEQUENCE IF NOT EXISTS busy CACHE 1.25',
    'CREATE SEQUENCE IF NOT EXISTS missing.witness_1 CACHE 1.25',
    'ALTER SEQUENCE witness_1 AS busy',
    'CREATE SEQUENCE fresh AS int2',
    'CREATE SEQUENCE fresh AS int4',
    'CREATE SEQUENCE fresh AS int8',
    'CREATE SEQUENCE fresh AS pg_catalog.int8',
    'CREATE SEQUENCE fresh AS public.int8',
    'ALTER SEQUENCE witness_1 AS int2',
    'ALTER SEQUENCE witness_1 AS int4',
    'ALTER SEQUENCE witness_1 AS int8',
    'CREATE SEQUENCE fresh AS int2 MAXVALUE 32768',
    'CREATE SEQUENCE fresh AS int8 CACHE 1.5',
    'CREATE SEQUENCE fresh AS regclass',
    'CREATE SEQUENCE fresh AS _int4',
    'CREATE SEQUENCE fresh AS pg_catalog.float8',
    'ALTER SEQUENCE witness_1 AS pg_type',
]
NAMES = ['witness_1','anchor','fresh','nonexistent','busy']
TYPE_NAMES = ['witness_1','absent','bit','varchar','timestamp','text','int2','int4','int8']


def scalar(db,query):
    result, = db.execute(query).fetchone()
    return result


def snapshot(db):
    schema = scalar(db,STATE)
    temp = scalar(db,'SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()')
    actor = schema['currentUser']
    roles = dict(bootstrap=scalar(db,'SELECT pg_get_userbyid(10)'),
                 memberships=scalar(db,GRAPH.replace(FREE,'ARRAY[]::text[]')),
                 entries=scalar(db,f"""SELECT json_agg(json_build_object('name',rolname,'flags',{FLAG_SQL},
                 'admin',pg_has_role(current_user,oid,'USAGE WITH ADMIN OPTION'),'dropClear',false,
                 'passwordFree',true) ORDER BY rolname) FROM pg_roles WHERE oid=10"""))
    search = scalar(db,'SELECT current_schemas(true)')
    require(search==[temp,'pg_catalog','public'] and scalar(db,'SELECT current_schema')=='public',
            ('unexpected lookup path',search))
    enums = [dict(schema=ns,name=n,labels=labels) for ns,n,labels in db.execute(
        """SELECT nspname,typname,array_agg(enumlabel ORDER BY enumsortorder)
           FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace JOIN pg_enum e ON e.enumtypid=t.oid
           WHERE nspname IN ('public',pg_my_temp_schema()::regnamespace::text) GROUP BY nspname,typname ORDER BY 1,2""")]
    types = dict(searchPath=search,closedNamespaces=['public',temp],creationSchema='public',enums=enums,relations=[],
                 otherTypes=[dict(schema=ns,name=n) for ns,n in db.execute(
                     """SELECT nspname,typname FROM pg_type JOIN pg_namespace ON pg_namespace.oid=typnamespace
                     WHERE typtype!='e' AND (typname=ANY(%s) OR nspname IN ('public',pg_my_temp_schema()::regnamespace::text))
                     ORDER BY 1,2""",(TYPE_NAMES,))])
    seq = dict(actor=actor,closedNames=NAMES,closedTypeNames=TYPE_NAMES,tables=[],entries=[],tempNamespace=temp,
               tempPrivilege=scalar(db,"SELECT has_database_privilege(current_database(),'TEMP')"))
    for field,right in [('createSchemas','CREATE'),('usageSchemas','USAGE')]:
        seq[field] = scalar(db,f"""SELECT ARRAY(SELECT nspname FROM pg_namespace
                             WHERE has_schema_privilege(oid,'{right}') ORDER BY 1)""")
    seq['defaultAclSchemas'] = scalar(db,"""SELECT ARRAY(SELECT n.nspname FROM pg_namespace n
        WHERE NOT EXISTS (SELECT FROM pg_default_acl d WHERE d.defaclrole=current_user::regrole AND
        d.defaclobjtype='S' AND d.defaclnamespace IN (0,n.oid)) ORDER BY 1)""")
    tabs = []
    for oid,ns,name,kind,persist,owner,shown in db.execute("""
            SELECT c.oid,nspname,relname,relkind,relpersistence,pg_get_userbyid(relowner),pg_table_is_visible(c.oid)
            FROM pg_class c JOIN pg_namespace n ON n.oid=relnamespace WHERE relname=ANY(%s)
            ORDER BY nspname,relname""",(NAMES,)).fetchall():
        ident = dict(schema=ns,name=name)
        types['relations'].append(ident)
        require(kind in ['r','S'] and owner==actor,('relation',ident,kind,owner))
        if kind=='r':
            seq['tables'].append(dict(id=ident,owner=owner))
            columns = [dict(name=n,type=t,nullable=nullable) for n,t,nullable in db.execute(
                """SELECT attname,atttypid::regtype::text,NOT attnotnull FROM pg_attribute WHERE attrelid=%s
                AND attnum>0 AND NOT attisdropped ORDER BY attnum""",(oid,))]
            tabs.append(dict(ident,exposeUnqualified=shown,columns=columns))
            continue
        params,owned = db.execute("""SELECT json_build_object('type',seqtypid::regtype::text,
            'start',seqstart,'increment',seqincrement,'min',seqmin,'max',seqmax,'cycle',seqcycle,'cache',seqcache),
            (SELECT json_build_object('id',json_build_object('schema',nspname,'name',relname),'column',attname)
             FROM pg_depend d JOIN pg_class t ON t.oid=d.refobjid JOIN pg_namespace n ON n.oid=t.relnamespace
             JOIN pg_attribute a ON attrelid=t.oid AND attnum=d.refobjsubid WHERE d.classid='pg_class'::regclass AND
             d.objid=s.seqrelid AND d.refclassid='pg_class'::regclass AND d.deptype='a')
             FROM pg_sequence s WHERE seqrelid=%s""",(oid,)).fetchone()
        require(ns in ['public',temp] and name in NAMES,('counter',ident))
        last,called = db.execute(f'SELECT last_value,is_called FROM "{ns}"."{name}"').fetchone()
        seq['entries'].append(dict(id=ident,owner=owner,identity=False,params=dict(params,last=last,called=called),
                                   ownedBy=owned,**({'persistence':persist} if persist!='p' else {})))
    return dict(tables=tabs,schemaState=schema,roleCatalog=roles,typeCatalog=types,sequenceState=seq)


def observe(db,query):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(query)
            return '00000',snapshot(db)
    except psycopg.Error as exc:
        return exc.sqlstate,None


def normalized(env):
    data = deepcopy(env)
    identity = lambda e:(e['schema'],e['name'])
    data['typeCatalog']['relations'].sort(key=identity)
    data['sequenceState']['entries'].sort(key=lambda r:identity(r['id']))
    return data


EARLY = {
    '22003':[30026,30064,30080],
    '22023':[30010,30019,30020,30021,30022,30027,30028,30059,30068,30069,30076,30077,30081,30082,30083,30084,30104,30105,30106],
    '22P02':[30013,30014,30015,30025,30056,30065,30066,30067],
    '42601':[2058,30018,30024,30055,30058,30072,30079],
    'XX000':[30017,30057,30078],
}
EARLY_CODE = {i:code for code,ids in EARLY.items() for i in ids}
# The first SQLSTATE can vary with target resolution and privilege checks.
DECLARATION = {
    'repeated_option':[2055,2075,2078],
    'literal':[2061,2063,2065,2066,2071,2073,2077,2079,2081,2082,2087,2089,2097,2098,
               2100,2101,2102,2104,2105,2107,2108,2112,2113,2114,2116,2117,2118,30074,30103],
    'identity_option':[2064,2070,2074,2080,2086,2090,2111],
    'owned_column':[2069,2085,30023,30051],
    'self_ownership':[2110],
    'increment':[30007,30060],
    'cache':[30009,30038,30061],
}
IMPOSSIBLE = {i:'sequence.'+code for code,ids in DECLARATION.items() for i in ids}
DEFAULTS = [
    ('ALTER DEFAULT PRIVILEGES IN SCHEMA public GRANT USAGE ON SEQUENCES TO PUBLIC',
     'ALTER DEFAULT PRIVILEGES IN SCHEMA "public" GRANT "usage" ON SEQUENCES TO PUBLIC;'),
    ('ALTER DEFAULT PRIVILEGES IN SCHEMA public REVOKE USAGE ON SEQUENCES FROM PUBLIC',
     'ALTER DEFAULT PRIVILEGES IN SCHEMA "public" REVOKE "usage" ON SEQUENCES FROM PUBLIC;'),
]


def pairs(binary,path):
    candidates = probes()
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(set(ids))==len(ids)==83 and all(candidates[i]['mode']=='default' for i in ids),ids)
    rows = [(i,candidates[i]['sql']) for i in ids]+list(enumerate(CONTROLS,30000))
    reports = typed(binary,path,[q for i,q in rows],dict(tables=[]))
    raw = typed(binary,path,[q for i,q in rows],dict(tables=[],rawModeVariables=[]))
    require([x['static'] for x in reports]==[x['static'] for x in raw],'empty sequence contexts disagree')
    items = [(i,q,doc['canonical']) for (i,q),doc in zip(rows,reports,strict=True)]
    require(digest(items[:83])==REVIEWED and digest(items[83:])==EXTRA,('unreviewed sequence cases',digest(items)))
    return items


def compare(model,obs,case,profile=PROFILE):
    code,after = obs
    require(model['profile']==profile,(case,model['profile'],profile))
    if code=='00000':
        require(model['status']=='valid',(case,model.get('diagnostic')))
        env = model['outputCatalog']
        require(model['outputSequenceState']==env['sequenceState'],('inline counter disagreement',case))
        a,b = normalized(env),normalized(after)
        require(a==b,('successor',case,[k for k in set(a)|set(b) if a.get(k)!=b.get(k)]))
    else:
        status,expected = ('unsupported',code) if code.startswith('sequence.') else ('invalid','postgresql.'+code)
        require((model['status'],model.get('diagnostic',{}).get('code'))==(status,expected) and
                not any(k.startswith('output') for k in model),('sequence diagnostic',case,expected,model))


# These first errors assume a fresh namespace. IF NOT EXISTS can skip
# the invalid options in a supplied catalog containing the target.
FRESH_ERRORS = {30011: '22023', 30012: '42601', 30044: '3F000', 30045: '3F000',
                30054: '22023', 30088: '22023', 30090: '42601', 30092: '3F000'}

# The stock sequence gate independently reads the four new counter rows
# and checks the absent-target skips. The full inventories below may
# resolve the very same commands differently.
CONTROL_ERRORS = {30030: '22P02', 30071: '3F000', 30091: '22P02', 30098: '42704', 30102: '22023'}
CONTROL_SKIPS = {30001, 30003, 30047}
CONTROL_TYPES = {30094: 'smallint', 30095: 'integer', 30096: 'bigint'}


def prerequisite(i,doc):
    from check_cursor_dependencies_cli import GENERATED, inspect
    from check_sequence_creation_cli import GENERATED_CREATIONS, check_plan
    cmd = doc['ast']['sequenceDDL']['command']
    row = doc['static']
    target = cmd['target']
    path = lambda t:([t['schema']] if t['schema'] else [])+[t['name']]
    guarded = cmd['conditional']
    skip = ('occupied' if cmd['create'] else 'missing') if guarded else None
    lookup = ('visible-sequence' if not cmd['create'] else
              'temporary-namespace' if cmd['persistence']=='temporary' else 'creation-namespace')
    column = next((o['owned']['column'] for o in cmd['options'] if 'owned' in o),None)
    owners = path(column['table'])+[column['column']] if column else None
    names = [o['asNamed']['names'] if 'asNamed' in o else ['pg_catalog','interval']
             for o in cmd['options'] if 'asNamed' in o or 'asInterval' in o]
    required = [('schemaState','SchemaContract.Context'),('roleCatalog','RoleContract.Catalog'),
                ('typeCatalog','NominalContract.Snapshot'),('sequenceState','SequenceContract.Inventory')]
    details = row['staticContract']
    require(row['profile']==PROFILE and details['kind']=='sequence-prerequisites' and
            details['stage']=='catalog-check' and
            details['target']==path(target) and details['lookup']==lookup and details['conditions'] and
            details['operation']==('create' if cmd['create'] else 'alter') and details['skipWhen']==skip and
            details['guarded']==guarded and (not guarded or i not in IMPOSSIBLE) and
            details['typeNames']==names and details['ownedColumn']==owners,('sequence declaration',i,row))
    if i in GENERATED_CREATIONS:
        require(i not in IMPOSSIBLE and i not in GENERATED, ('changed earlier exclusion', i))
        check_plan(row, cmd)
        return
    if i in GENERATED:
        require(i not in IMPOSSIBLE,('lost earlier exclusion',i))
        inspect(row,GENERATED[i])
        return
    if i in FRESH_ERRORS:
        code = FRESH_ERRORS[i]
        require(i not in IMPOSSIBLE and guarded and row['status']=='invalid' and row['externalConditions']
                and row['diagnostic']['code']=='postgresql.'+code
                and row['standaloneDDL']==dict(rule='sequence',sqlstate=code),
                ('standalone sequence',i,row))
        # Independently check the unresolved prerequisites preserved inside
        # this judgment. Never treat a conditional rejection as universal.
        row = dict(row,status='unsupported',diagnostic=row['priorDiagnostic'])
    if i in CONTROL_ERRORS or i in CONTROL_SKIPS or i in CONTROL_TYPES:
        from check_initial_control_sequences_cli import restore
        if i in CONTROL_TYPES:
            require(row['outputSequence']['params']['type'] == CONTROL_TYPES[i], (i, row))
        rule = 'sequence-check' if i in CONTROL_ERRORS else 'missing-target' if i in CONTROL_SKIPS else 'create'
        row = restore(row, CONTROL_ERRORS.get(i, '00000'), rule)
    status = 'invalid' if i in IMPOSSIBLE else 'unsupported'
    require(row['status']==details['status']==status and row['evidence']=='none' and
            row['diagnostic']['code']==IMPOSSIBLE.get(i,'sequence.catalog') and
            row.get('refutation')==('sequence-options' if i in IMPOSSIBLE else None) and
            details['resolution']==('declaration-refutation' if i in IMPOSSIBLE else 'registration') and
            details['obligations']==[dict(field=f,type=t) for f,t in required] and
            not any(k.startswith('output') for k in row),('sequence prerequisites',i,row))


def verify(binary,path,env,items,actual,bare=False):
    left = typed(binary,path,[q for i,q,c in items],env)
    right = typed(binary,path,[c for i,q,c in items],env)
    jobs = []
    for (i,q,c),a,b in zip(items,left,right,strict=True):
        require(a['ast']==b['ast'] and 'sequenceDDL' in a['ast'] and
                a['canonical']==b['canonical']==c and a['static']==b['static'],('sequence round trip',i,q))
        if bare and i not in EARLY_CODE:
            prerequisite(i,a)
        else:
            compare(a['static'],actual[i],(i,q),EARLY_PROFILE if bare else PROFILE)
            require(a['static'].get('staticContract',{}).get('kind')!='sequence-prerequisites',
                    ('unexpected declaration analysis',i,q))
        jobs.extend((text,a['static']) for text in (q,c))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda job:checked_report(binary,path,*job),jobs))


def handoff(binary,path,db,inputs,defaults=False):
    def read():
        result = snapshot(db)
        if defaults:
            result['defaultPrivilegeState'] = scalar(db,TEMPLATES.replace("ARRAY['m_spare']","ARRAY[]::text[]"))
        return result

    with db.transaction(force_rollback=True):
        frames = [read()]
        for sql in inputs:
            db.execute(sql)
            frames.append(read())
        rows = typed(binary,path,inputs,dict(statementContexts=frames[:-1]))
        current = frames[0]
        for q,row,expected in zip(inputs,rows,frames[1:],strict=True):
            # Reuse the actual checker output, including the inline inventory.
            single, = typed(binary,path,[q],current)
            checked_report(binary,path,q,single['static'])
            for result in [row,single]:
                compare(result['static'],('00000',expected),q,DEFAULT if defaults else PROFILE)
            current = single['static']['outputCatalog']
        if defaults:
            require('public' not in frames[1]['sequenceState']['defaultAclSchemas'] and
                    normalized(frames[0])==normalized(frames[2]),'sequence ACL clearance')
    if not defaults:
        shared = typed(binary,path,inputs,frames[0])
        for q,row in zip(inputs,shared,strict=True):
            compare(row['static'],observe(db,q),('shared snapshot',q))


def guards(binary,path,env,by_id):
    def amend(i,code,edit):
        context = deepcopy(env)
        edit(context)
        verify(binary,path,context,[by_id[i]],{i:(code,None)})

    for part in [None,dict(tables=[],extra=True),dict(tables=[],rawModeVariables=['x']),
                 dict(tables=[],sequenceState=env['sequenceState'])]:
        results = typed(binary,path,[by_id[i][1] for i in [34,2055,2110]],part)
        for row in results:
            require(row['static'].get('staticContract',{}).get('kind')!='sequence-prerequisites',
                    ('unexpected fallback',row['canonical'],part is None))
    amend(34,'sequence.catalog',lambda x:x.pop('sequenceState'))
    amend(2055,'sequence.catalog',lambda x:x.pop('sequenceState'))
    amend(34,'sequence.catalog',lambda x:x['sequenceState']['closedNames'].remove('witness_1'))
    amend(34,'sequence.catalog',lambda x:x['sequenceState']['closedTypeNames'].append('witness_1'))
    amend(34,'sequence.kind',lambda x:x['sequenceState'].update(entries=[]))
    amend(2091,'sequence.type_lookup',lambda x:x['sequenceState'].pop('closedTypeNames'))
    amend(30094,'sequence.type_lookup',lambda x:x['sequenceState']['closedTypeNames'].remove('int2'))
    amend(2036,'sequence.visibility',lambda x:x['sequenceState'].update(entries=[]))
    amend(30085,'sequence.catalog_projection',lambda x:x.update(indexState={}))
    amend(30085,'sequence.default_acl',lambda x:x['sequenceState']['defaultAclSchemas'].remove('public'))
    inv = path.with_name('sequence.json')
    inv.write_text(json.dumps(env['sequenceState']))
    for q in by_id[34][1:]:
        path.write_text(json.dumps(env))
        for level in ('contract','checked'):
            run = subprocess.run([binary,'--assurance',level,'--schema',path,'--sequence-state',inv],
                                 text=True,input=q,capture_output=True,timeout=30)
            require(run.returncode==1 and json.loads(run.stdout)['diagnostic']['code']=='sequence.catalog',
                    ('conflicting inventories',q,level))


def unprivileged(db,items):
    import psycopg
    with db.transaction(force_rollback=True):
        db.execute('CREATE ROLE seq_plain; REVOKE TEMP ON DATABASE postgres FROM PUBLIC; SET LOCAL ROLE seq_plain')
        require(scalar(db,"SELECT NOT has_schema_privilege('public','CREATE') "
                          "AND NOT has_database_privilege(current_database(),'TEMP')"),'unexpected grants')
        for i,s,c in items:
            if i not in EARLY_CODE:
                continue
            for sql in (s,c):
                try:
                    with db.transaction(force_rollback=True):
                        db.execute(sql)
                except psycopg.Error as exc:
                    require(exc.sqlstate==EARLY_CODE[i],('early sequence check',i,exc.sqlstate))
                else:
                    raise AssertionError(('unexpected sequence success',i))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    counts = {}
    with TemporaryDirectory() as folder:
        path = Path(folder)/'context.json'
        items = pairs(args.binary,path)
        by_id = {p[0]:p for p in items}
        verify(args.binary,path,dict(tables=[]),items,
               {i:(EARLY_CODE.get(i,'sequence.catalog'),None) for i in by_id},bare=True)
        require(len(IMPOSSIBLE)==49 and sum(i<30000 for i in IMPOSSIBLE)==40 and
                IMPOSSIBLE.keys().isdisjoint(EARLY_CODE),'sequence refutation count')
        changed = {i:set() for i in IMPOSSIBLE}
        with local_cluster(args.local_bin) as db:
            for i, code in FRESH_ERRORS.items():
                for text in by_id[i][1:]:
                    require(observe(db,text)==(code,None),('fresh sequence',i,text,code))
            unprivileged(db,items)
            db.execute("CREATE TEMP TABLE init_scope(x int); CREATE TABLE public.anchor(ident int); "
                   "CREATE TYPE public.busy AS ENUM ('A')")
            for label,setup in SETUPS.items():
                with db.transaction(force_rollback=True):
                    if setup:
                        db.execute(setup)
                    env = snapshot(db)
                    actual = {}
                    for i,s,c in items:
                        actual[i] = observe(db,s)
                        require(actual[i]==observe(db,c),('native rendering',label,i))
                        if i in IMPOSSIBLE:
                            require(actual[i][0]!='00000',('universal exclusion',label,i))
                            changed[i].add(actual[i][0])
                        if i in EARLY_CODE:
                            require(actual[i][0]==EARLY_CODE[i],('initial sequence check',label,i))
                    require(digest([(i,s,actual[i][0]) for i,s,c in items])==STATES[label],('native first errors',label))
                    counts[label] = dict(sorted(Counter(x[0] for x in actual.values()).items()))
                    verify(args.binary,path,env,items,actual)
                    if label=='sequence':
                        guards(args.binary,path,env,by_id)
                        for k in (1,2):
                            handoff(args.binary,path,db,[by_id[i][k] for i in [30085,30086,30087]])
                            handoff(args.binary,path,db,[by_id[i][k] for i in [30031,30006]])
                            handoff(args.binary,path,db,[p[k-1] for p in DEFAULTS],defaults=True)
        require(all(len(changed[i])>=2 for i in IMPOSSIBLE if i<30000),
                ('missing first-error variation',changed))
    print(f'Passed 83 PostgreSQL 16.15 sequence pairs and {len(CONTROLS)} controls across three snapshots, '
          f'{len(EARLY_CODE)} early errors, {len(IMPOSSIBLE)} structural rejections, counter and default privilege handoffs in both spellings.',counts)


if __name__=='__main__':
    main()
