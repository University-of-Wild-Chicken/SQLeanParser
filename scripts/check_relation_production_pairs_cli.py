#!/usr/bin/env python3
"""ALTER TABLE production pairs in a private PostgreSQL 16.15 cluster."""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_alter_productions_cli import NAMES_SQL, PROJECTION
from check_assurance_cli import EXE
from check_closed_alter_cli import WITNESS, generated
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_relation_alterations_cli import PROFILE, SETUP


RANGES = ((227,230), (232,234), (241,242), (690,698), (704,706), (719,721),
          (733,734), (737,738), (741,744), (748,753), (755,756), (770,778),
          (784,784), (786,794), (797,798), (801,813), (815,816), (830,838),
          (844,844), (847,848), (850,850), (863,868), (877,882), (891,905),
          (920,920), (922,922), (924,935), (938,941), (1011,1050), (1052,1067),
          (1069,1076), (1120,1130), (1132,1139), (1141,1142), (1145,1146),
          (1377,1377), (1379,1379), (1381,1384), (1394,1394), (1397,1397),
          (2567,2570), (18206,18206))
REVIEWED = '1b3df8b0fc5ddb14cd06e9efdaa416df585fce39919bbc9e8d0f06e5052c887f'
CATALOGS = {'absent': None,
            'present': 'CREATE TABLE public.witness_1(witness_1 integer)',
            'other': 'CREATE TABLE public.witness_1(different integer)'}
OPTIONS = SETUP.split('CREATE TABLE tab(', 1)[0]


def digest(rows):
    return hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()


def snapshot(db, fixture=None):
    projection = ADDITIONAL_PROJECTION if fixture else PROJECTION
    rels,tables,indexes,types = db.execute(projection).fetchone()[0]
    state, = db.execute("""SELECT jsonb_build_object('database',current_database(),
        'schemas',ARRAY(SELECT nspname FROM pg_namespace),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
        'searchPath',current_schemas(true),'tablespaces',ARRAY(SELECT spcname FROM pg_tablespace),
        'writableSpaces',ARRAY(SELECT spcname FROM pg_tablespace WHERE has_tablespace_privilege(oid,'CREATE')),
        'defaultSpace',(SELECT spcname FROM pg_database JOIN pg_tablespace ON dattablespace=pg_tablespace.oid
                         WHERE datname=current_database()),
        'methods',ARRAY(SELECT amname FROM pg_am WHERE amtype='t'),'superuser',rolsuper)
        FROM pg_roles WHERE rolname=current_user""").fetchone()
    require(state['searchPath']==['pg_catalog','public'] and
            ('witness_1' in state['tablespaces'])==(fixture=='space') and
            db.execute("SELECT to_regclass('pg_catalog.witness_1') IS NULL").fetchone()==(True,), state)
    env, = db.execute("""SELECT jsonb_build_object(
        'actor',current_user, 'sessionRole',session_user,
        'roles',ARRAY(SELECT rolname FROM pg_roles ORDER BY rolname COLLATE "C"),
        'independentHeaps',coalesce((SELECT jsonb_agg(jsonb_build_array(
             jsonb_build_object('schema',nspname,'name',relname), pg_get_userbyid(relowner)))
          FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
          WHERE nspname='public' AND relname='witness_1' AND relkind='r'),'[]'),
        'stockScalars', NOT EXISTS(SELECT FROM pg_cast WHERE oid>=16384)
                      AND NOT EXISTS(SELECT FROM pg_operator WHERE oid>=16384),
        'closedCollations', ARRAY['C','witness_1'],
        'collations', coalesce((SELECT jsonb_agg(jsonb_build_object('schema',nspname,'name',collname))
          FROM pg_collation co JOIN pg_namespace n ON n.oid=co.collnamespace
          WHERE collname IN ('C','witness_1') AND collencoding IN (-1,pg_char_to_encoding('UTF8'))),'[]'))""").fetchone()
    require(env['stockScalars'] and len(env['independentHeaps']) == sum(r['kind']=='r' for r in rels)
            and ('witness_1' in env['roles'])==(fixture=='owner') and
            len(indexes)==int(fixture=='index'), env)
    if fixture in {'alias','typed','reference','generated','checker'}:
        env['independentHeaps'] = []
    # Foreign fixtures have no local rows and no handler to query. Only
    # validator-free options and kind checks use these projections.
    if fixture=='index':
        require(db.execute('SELECT NOT EXISTS(TABLE public.other)').fetchone()==(True,), 'index parent rows')
    elif rels and fixture not in {'foreign','addition'}:
        require(db.execute("SELECT NOT EXISTS(TABLE public.witness_1)").fetchone()==(True,), 'heap contains data')
    state.update(closedNames=['witness_1'],relations=rels,
                 relationships=dict(tables=tables,indexes=indexes,types=types,
                                    closedTypes=(['witness_1','rowtype'] if fixture=='typed' else ['witness_1']),
                                    environment=env))
    if fixture in {'identity','notnull'}:
        state['relationships']['identitySlots'] = identity_slots(db)
    if fixture=='index':
        state['closedNames'].append('other')
    if fixture=='index' or fixture in PARTITIONS:
        keys = [x for x, in db.execute(KEY_ROWS)]
        require(len(keys)==1, ('partition key registration',keys))
        state['relationships']['partitionKeys'] = keys
    return {'tables':[], 'relationAlterState':state}


# Register both occupied identity slots and candidate names checked free
# against pg_class and pg_type. The last value is read from the relation,
# because pg_sequences.last_value can be null before the first nextval.
SLOT_ROWS = """SELECT a.attname,a.attidentity,
        c.relname||'_'||a.attname||'_seq' AS candidate,
        seq.oid IS NULL AND t.oid IS NULL AS free,
        seq.relkind='S' AND seq.relpersistence='p' AND seq.relowner=c.relowner
        AND q.seqtypid='integer'::regtype AND EXISTS (
            SELECT FROM pg_depend d WHERE d.classid='pg_class'::regclass AND d.objid=seq.oid
                AND d.refclassid='pg_class'::regclass AND d.refobjid=c.oid AND d.refobjsubid=a.attnum
                AND d.deptype='i') AND NOT EXISTS (
            SELECT FROM pg_depend d WHERE d.refclassid='pg_class'::regclass AND d.refobjid=seq.oid)
            AS isolated,
        jsonb_build_object('start',q.seqstart,'increment',q.seqincrement,'minimum',q.seqmin,
            'maximum',q.seqmax,'cache',q.seqcache,'cycle',q.seqcycle)
    FROM pg_class c JOIN pg_attribute a ON a.attrelid=c.oid
    LEFT JOIN pg_class seq ON seq.relnamespace=c.relnamespace
        AND seq.relname=c.relname||'_'||a.attname||'_seq'
    LEFT JOIN pg_type t ON t.typnamespace=c.relnamespace AND t.typname=c.relname||'_'||a.attname||'_seq'
    LEFT JOIN pg_sequence q ON q.seqrelid=seq.oid
    WHERE c.oid='public.witness_1'::regclass AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum"""


def identity_slots(db):
    from psycopg import sql
    slots = []
    for name,identity,candidate,free,isolated,owned in db.execute(SLOT_ROWS):
        if identity:
            require(isolated and not free, ('nonlocal identity sequence',candidate))
            value,called = db.execute(sql.SQL('SELECT last_value,is_called FROM {}').format(
                sql.Identifier('public',candidate))).fetchone()
            owned.update(lastValue=value,isCalled=called)
        else:
            require(free, ('occupied identity slot',candidate))
            owned = None
        slots.append(dict(table={'schema':'public','name':'witness_1'},
                          column=name,sequence=candidate,owned=owned))
    require([slot['column'] for slot in slots]==['witness_1','abort','between'], ('identity slots',slots))
    return slots


def observe(db, sql, projection=PROJECTION, identities=False):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            rows = db.execute(projection).fetchone()[0]
            if identities:
                rows.append(identity_slots(db))
            return '00000', rows
    except psycopg.Error as exc:
        return exc.sqlstate, None


def concurrent(db, sql, present):
    import psycopg
    # The private cluster is discarded at the end of this fixture. Concurrent
    # detach is a top-level command. Neither an absent target nor the isolated
    # ordinary heap below can contain a partition to detach.
    row = db.execute("""SELECT relkind,relhassubclass,relispartition,relowner
                        FROM pg_class WHERE oid=to_regclass('witness_1')""").fetchone()
    require(db.autocommit and row == (('r',False,False,10) if present else None), ('concurrent target',row))
    try:
        db.execute(sql)
    except psycopg.Error as exc:
        require(exc.sqlstate == ('42P17' if present else '42P01'), (sql,exc.sqlstate))
        return exc.sqlstate, None
    raise AssertionError(sql)


CONTROLS = [
    ('ALTER TABLE public.witness_1 ALTER missing TYPE integer USING DEFAULT', '42601'),
    ('ALTER TABLE public.witness_1 ALTER missing TYPE integer USING 1.25', '42703'),
    ('ALTER TABLE public.witness_1 ALTER witness_1 TYPE integer USING DEFAULT IN (SELECT 1)', '0A000'),
    ('ALTER TABLE public.witness_1 ALTER witness_1 TYPE integer USING DEFAULT IN (DEFAULT)', '42601'),
    ('ALTER TABLE public.witness_1 ALTER witness_1 TYPE integer USING DEFAULT = ANY (SELECT 1)', '0A000'),
    ('ALTER TABLE public.witness_1 ALTER witness_1 TYPE integer USING DEFAULT = ANY (ARRAY[1])', '42601'),
    ('ALTER TABLE public.witness_1 ALTER witness_1 TYPE integer USING DEFAULT::integer', '42601'),
    ('ALTER TABLE public.witness_1 ALTER witness_1 TYPE integer USING 2147483647.49', '00000'),
    ('ALTER TABLE public.witness_1 ALTER witness_1 TYPE integer USING 2147483647.5', '22003'),
    ('ALTER TABLE public.witness_1 ALTER witness_1 TYPE integer USING 1000000000.9', '00000'),
    ('ALTER TABLE public.witness_1 ALTER witness_1 TYPE integer COLLATE "C"', '42804'),
    ('ALTER TABLE public.witness_1 ALTER witness_1 TYPE integer COLLATE pg_catalog."C"', '42804'),
    ('ALTER TABLE public.witness_1 SET LOGGED, ALTER witness_1 TYPE integer USING (+DEFAULT)', '42601'),
    ('ALTER TABLE public.witness_1 SET LOGGED, ALTER witness_1 SET NOT NULL', '00000'),
    ("ALTER TABLE public.witness_1 SET LOGGED, ADD a integer OPTIONS (foo 'v')", '42809'),
    ('ALTER TABLE public.witness_1 SET LOGGED, ADD IF NOT EXISTS witness_1 integer STORAGE spurious', '00000'),
    ('ALTER TABLE public.witness_1 ADD a integer STORAGE "p"', '22023'),
    ('ALTER TABLE public.witness_1 ADD a integer STORAGE EXTENDED', '0A000'),
    ('ALTER TABLE public.witness_1 ADD a integer COMPRESSION missing', '0A000'),
    ("ALTER TABLE public.witness_1 ADD IF NOT EXISTS witness_1 integer OPTIONS (foo 'v')", '00000'),
    ('ALTER TABLE public.witness_1 OWNER TO sqlean_test', '00000'),
    ('ALTER TABLE public.witness_1 SET LOGGED, SET (missing_option)', '22023'),
    ('ALTER TABLE public.witness_1 SET LOGGED, RESET (missing_option)', '00000'),
    ('ALTER TABLE public.witness_1 ADD CHECK (DEFAULT + 1)', '42601'),
    ('ALTER TABLE public.witness_1 ADD CHECK (DEFAULT LIKE ANY(SELECT 1))', '0A000'),
    ('ALTER TABLE public.witness_1 ADD CHECK (DEFAULT LIKE ANY(ARRAY[1]))', '42601'),
    ('ALTER TABLE public.witness_1 ADD CHECK (DEFAULT COLLATE absent)', '42601'),
    ('ALTER TABLE public.witness_1 ADD CHECK (DEFAULT::integer > 1)', '42601'),
    ('ALTER TABLE public.witness_1 ADD CHECK (EXISTS (SELECT 1))', '0A000'),
    ('ALTER TABLE public.witness_1 ADD CONSTRAINT rule_1 CHECK (DEFAULT IS JSON)', '42601'),
    ('ALTER TABLE public.witness_1 SET LOGGED, ADD CHECK (DEFAULT AT TIME ZONE DEFAULT)', '42601'),
    ('ALTER TABLE public.witness_1 ADD a integer STORAGE PLAIN', '00000'),
    ('ALTER TABLE public.witness_1 ADD a integer STORAGE "PlAiN"', '00000'),
    ('ALTER TABLE public.witness_1 ADD a integer STORAGE MAIN', '0A000'),
    ('ALTER TABLE public.witness_1 ADD CHECK ((SELECT 1)=1)', '0A000'),
    ('ALTER TABLE public.witness_1 ADD a integer STORAGE "DEFAULT"', '00000'),
    ('ALTER TABLE public.witness_1 ADD a integer COMPRESSION "default"', '00000'),
    ('ALTER TABLE public.witness_1 ADD a integer COMPRESSION "DEFAULT"', '0A000'),
    ('ALTER TABLE public.witness_1 ADD IF NOT EXISTS witness_1 integer COMPRESSION mystery', '00000'),
    ('ALTER TABLE public.witness_1 ALTER witness_1 SET (n_distinct=4)', '00000'),
]
CONTROL_DIGEST = 'c237db1af79636f993452924b5e6fe27e63725b4fa52904e09c98b1a7dad5ec8'
RESULTS = {
    'absent': '66cfd7e638fce68b977b58f023415402dd47ceb19a2cb504ae0475bd71114c67',
    'present': 'f4f8904846be1dadcbfbbdfe4a139cfd87a201819c848d871d86681909b9a7a5',
    'other': '297d151199ffaae3daaa61536fa0c98b03eb65b6be1985191c9009818c6fbd47',
}


# The compact descriptor has no relation or tablespace closure. These are
# action defects, not claims about the SQLSTATE of the first failing lookup.
REFUSALS = {
    'same_object': {227,232,690,691,692,755,770,771,772,815,830,831,832,847,848,850},
    'target_kind': {808,844},
    'option': {737,777,797,837,877,878,879},
    'storage': {1394,1397},
    'collation': {925,1011},
    'identity': {899,1120,1123,1124,1127,1128,1129,1132,1134,1135,1136,1137,1141,1142,1145},
    'expression': {749,809,926,930,*range(1013,1051),*range(1052,1068),*range(1069,1077),18206},
}
REFUSED = {i:'relation_alter.'+reason for reason,ids in REFUSALS.items() for i in ids}
ALL_SPACES = [229,230,233,234,241,242,696,697,698,704,705,706,719,720,721]
KEY_ROWS = """SELECT jsonb_build_object('table',jsonb_build_object('schema',n.nspname,'name',c.relname),
             'column',a.attname,'strategy',p.partstrat)
        FROM pg_partitioned_table p JOIN pg_class c ON c.oid=p.partrelid
        JOIN pg_namespace n ON n.oid=c.relnamespace
        JOIN pg_attribute a ON a.attrelid=c.oid AND a.attnum=p.partattrs[0]
        WHERE n.nspname='public' AND c.relname IN ('witness_1','other')
          AND NOT c.relispartition AND NOT c.relhassubclass AND p.partnatts=1 AND a.atttypid='int'::regtype
          AND NOT EXISTS (SELECT FROM pg_inherits WHERE inhrelid=c.oid OR inhparent=c.oid)"""
PARTITION_IDS = [227,228,690,691,692,693,694,695,847,848]
PARTITIONS = {'partitioned':'LIST','ranges':'RANGE','hashed':'HASH'}


ADDITIONAL_PROJECTION = PROJECTION.replace(NAMES_SQL, NAMES_SQL[:-1]+",'other')").replace(
    "WHERE tn.nspname='public' AND t.typname IN", "WHERE tn.nspname IN ('public','witness_1') AND t.typname IN"
).replace('ORDER BY t.typname COLLATE "C"', 'ORDER BY tn.nspname COLLATE "C",t.typname COLLATE "C"')
EXTRA = {
    # Setup and the selected supplied-catalog decisions.
    'named': ('CREATE TABLE witness_1(witness_1 int,abort int,between int)',
              [864,865,867,868,878,879,881,882,892,893,897,898,901,902,904,905,18206]),
    'notnull': ('CREATE TABLE witness_1(witness_1 int NOT NULL,abort int NOT NULL,between int NOT NULL)',
                [741,801,891,892,893,894,895]),
    'generated': ("""CREATE TABLE witness_1(witness_1 int GENERATED ALWAYS AS (1) STORED,
       abort int GENERATED ALWAYS AS (2) STORED,between int GENERATED ALWAYS AS (3) STORED)""",
       [733,734,863,864,865,866,867,868,793]),
    'identity': ("""CREATE TABLE witness_1(witness_1 int GENERATED ALWAYS AS IDENTITY,
       abort int GENERATED ALWAYS AS IDENTITY,between int GENERATED ALWAYS AS IDENTITY)""",
       sorted(REFUSALS['identity']) + [742,743,802,803,896,897,898,900,901,902,1121,1122,1125,1126,
                                    1130,1133,1138,1139,1146]),
    'collated': ("""CREATE COLLATION public.witness_1 FROM pg_catalog."C"; CREATE SCHEMA witness_1;
        CREATE COLLATION witness_1.witness_1 FROM pg_catalog."C"; CREATE TABLE witness_1(witness_1 int)""",
        [925,1011]),
    'arrays': ('CREATE TABLE witness_1(witness_1 int[])', [922,924]),
    'foreign': ("""CREATE FOREIGN DATA WRAPPER bare NO HANDLER NO VALIDATOR;
        CREATE SERVER bound FOREIGN DATA WRAPPER bare;
        CREATE FOREIGN TABLE witness_1(witness_1 int OPTIONS (witness_1 'a'),
         abort int OPTIONS (witness_1 'b'),between int OPTIONS (witness_1 'c'))
        SERVER bound OPTIONS (witness_1 'd')""", [748,784,808,844,927,928,929]),
    'addition': ("""CREATE FOREIGN DATA WRAPPER bare NO HANDLER NO VALIDATOR;
        CREATE SERVER bound FOREIGN DATA WRAPPER bare; CREATE FOREIGN TABLE witness_1(other int) SERVER bound""",
        [1384,1394,1397]),
    'checker': ('CREATE TABLE witness_1(witness_1 int CONSTRAINT witness_1 CHECK (true))',
                [750,751,752,753,932,933,934,935,811,813]),
    'reference': ("""CREATE TABLE different(x int PRIMARY KEY);
        CREATE TABLE witness_1(witness_1 int CONSTRAINT witness_1 REFERENCES different(x))""",
        [750,751,931,2567,2568,2569,2570,810]),
    'typed': ('CREATE TYPE rowtype AS (witness_1 int); CREATE TABLE witness_1 OF rowtype', [773,833]),
    'composite': ("""CREATE SCHEMA witness_1; CREATE TYPE witness_1.witness_1 AS (witness_1 int);
        CREATE TABLE witness_1(witness_1 int)""", [772,832,938]),
    'owner': ("""CREATE ROLE witness_1; CREATE TABLE witness_1(witness_1 int);
        ALTER TABLE witness_1 OWNER TO witness_1""", [939]),
    'alias': ("""CREATE ACCESS METHOD witness_1 TYPE TABLE HANDLER pg_catalog.heap_tableam_handler;
        CREATE TABLE witness_1(witness_1 int) USING witness_1""", [775,835]),
    **{name:(f'CREATE TABLE witness_1(witness_1 int) PARTITION BY {strategy} (witness_1)',PARTITION_IDS)
       for name,strategy in PARTITIONS.items()},
    'index': ('CREATE TABLE other(n int) PARTITION BY LIST (n); CREATE INDEX witness_1 ON other(n)', [232]),
    'space': ('CREATE TABLE witness_1(witness_1 int) TABLESPACE witness_1', ALL_SPACES + [776,836]),
}


def verify_compact(binary,path,pairs,left):
    from check_definition_prerequisites_cli import direct
    require(len(REFUSED) == sum(map(len,REFUSALS.values())) == 111, 'defect overlap or count drift')
    selection,models = [],[]
    for pair,record in zip(pairs,left,strict=True):
        i,sql,_ = pair
        row = record['static']
        command = row['staticContract']
        failed = i in REFUSED
        require(row['status'] == command['status'] == ('invalid' if failed else 'unsupported') and
                row['diagnostic']['code'] == REFUSED.get(i,'relation_alter.catalog') and
                row['profile']==PROFILE and row['assurance']=='declarative' and
                row['evidence']=='none' and 'outputRelationAlterState' not in row, (i,row))
        require(command['kind']=='relation-alter-prerequisites' and command['stage']=='catalog-check' and
                command['obligations']==[{'field':'relationAlterState','type':'RelationAlterContract.State'}] and
                command['actions'] and command['conditions'] and
                command['resolution']==('action-refutation' if failed else 'registration'), (i,command))
        require(command['relationKind']==('index' if sql.startswith('ALTER INDEX') else
                'materialized-view' if sql.startswith('ALTER MATERIALIZED') else 'table'), (i,command))
        if failed:
            require(row['refutation']=='relation-alteration' and
                    row['externalConditions']==command['conditions'], (i,row))
        if i in ALL_SPACES:
            require(command['sourceTablespace']==command['destinationTablespace']=='witness_1' and
                    command['actions']==['move-all'] and command['ownerCount']==sql.count('CURRENT_ROLE') and
                    command['nowait']==sql.endswith('NOWAIT'), (i,command))
        else:
            require(command['target']==['witness_1'] and
                    command['guarded']==sql.startswith('ALTER TABLE IF EXISTS ') and
                    (command['actions'][0]=='set-logged')==('SET LOGGED ,' in sql), (i,command))
        if i in {227,228,230,737,738,808,899,925,926,1012,1394,18206}:
            selection.append(pair)
            models.append(row)
    direct(binary,path,selection,models)
    _,source,canonical = next(pair for pair in pairs if pair[0]==926)
    for key,value,status in [('relationAlterState',{},'invalid'),('unregistered',True,'unsupported')]:
        for item in typed(binary,path,[source,canonical],{'tables':[],key:value}):
            answer = item['static']
            require(answer['status']==status and answer['diagnostic']['code']=='relation_alter.catalog'
                    and 'staticContract' not in answer, ('malformed or foreign descriptor',answer))
    explicit = typed(binary,path,[source,canonical],dict(WITNESS,rawModeVariables=[]))
    expected = next(item['static'] for pair,item in zip(pairs,left,strict=True) if pair[0]==926)
    require(all(item['static']==expected for item in explicit), 'compact raw-mode descriptor')


def identity_guards(binary,path,forms,schema,active):
    selected = [742,743,802,803,1121,1146] if active else [741,801,894,895]
    for key in ['unregistered','omitted','owner','other','inconsistent','duplicate']:
        sample = deepcopy(schema)
        links = sample['relationAlterState']['relationships']
        slots = links['identitySlots']
        if key=='unregistered':
            del links['identitySlots']
        elif key=='omitted':
            del slots[0]
        elif key=='owner':
            links['environment']['independentHeaps'] = []
        elif key=='other':
            slots[0]['sequence'] = 'another_seq'
        elif key=='inconsistent':
            if active:
                slots[0]['owned']['cache'] = 20
            else:
                sample['relationAlterState']['relations'][0]['columns'][0]['identity'] = 'a'
        elif key=='duplicate':
            slots.append(deepcopy(slots[0]))
        for item in typed(binary,path,[text for i in selected for text in forms[i][1:]],sample):
            row = item['static']
            require(row['status']=='unsupported' and row['diagnostic']['code']=='relation_alter.coverage'
                    and 'outputRelationAlterState' not in row, ('identity guard',key,active,row))


def restart_after_use(binary,path,forms,db):
    # setval is outside transactional rollback. This cluster is private and
    # the identity table exists only inside its enclosing fixture.
    for position in [1,2]:
        db.execute("SELECT setval('public.witness_1_witness_1_seq',17,true)")
        state = snapshot(db,'identity')
        before = state['relationAlterState']['relationships']['identitySlots'][0]['owned']
        require((before['lastValue'],before['isCalled'])==(17,True), ('consumed sequence',before))
        sql = forms[1130][position]
        expected = observe(db,sql,ADDITIONAL_PROJECTION,True)
        require(expected[0]=='00000', ('restart',sql,expected[0]))
        item, = typed(binary,path,[sql],state)
        compare(item['static'],expected,sql)
        owned = item['static']['outputRelationAlterState']['relationships']['identitySlots'][0]['owned']
        require((owned['lastValue'],owned['isCalled'])==(1,False), ('reset sequence',owned))


def identity_handoff(binary,path,forms,schema,db):
    # Exercise genuine state changes. SET GENERATED, RESTART and SET CYCLE
    # are replayed after creation in one transaction, then the owned object
    # is dropped and the now-free name can be reused.
    for position in [1,2]:
        statements = [forms[i][position] for i in (741,1146,1121,1126,743,895)]
        with db.transaction(force_rollback=True):
            state = schema
            for text in statements:
                db.execute(text)
                actual = db.execute(ADDITIONAL_PROJECTION).fetchone()[0] + [identity_slots(db)]
                answer, = typed(binary,path,[text],state)
                compare(answer['static'],('00000',actual),text)
                state = {'tables':[], 'relationAlterState':answer['static']['outputRelationAlterState']}


def extended(args,path,pairs,successes,failures):
    require(digest([EXTRA,ADDITIONAL_PROJECTION,SLOT_ROWS,KEY_ROWS])=='29dca57def3858bdf8fd79666d7f3eb863e3f444035e1a58a87f3a079b4fe16a', 'unreviewed ALTER fixtures')
    forms = {i:(i,sql,canonical) for i,sql,canonical in pairs}
    observed = []
    with local_cluster(args.local_bin) as db:
        for name,(setup,modeled) in EXTRA.items():
            with TemporaryDirectory() as space:
                if name=='space':
                    from psycopg import sql as pg
                    db.execute(pg.SQL('CREATE TABLESPACE witness_1 LOCATION {}').format(pg.Literal(space)))
                try:
                    with db.transaction(force_rollback=True):
                        db.execute(OPTIONS)
                        db.execute(setup)
                        require(len(set(modeled))==len(modeled), ('duplicated checks',name))
                        identities = name in {'identity','notnull'}
                        results = {}
                        for i in modeled:
                            _,source,canonical = forms[i]
                            value = observe(db,source,ADDITIONAL_PROJECTION,identities)
                            require(value == observe(db,canonical,ADDITIONAL_PROJECTION,identities), (name,i))
                            results[i] = value
                            observed.append((name,i,value[0]))
                            (successes if value[0]=='00000' else failures).add(i)
                        state = snapshot(db,name)
                        replay(args.binary,path,[forms[i] for i in modeled],state,results)
                        if identities:
                            identity_guards(args.binary,path,forms,state,name=='identity')
                        if name=='identity':
                            restart_after_use(args.binary,path,forms,db)
                        if name=='notnull':
                            identity_handoff(args.binary,path,forms,state,db)
                        if name in PARTITIONS or name=='index':
                            guard = deepcopy(state)
                            del guard['relationAlterState']['relationships']['partitionKeys']
                            for item in typed(args.binary,path,[forms[i][1] for i in modeled],guard):
                                answer = item['static']
                                require(answer['status']=='unsupported' and
                                        answer['diagnostic']['code']=='relation_alter.coverage' and
                                        'outputRelationAlterState' not in answer, ('missing partition key',answer))
                finally:
                    if name=='space':
                        db.execute('DROP TABLESPACE witness_1')
    require(digest(observed)=='70ca856ab8b5873fb79b09f6d850fdbf8f60e9848b61fda5d6f94c41fcc5501f', ('additional native ALTER outcomes',digest(observed)))
    require(failures==set(forms) and successes==set(forms)-REFUSED.keys(),
            ('compact ALTER boundary',sorted(set(forms)-failures),sorted(successes^(set(forms)-REFUSED.keys()))))
    return len(observed)


def reviewed(binary, path):
    require(digest([OPTIONS,PROJECTION,CATALOGS]) ==
            'c5d24c41ebf51d47e1e133eb72376b71afda064f8a14302487194de4a8cff211', 'private fixture changed')
    inputs = probes() + probes(True)
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(set(ids)) == len(ids) == 234 and all(inputs[i]['mode'] == 'default' for i in ids), ids)
    texts = [inputs[i]['sql'] for i in ids]
    left = typed(binary, path, texts, WITNESS)
    pairs = [(i,sql,x['canonical']) for i,sql,x in zip(ids,texts,left,strict=True)]
    require(digest(pairs) == REVIEWED, ('unreviewed ALTER pairs',digest(pairs)))
    right = typed(binary, path, [c for _,_,c in pairs], WITNESS)
    for (i,sql,_),a,b in zip(pairs,left,right,strict=True):
        require(a['ast'] == b['ast'] and a['canonical'] == b['canonical'] and
                a['static'] == b['static'], (i,sql,a['static']))
    verify_compact(binary,path,pairs,left)
    generated(binary,path,pairs,left,108,{228,693,694,695})
    extra = typed(binary,path,[sql for sql,_ in CONTROLS],WITNESS)
    controls = [(i,sql,x['canonical']) for i,((sql,_),x) in enumerate(zip(CONTROLS,extra,strict=True))]
    require(digest(controls) == CONTROL_DIGEST, ('unreviewed ALTER controls',digest(controls)))
    require([x['static']['status'] for x in extra[-5:]] ==
            ['unsupported','unsupported','invalid','unsupported','unsupported'], 'storage option guards')
    absent = typed(binary,path,[sql for sql,_ in CONTROLS[-5:]],{'tables':[]})
    require([x['static']['diagnostic']['code'] for x in absent] ==
            ['alter.missing_table']*2 + ['relation_alter.storage'] + ['alter.missing_table']*2,
            ('storage target priority', [x['static'] for x in absent]))
    return pairs, controls


def compare(model, observation, case, checked=False, fresh=False):
    code,rows = observation
    if fresh:
        require(model['profile'] in {'sqlean-pg16-initial-catalog-v0.1','sqlean-pg16-initial-administration-v0.1'},
                (case,model['profile']))
    else:
        require(model['profile'] == PROFILE, (case,model['profile']))
    require(model['assurance'] == ('executable' if checked else 'declarative'), case)
    if code != '00000':
        require(model['status'] == ('rejected' if checked else 'invalid') and
                model['diagnostic']['code'] == 'postgresql.'+code and 'outputRelationAlterState' not in model,
                (case,code,model['status'],model.get('diagnostic')))
        return
    require(model['status'] == ('checked' if checked else 'valid') and model['externalConditions'] and
            model['evidence'] == ('checker-acceptance' if checked else 'declarative-derivation'),
            (case,model['status'],model.get('diagnostic')))
    if fresh:
        require(model['catalogUnchanged'] and model['skipped'] and rows == [[],[],[],[]], case)
        return
    after = model['outputRelationAlterState']
    links = after['relationships']
    actual = [after['relations'],links['tables'],links['indexes'],links['types']]
    if 'identitySlots' in links:
        actual.append(links['identitySlots'])
    require(actual == rows, (case,actual,rows))


def replay(binary,path,pairs,schema,observations):
    left = typed(binary,path,[s for _,s,_ in pairs],schema)
    right = typed(binary,path,[c for _,_,c in pairs],schema)
    for (i,sql,canonical),a,b in zip(pairs,left,right,strict=True):
        require(a['canonical'] == canonical == b['canonical'] and a['ast'] == b['ast'] and
                a['static'] == b['static'], ('rendering',i))
        compare(a['static'],observations[i],(i,sql),fresh=schema is None)
        compare(b['static'],observations[i],(i,canonical),fresh=schema is None)
        if schema is not None and observations[i][0] == '00000':
            after = a['static']['outputRelationAlterState']
            require(after['relationships']['environment'] ==
                    schema['relationAlterState']['relationships']['environment'], ('environment',i))
    if schema is None:
        return
    for i,sql,canonical in pairs:
        if i in {232,695,741,742,743,774,786,792,806,847,848,899,925,1012,1066,1121,1146,1379,1384,1394}:
            for text in (sql,canonical):
                for tier in ('contract','checked'):
                    proc = subprocess.run([binary,'--assurance',tier,'--schema',path],
                                          input=text,text=True,capture_output=True,timeout=30)
                    require(proc.returncode == (0 if observations[i][0]=='00000' else 1), (tier,text,proc.stdout[:300]))
                    compare(json.loads(proc.stdout),observations[i],(i,tier,text),checked=tier=='checked')


def guards(schema):
    """Remove one required fact at a time. Never infer absence from omission."""
    for key, i in [('roles',774), ('actors',939), ('heap',786), ('casts',1012), ('scan',792),
                   ('persistence',786), ('collations',925), ('environment',806), ('links',807)]:
        sample = deepcopy(schema)
        state = sample['relationAlterState']
        links = state['relationships']
        env = links['environment']
        if key == 'roles':
            env['roles'] = []
        elif key == 'actors':
            del links['environment']
        elif key == 'heap':
            env['independentHeaps'] = []
        elif key == 'casts':
            env['stockScalars'] = False
        elif key == 'scan':
            state['relations'][0]['empty'] = False
        elif key == 'persistence':
            links['tables'][0]['permanent'] = False
        elif key == 'collations':
            env['closedCollations'] = []
            env['collations'] = []
        elif key == 'environment':
            del links['environment']
        elif key == 'links':
            del state['relationships']
        yield i, sample


def guardrails(binary,path,pairs,schema):
    sources = {i:(s,c) for i,s,c in pairs}
    legacy = deepcopy(schema)
    del legacy['relationAlterState']['relationships']['environment']
    for item in typed(binary,path,sources[734],legacy):
        answer = item['static']
        require(answer['status']=='valid' and answer['outputRelationAlterState']==legacy['relationAlterState'],
                ('legacy no-op',answer))
    for i,sample in guards(schema):
        for item in typed(binary,path,sources[i],sample):
            answer = item['static']
            require(answer['status']=='unsupported' and answer['diagnostic']['code']=='relation_alter.coverage'
                    and 'outputRelationAlterState' not in answer, ('missing facts',i,answer))


def sequence(binary,path,pairs,schema,db):
    """Preserve a dropped attnum hole when a name is reused."""
    forms = {i:(s,c) for i,s,c in pairs}
    for index in (0,1):
        texts = [forms[i][index] for i in (806,786,792)]
        expected = []
        with db.transaction(force_rollback=True):
            for text in texts:
                db.execute(text)
                expected.append(('00000',db.execute(PROJECTION).fetchone()[0]))
        current = schema
        snapshots = []
        for text,actual in zip(texts,expected,strict=True):
            snapshots.append(current)
            answer, = typed(binary,path,[text],current)
            compare(answer['static'],actual,text)
            current = {'tables':[], 'relationAlterState':answer['static']['outputRelationAlterState']}
        require(current['relationAlterState']['relations'][0]['columns'][0]['ordinal']==2,'reused attnum')
        explicit = typed(binary,path,texts,{'statementContexts':snapshots})
        for answer,actual in zip(explicit,expected,strict=True):
            compare(answer['static'],actual,'explicit snapshots')
        # A shared snapshot still contains the original column at the ADD.
        shared = typed(binary,path,texts,schema)
        compare(shared[1]['static'],('42701',None),'shared snapshot')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'schema.json'
        pairs,controls = reviewed(args.binary,path)
        successes,failures = set(),set()
        counts = {}
        for name,setup in CATALOGS.items():
            with local_cluster(args.local_bin) as db:
                # This fixture alone precedes the rollback scope. A disposable
                # cluster per catalog is needed for the top-level rejection.
                if setup:
                    db.execute(setup)
                observations = {}
                for i,sql,canonical in pairs:
                    if i == 850:
                        observed = concurrent(db,sql,bool(setup))
                        require(observed == concurrent(db,canonical,bool(setup)), i)
                        observations[i] = observed
                with db.transaction(force_rollback=True):
                    db.execute(OPTIONS)
                    schema = snapshot(db)
                    for i,sql,canonical in pairs:
                        if i == 850:
                            continue
                        observed = observe(db,sql)
                        require(observed == observe(db,canonical), (i,name))
                        observations[i] = observed
                    require(digest(sorted((i,x[0]) for i,x in observations.items()))==RESULTS[name],
                            ('native first errors',name))
                    for i,(outcome,_) in observations.items():
                        (successes if outcome=='00000' else failures).add(i)
                    counts[name] = dict(sorted(Counter(x[0] for x in observations.values()).items()))
                    replay(args.binary,path,pairs,schema,observations)
                    if name == 'absent':
                        replay(args.binary,path,pairs,None,observations)
                        # IF EXISTS can skip a known missing target. An open
                        # name cannot establish that it is missing.
                        partial = deepcopy(schema)
                        partial['relationAlterState']['closedNames'].remove('witness_1')
                        forms = next((s,c) for i,s,c in pairs if i==228)
                        for view in typed(args.binary,path,forms,partial):
                            answer = view['static']
                            require(answer['status']=='unsupported' and
                                    answer['diagnostic']['code']=='relation_alter.coverage' and
                                    'outputRelationAlterState' not in answer, ('open name',answer))
                    if name == 'present':
                        extras = {}
                        for i,sql,canonical in controls:
                            observed = observe(db,sql)
                            require(observed[0]==CONTROLS[i][1] and observed==observe(db,canonical),
                                    (i,sql,observed))
                            extras[i] = observed
                        replay(args.binary,path,controls,schema,extras)
                        guardrails(args.binary,path,pairs,schema)
                        sequence(args.binary,path,pairs,schema,db)
        extra = extended(args,path,pairs,successes,failures)
    print(f'PASS: {len(REFUSED)} action refusals, {len(successes)} conditional alterations, '
          f'{extra} additional source/canonical catalog comparisons. '
          f'{len(pairs)} relation alteration pairs across fresh and three supplied snapshots, '
          f'{len(controls)} controls, guards and explicit handoff. {counts}')


if __name__ == '__main__':
    main()
