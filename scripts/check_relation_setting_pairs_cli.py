#!/usr/bin/env python3
"""ALTER relation setting witnesses across PostgreSQL 16.15 catalog snapshots."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_closed_alter_cli import WITNESS, generated
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_relation_production_pairs_cli import digest
from check_relation_settings_cli import PROFILE, SNAP


RANGES = ((36,36),(225,226),(231,231),(235,240),(243,244),(686,689),(700,700),
          (702,702),(708,708),(710,710),(712,712),(714,714),(716,716),(718,718),
          (722,725),(735,736),(739,740),(754,754),(757,769),(779,783),(785,785),
          (795,796),(799,800),(814,814),(817,829),(839,843),(869,876),(883,890),
          (942,944),(1392,1393),(1395,1396))
REVIEWED = 'e4f85def265f23105d5efbee3207f69e85e6f33472e0cc0893a417582cb4f5f2'
PROJECTION = SNAP.replace("WHERE n.nspname='app'", "WHERE n.nspname='public'")
INDEX = "CREATE UNIQUE INDEX fixture_ident ON public.witness_1(witness_1)"
CATALOGS = {
    'absent': [],
    'present': ['CREATE TABLE public.witness_1(witness_1 integer)'],
    'other': ['CREATE TABLE public.witness_1(different integer)'],
    'indexed': ['CREATE TABLE public.witness_1(witness_1 text NOT NULL)', INDEX],
    'unlogged': ['CREATE UNLOGGED TABLE public.witness_1(witness_1 integer NOT NULL)', INDEX],
    'sequence': ['CREATE SEQUENCE public.witness_1'],
    'index': ['CREATE TABLE public.second_heap(n integer)',
              'CREATE INDEX witness_1 ON public.second_heap(n)'],
    'view': ['CREATE VIEW public.witness_1 AS SELECT 1::integer AS witness_1'],
    'matview': ['CREATE MATERIALIZED VIEW public.witness_1 AS SELECT 1::integer AS witness_1 WITH NO DATA'],
    'owned': ['CREATE TABLE public.second_heap(k integer)',
              'CREATE SEQUENCE public.witness_1 OWNED BY public.second_heap.k'],
    'identity': ['CREATE TABLE public.witness_1(witness_1 integer GENERATED ALWAYS AS IDENTITY '
                 '(SEQUENCE NAME public.fixture_seq))', INDEX],
    'automatic': ['CREATE UNLOGGED TABLE public.witness_1(witness_1 integer NOT NULL)',
                  'CREATE UNLOGGED SEQUENCE public.fixture_seq OWNED BY public.witness_1.witness_1', INDEX],
}
LINKS = """SELECT coalesce(jsonb_agg(jsonb_build_object('schema',n.nspname,'table',t.relname,
          'column',d.refobjsubid,'sequence',s.relname,'dependency',d.deptype)
          ORDER BY s.relname COLLATE "C"),'[]')
          FROM pg_depend d JOIN pg_class s ON s.oid=d.objid JOIN pg_class t ON t.oid=d.refobjid
          JOIN pg_namespace n ON n.oid=s.relnamespace AND n.oid=t.relnamespace
          WHERE d.classid='pg_class'::regclass AND d.refclassid=d.classid AND d.deptype IN ('i','a')
          AND n.nspname='public' AND s.relkind='S' AND d.refobjsubid>0"""


def relations(db):
    return db.execute(PROJECTION).fetchone()[0] or []


def snapshot(db):
    state, = db.execute("""SELECT jsonb_build_object(
        'database',current_database(), 'searchPath',current_schemas(true),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
        'superuser',rolsuper, 'lz4',(SELECT setting LIKE '%--with-lz4%' FROM pg_config WHERE name='CONFIGURE'))
        FROM pg_roles WHERE rolname=current_user""").fetchone()
    require(state['searchPath']==['pg_catalog','public'] and state['lz4'],state)
    rows = relations(db)
    closed = {'witness_1','fixture_ident','absent_index','second_ident','second_heap'}
    state.update(closedNames=sorted(closed | {r['name'] for r in rows}),relations=rows)
    links, = db.execute(LINKS).fetchone()
    if links:
        state['sequenceLinks'] = links
    require(all(not r['triggers'] and all(rule['name']=='_RETURN' for rule in r['rules']) and not r['published'] and
                r['kind'] in ('r','i','S','m','v') and r['owned'] for r in state['relations']),
            'nonisolated or protected objects')
    return {'tables':[], 'relationSettings':state}


def observe(db,sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            return '00000', relations(db)
    except psycopg.Error as exc:
        return exc.sqlstate, None


RESULTS = {
    'absent': '4f8fde22b6eb5d2348c75d40769d101379c293aba4571eff6668b797ab0bb7ca',
    'present': '6563dd1ee4dbb95c46d1d63672e164337b4fb22987c9b6307b9fdbda4de589a0',
    'other': 'a86064ff1f466634e674e7d21b9d32bf048fbf274c4002659a12757b7e35f5de',
    'indexed': '605af899ad8cf7b6fb7963ab8aca755db76cfce3c4e9268817ef6455ecc39919',
    'unlogged': 'ae2f8058696ff5760258875f9f15ff66a25c67514abda8f7e44f88a55fd51ef7',
    'sequence': '37d842ea088b829a1a40b451970926048276231d6871b0e1bb1423a0c5fc9fd1',
    'index': '7dd0b10dc761d72230d78ac93e72a40d8280d71fec954e2d29877fe1dbb09170',
    'view': 'f7c58f66170c9e71e6ede233ac25bf6e2c6d6f29ba73e87a7b0755026f397777',
    'matview': '7a94b8a45e1f4f32cf4eb79f726204e6c70b4844eeba2d709a558f38e1c93d7c',
    'owned': '37d842ea088b829a1a40b451970926048276231d6871b0e1bb1423a0c5fc9fd1',
    'identity': '6563dd1ee4dbb95c46d1d63672e164337b4fb22987c9b6307b9fdbda4de589a0',
    'automatic': 'ae2f8058696ff5760258875f9f15ff66a25c67514abda8f7e44f88a55fd51ef7',
}
OTHER_HEAP = ['CREATE TABLE public.second_heap(n integer NOT NULL)',
              'CREATE UNIQUE INDEX second_ident ON public.second_heap(n)']
# Initial permanent and unlogged outcomes for the same command.
CONTROLS = [
    ('ALTER TABLE public.witness_1 REPLICA IDENTITY USING INDEX absent_index', '42704', '42704'),
    ('ALTER TABLE public.witness_1 REPLICA IDENTITY USING INDEX fixture_ident', '00000', '00000'),
    ('ALTER TABLE public.witness_1 REPLICA IDENTITY USING INDEX second_heap', '42809', '42809'),
    ('ALTER TABLE public.witness_1 REPLICA IDENTITY USING INDEX second_ident', '42809', '42809'),
    ('ALTER TABLE public.witness_1 SET LOGGED, REPLICA IDENTITY USING INDEX fixture_ident', '00000', '00000'),
    ('ALTER TABLE public.witness_1 SET UNLOGGED, REPLICA IDENTITY USING INDEX fixture_ident', '00000', '00000'),
    ('ALTER TABLE public.witness_1 SET LOGGED, SET UNLOGGED', '00000', '0A000'),
    ('ALTER TABLE public.witness_1 SET UNLOGGED, SET LOGGED', '0A000', '00000'),
    ('ALTER TABLE public.witness_1 SET LOGGED, SET LOGGED', '00000', '0A000'),
    ('ALTER TABLE public.witness_1 SET UNLOGGED, SET UNLOGGED', '0A000', '00000'),
    ('ALTER TABLE public.witness_1 SET LOGGED, ALTER witness_1 SET STATISTICS 300', '00000', '00000'),
    ('ALTER TABLE public.witness_1 SET LOGGED, ALTER witness_1 SET STORAGE EXTENDED', '0A000', '0A000'),
    ('ALTER SEQUENCE public.fixture_seq SET UNLOGGED', '00000', '00000'),
    ('ALTER TABLE public.witness_1 SET LOGGED', '00000', '00000'),
    ('ALTER SEQUENCE public.fixture_seq SET LOGGED', '00000', '00000'),
    ('ALTER TABLE public.witness_1 SET UNLOGGED', '00000', '00000'),
]
FIXTURES = 'a8925e4eb90cf5acad2c5eb20ea10ee60af77b9f5d8cc673f3cc5e1240badc86'
EXTRA = '59dc65e7273b387360246162465f1d57c60f452dbfd88123dac61629572f228c'


# The first group cannot succeed for any registered relation kind. The
# second group can succeed only by skipping an absent IF EXISTS target.
EXCLUDED = {36,237,239,243,700,712,716,722,723,796,886,890,1392,1393,1395,1396}
ABSENT_ONLY = {231,238,240,244,702,714,718,724,725}
KINDS = '11ecdf325ec67c4bf1beb4b8f6aac86ac0788a87ee46cb456d9f022c1ebd7caa'


def requirement(binary,path,i,sql,answer):
    blocked = i in EXCLUDED
    status = 'invalid' if blocked else 'unsupported'
    diagnostic = 'relation_settings.impossible' if blocked else 'relation_settings.catalog'
    resolution = ('catalog-independent-refutation' if blocked else
                  'absence-only' if i in ABSENT_ONLY else 'lookup')
    contract = answer['staticContract']
    require(answer['status']==status==contract['status'] and answer['profile']==PROFILE and
            answer['diagnostic']['code']==diagnostic and answer['evidence']=='none' and
            answer.get('refutation')==('relation-settings' if blocked else None) and
            'outputRelationSettings' not in answer and contract['kind']=='relation-setting-prerequisites' and
            contract['resolution']==resolution and contract['stage']=='catalog-check' and
            contract['name']=='witness_1' and contract['ifExists']==('IF EXISTS' in sql) and
            bool(contract['eligibleKinds'])==(resolution=='lookup') and contract['conditions'] and
            contract['obligations']==[{'field':'relationSettings','type':'RelationSettingsContract.State'}],
            (i,sql,answer))
    if i in {36,225,226,231,736,795,796,886,890}:
        run = subprocess.run([binary,'--assurance','checked','--schema',path],input=sql,
                             text=True,capture_output=True,timeout=30)
        checked = json.loads(run.stdout)
        require(run.returncode==(1 if blocked else 3) and
                checked['status']==('rejected' if blocked else 'unsupported') and
                checked['diagnostic']['code']==diagnostic and checked['staticContract']==contract and
                'outputRelationSettings' not in checked, (i,sql,checked))
    return contract


def reviewed(binary,path):
    require(digest([PROJECTION,CATALOGS,LINKS,OTHER_HEAP])==FIXTURES, 'settings fixture changed')
    inputs = probes()+probes(True)
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(set(ids))==len(ids)==98 and all(inputs[i]['mode']=='default' for i in ids),ids)
    texts = [inputs[i]['sql'] for i in ids]
    source = typed(binary,path,texts,WITNESS)
    pairs = [(i,sql,x['canonical']) for i,sql,x in zip(ids,texts,source,strict=True)]
    require(digest(pairs)==REVIEWED, ('unreviewed settings',digest(pairs)))
    printed = typed(binary,path,[c for _,_,c in pairs],WITNESS)
    contracts = {}
    for (i,sql,c),a,b in zip(pairs,source,printed,strict=True):
        require(a['ast']==b['ast'] and a['canonical']==b['canonical'] and a['static']==b['static'],
                (i,sql,a['static']))
        contracts[i] = requirement(binary,path,i,sql,a['static'])
        requirement(binary,path,i,c,b['static'])
    require(EXCLUDED | ABSENT_ONLY <= contracts.keys() and
            digest([(i,r['eligibleKinds'],r['actions']) for i,r in contracts.items()])==KINDS,
            'relation setting requirements changed')
    generated(binary,path,pairs,source,69,{226,688,689})
    extra = typed(binary,path,[s for s,_,_ in CONTROLS],{'tables':[]})
    controls = [(i,s,x['canonical']) for i,((s,_,_),x) in enumerate(zip(CONTROLS,extra,strict=True))]
    require(digest(controls)==EXTRA, ('unreviewed settings controls',digest(controls)))
    return pairs,controls,contracts


def compare(answer, observed, schema, case, checked=False):
    code,rows = observed
    profile = 'sqlean-pg16-initial-catalog-v0.1' if schema is None else PROFILE
    require(answer['profile']==profile and answer['assurance']==('executable' if checked else 'declarative'),
            (case,answer['profile']))
    if code != '00000':
        require(answer['status']==('rejected' if checked else 'invalid') and
                answer['diagnostic']['code']=='postgresql.'+code and 'outputRelationSettings' not in answer,
                (case,code,answer['status'],answer.get('diagnostic')))
        return
    require(answer['status']==('checked' if checked else 'valid') and answer['externalConditions'] and
            answer['evidence']==('checker-acceptance' if checked else 'declarative-derivation'),
            (case,answer['status'],answer.get('diagnostic')))
    if schema is None:
        require(answer['catalogUnchanged'] and answer['skipped'] and not rows,case)
        return
    expected = {**schema['relationSettings'],'relations':rows}
    require(answer['outputRelationSettings']==expected, (case,answer['outputRelationSettings'],expected))


def replay(binary,path,pairs,schema,observations,tiers=()):
    left = typed(binary,path,[s for _,s,_ in pairs],schema)
    right = typed(binary,path,[c for _,_,c in pairs],schema)
    for (i,s,c),a,b in zip(pairs,left,right,strict=True):
        require(a['canonical']==b['canonical']==c and a['ast']==b['ast'] and
                a['static']==b['static'], ('rendering',i))
        compare(a['static'],observations[i],schema,s)
        compare(b['static'],observations[i],schema,c)
        if i in tiers:
            for sql in (s,c):
                for tier in ('contract','checked'):
                    run = subprocess.run([binary,'--assurance',tier,'--schema',path],input=sql,
                                         text=True,capture_output=True,timeout=30)
                    require(run.returncode==(0 if observations[i][0]=='00000' else 1),(tier,sql,run.stdout[:300]))
                    compare(json.loads(run.stdout),observations[i],schema,(tier,sql),checked=tier=='checked')


def guards(schema):
    # Each sample omits a different fact. In particular, a sequence's name
    # or a matching physical row alone cannot establish its owning column.
    for key,i in [('index',15),('keys',15),('owner',15),('closed',0)]:
        sample = deepcopy(schema)
        state = sample['relationSettings']
        if key=='index':
            state['relations'] = [r for r in state['relations'] if r['name']!='fixture_ident']
        elif key=='keys':
            heap, = [r for r in state['relations'] if r['name']=='witness_1']
            heap['indexes'][0]['keys'] = [0]
        elif key=='owner':
            del state['sequenceLinks']
        elif key=='closed':
            state['closedNames'].remove('absent_index')
        yield i,sample


def check_guards(binary,path,schema,controls):
    for i,sample in guards(schema):
        for item in typed(binary,path,controls[i][1:],sample):
            a = item['static']
            require(a['status']=='unsupported' and a['diagnostic']['code']=='relation_settings.scope' and
                    'outputRelationSettings' not in a, (i,a))
    malformed = deepcopy(schema)
    malformed['relationSettings']['sequenceLinks'][0]['column'] = 9999
    for item in typed(binary,path,controls[15][1:],malformed):
        a = item['static']
        require(a['status']=='invalid' and a['diagnostic']['code']=='relation_settings.catalog' and
                'outputRelationSettings' not in a,a)


def handoff(binary,path,db,schema,controls):
    # The first change targets just the sequence. SET LOGGED on the already
    # permanent owner leaves that choice intact. A real table rewrite later
    # in the script must change both the index and the owned sequence.
    for form in (1,2):
        texts = [controls[i][form] for i in (12,13,14,15,13)]
        with db.transaction(force_rollback=True):
            expected = []
            for sql in texts:
                db.execute(sql)
                expected.append(('00000',relations(db)))
        snapshots = []
        current = schema
        for sql,observed in zip(texts,expected,strict=True):
            snapshots.append(current)
            view, = typed(binary,path,[sql],current)
            compare(view['static'],observed,current,sql)
            current = {'tables':[], 'relationSettings':view['static']['outputRelationSettings']}
        script = typed(binary,path,texts,{'statementContexts':snapshots})
        for item,sample,observed in zip(script,snapshots,expected,strict=True):
            compare(item['static'],observed,sample,'explicit handoff')
        shared = typed(binary,path,texts,schema)
        compare(shared[1]['static'],('00000',schema['relationSettings']['relations']),schema,'shared snapshot')
        require(shared[1]['static']!=script[1]['static'],'a shared snapshot consumed the sequence change')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'schema.json'
        pairs,controls,contracts = reviewed(args.binary,path)
        totals = Counter()
        with local_cluster(args.local_bin) as db:
            for name,setup in CATALOGS.items():
                with db.transaction(force_rollback=True):
                    for sql in setup:
                        db.execute(sql)
                    schema = snapshot(db)
                    observations = {}
                    for i,sql,canonical in pairs:
                        outcome = observe(db,sql)
                        require(outcome==observe(db,canonical),(name,i,sql))
                        success = outcome[0]=='00000'
                        if i in EXCLUDED:
                            require(not success, (name,i,sql))
                        if i in ABSENT_ONLY:
                            require(success==(name=='absent'), (name,i,sql,outcome[0]))
                        if success and name!='absent':
                            row, = [r for r in schema['relationSettings']['relations'] if r['name']=='witness_1']
                            require(row['kind'] in contracts[i]['eligibleKinds'], (name,i,sql,row['kind']))
                        observations[i] = outcome
                    require(digest([(i,x[0]) for i,x in observations.items()])==RESULTS[name],
                            ('settings first errors',name))
                    totals.update(x[0] for x in observations.values())
                    tiers = {225,757,817,944} if name in {'unlogged','sequence','identity','matview'} else set()
                    replay(args.binary,path,pairs,schema,observations,tiers)
                    if name == 'absent':
                        replay(args.binary,path,pairs,None,observations)
                        partial = deepcopy(schema)
                        partial['relationSettings']['closedNames'].remove('witness_1')
                        forms = next((s,c) for i,s,c in pairs if i==226)
                        for item in typed(args.binary,path,forms,partial):
                            answer = item['static']
                            require(answer['status']=='unsupported' and
                                    answer['diagnostic']['code']=='relation_settings.scope' and
                                    'outputRelationSettings' not in answer, ('open name',answer))
                    if name in {'identity','automatic'}:
                        for sql in OTHER_HEAP:
                            db.execute(sql)
                        schema = snapshot(db)
                        extras = {}
                        for i,sql,canonical in controls:
                            outcome = observe(db,sql)
                            require(outcome[0]==CONTROLS[i][1 if name=='identity' else 2] and
                                    outcome==observe(db,canonical),(name,sql,outcome))
                            extras[i] = outcome
                        replay(args.binary,path,controls,schema,extras,{0,1,3,12})
                        if name == 'identity':
                            check_guards(args.binary,path,schema,controls)
                            handoff(args.binary,path,db,schema,controls)
    print(f'PASS: {len(pairs)} relation settings pairs over {len(CATALOGS)} supplied catalogs and fresh, '
          f'{len(controls)} controls, guards and sequence handoff. {dict(sorted(totals.items()))}')


if __name__ == '__main__':
    main()
