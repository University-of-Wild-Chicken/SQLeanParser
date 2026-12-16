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

from check_alter_productions_cli import PROJECTION
from check_assurance_cli import EXE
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


def snapshot(db):
    rels,tables,indexes,types = db.execute(PROJECTION).fetchone()[0]
    state, = db.execute("""SELECT jsonb_build_object('database',current_database(),
        'schemas',ARRAY(SELECT nspname FROM pg_namespace),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
        'searchPath',current_schemas(true),'tablespaces',ARRAY(SELECT spcname FROM pg_tablespace),
        'writableSpaces',ARRAY(SELECT spcname FROM pg_tablespace WHERE has_tablespace_privilege(oid,'CREATE')),
        'defaultSpace',(SELECT spcname FROM pg_database JOIN pg_tablespace ON dattablespace=pg_tablespace.oid
                         WHERE datname=current_database()),
        'methods',ARRAY(SELECT amname FROM pg_am WHERE amtype='t'),'superuser',rolsuper)
        FROM pg_roles WHERE rolname=current_user""").fetchone()
    require(state['searchPath']==['pg_catalog','public'] and 'witness_1' not in state['tablespaces'] and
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
    require(env['stockScalars'] and len(env['independentHeaps']) == len(rels)
            and 'witness_1' not in env['roles'] and not indexes, env)
    if rels:
        require(db.execute("SELECT NOT EXISTS(TABLE public.witness_1)").fetchone()==(True,), 'heap contains data')
    state.update(closedNames=['witness_1'],relations=rels,
                 relationships=dict(tables=tables,indexes=indexes,types=types,
                                    closedTypes=['witness_1'],environment=env))
    return {'tables':[], 'relationAlterState':state}


def observe(db, sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            return '00000', db.execute(PROJECTION).fetchone()[0]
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
]
CONTROL_DIGEST = 'add950c6c4d0d78e2c04d4389e6cd9326a33b76cb02806dae9c0c54e0e050bf1'
RESULTS = {
    'absent': '66cfd7e638fce68b977b58f023415402dd47ceb19a2cb504ae0475bd71114c67',
    'present': 'f4f8904846be1dadcbfbbdfe4a139cfd87a201819c848d871d86681909b9a7a5',
    'other': '297d151199ffaae3daaa61536fa0c98b03eb65b6be1985191c9009818c6fbd47',
}


def reviewed(binary, path):
    require(digest([OPTIONS,PROJECTION,CATALOGS]) ==
            'c5d24c41ebf51d47e1e133eb72376b71afda064f8a14302487194de4a8cff211', 'private fixture changed')
    inputs = probes() + probes(True)
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(set(ids)) == len(ids) == 234 and all(inputs[i]['mode'] == 'default' for i in ids), ids)
    texts = [inputs[i]['sql'] for i in ids]
    left = typed(binary, path, texts, {'tables':[]})
    pairs = [(i,sql,x['canonical']) for i,sql,x in zip(ids,texts,left,strict=True)]
    require(digest(pairs) == REVIEWED, ('unreviewed ALTER pairs',digest(pairs)))
    right = typed(binary, path, [c for _,_,c in pairs], {'tables':[]})
    for (i,sql,_),a,b in zip(pairs,left,right,strict=True):
        require(a['ast'] == b['ast'] and a['canonical'] == b['canonical'] and
                a['static'] == b['static'] and a['static']['status'] == 'unsupported' and
                a['static']['diagnostic']['code'] == 'relation_alter.catalog' and
                'outputRelationAlterState' not in a['static'], (i,sql,a['static']))
    extra = typed(binary,path,[sql for sql,_ in CONTROLS],{'tables':[]})
    controls = [(i,sql,x['canonical']) for i,((sql,_),x) in enumerate(zip(CONTROLS,extra,strict=True))]
    require(digest(controls) == CONTROL_DIGEST, ('unreviewed ALTER controls',digest(controls)))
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
        if i in {695,774,786,792,806,925,1012,1066,1379,1394}:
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
    print(f'PASS: {len(pairs)} relation alteration pairs across fresh and three supplied snapshots, '
          f'{len(controls)} controls, guards and explicit handoff. {counts}')


if __name__ == '__main__':
    main()
