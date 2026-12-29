#!/usr/bin/env python3
"""Compare domain DDL and catalog transitions across PostgreSQL 16.15 snapshots."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_definitions_cli import DOMAIN_ROWS, projection
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes


# Default-mode production pairs. Each target name belongs to this disposable
# database, and both forms must match the review digest before execution.
RANGES = ((145,145), (945,983), (985,1000), (1002,1010), (1400,1410),
          (1412,1467), (1469,1484), (1486,1517), (1519,1557), (1559,1574),
          (1576,1583), (1585,1586), (1588,1592), (1618,1669), (1671,1686),
          (1688,1695), (1697,1718), (1720,1721), (1723,1728), (1733,1742),
          (1809,1816), (2059,2059), (4777,4777), (4779,4779), (4781,4781),
          (4785,4785), (18205,18205), (18207,18209))
REVIEWED = '81925dadbcb701a1ae02897c93c30451b7be37a7f63c5b84418f5fa68c8888d9'
SETUP = {'absent': None,
         'domain': 'CREATE DOMAIN public.witness_1 AS integer',
         'enum': "CREATE TYPE public.witness_1 AS ENUM ('existing')"}


def digest(rows):
    return hashlib.sha256(json.dumps(rows, separators=(',', ':')).encode()).hexdigest()


def snapshot(db):
    names = ['int4', '_int4', 'witness_1', '_witness_1', 'absent_cast']
    state, = db.execute("""SELECT jsonb_build_object(
        'temporarySchema', NULL, 'database', current_database(), 'actor', current_user,
        'superuser', rolsuper, 'ownedRoles', ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE')),
        'schemas', ARRAY(SELECT nspname FROM pg_namespace),
        'usableSchemas', ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
        'createSchemas', ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'CREATE')),
        'creationSchema', current_schema, 'searchPath', current_schemas(true),
        'stockScalars', NOT EXISTS(SELECT FROM pg_operator WHERE oid>=16384)
                   AND NOT EXISTS(SELECT FROM pg_cast WHERE oid>=16384))
        FROM pg_roles WHERE rolname=current_user AND pg_my_temp_schema()=0""").fetchone()
    require(state['stockScalars'] and state['searchPath'] == ['pg_catalog','public'], state)
    types, = db.execute("""SELECT jsonb_agg(jsonb_build_object(
        'id',jsonb_build_object('schema',n.nspname,'name',t.typname),
        'kind', t.typtype, 'array', CASE WHEN a.oid IS NOT NULL THEN
            jsonb_build_object('schema',an.nspname,'name',a.typname) END,
        'collation',NULL,'usable',has_type_privilege(t.oid,'USAGE')) ORDER BY t.oid)
        FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
        LEFT JOIN pg_type a ON a.oid=t.typarray LEFT JOIN pg_namespace an ON an.oid=a.typnamespace
        WHERE t.typname=ANY(%s) AND t.typcollation=0""", (names,)).fetchone()
    require(len(types) == db.execute("SELECT count(*) FROM pg_type WHERE typname=ANY(%s)", (names,)).fetchone()[0],
            "unexpected collatable type")
    collations, = db.execute("""SELECT jsonb_agg(jsonb_build_object('schema',nspname,'name',collname))
        FROM pg_collation JOIN pg_namespace ON pg_namespace.oid=collnamespace
        WHERE collencoding IN (-1,pg_char_to_encoding(current_setting('server_encoding')))""").fetchone()
    state.update(closedNames=names, types=types, closedRoutines=[], routines=[],
                 collations=collations, domains=[])
    rows, = db.execute(DOMAIN_ROWS).fetchone()
    for row in rows:
        require(row['id'] == {'schema':'public','name':'witness_1'} and row.pop('checks') == [], row)
        del row['array']
        state['domains'].append(dict(row, constraints=[], expressionChecks=[], values=[]))
    return {'tables':[], 'domainState':state}


def observe(db, sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            return '00000', db.execute(DOMAIN_ROWS).fetchone()[0]
    except psycopg.Error as exc:
        return exc.sqlstate, None


# Ordered first errors are independent of SQL spelling. The digest covers the
# production-pair index and SQLSTATE. Successful rows are compared in full.
RESULTS = {
    'absent': '600fc8bfb0e9a459da45d2e19ffad4049a97d565663aeadc2c0c5d93542c6c91',
    'domain': '5f225bace188859c25620c51234a3908694769c83e9f1bf32420294b8e9232e8',
    'enum': 'cb7246afc287da860ed503f4e301436e58902097f4fdb1daf949b6fbf7285983',
}
PROFILE = 'sqlean-pg16-domain-definitions-v0.1'


def typed(binary, path, texts, schema):
    opts = []
    if schema is not None:
        path.write_text(json.dumps(schema))
        opts = ['--schema', path]
    per_statement = schema is not None and 'statementContexts' in schema
    records = []
    batch = len(texts) if per_statement else 64
    for i in range(0, len(texts), batch):
        part = texts[i:i+batch]
        sql = ';\n'.join(x.removesuffix(';') for x in part)
        run = subprocess.run([binary, '--postgres-typed', *opts], text=True, capture_output=True,
                             input=sql, timeout=60)
        require(run.returncode == 0, (run.stderr, run.stdout[:300]))
        view = json.loads(run.stdout)
        require(view['status'] == 'typed' and view['staticValidity'] == 'per-statement' and
                view['contextMode'] == ('per-statement' if per_statement else 'shared-snapshot') and
                len(view['statements']) == len(part), (view.keys(), i))
        records.extend(view['statements'])
    return records


def reviewed(binary, path):
    inputs = probes() + probes(True)
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(set(ids)) == len(ids) == 383 and all(inputs[i]['mode'] == 'default' for i in ids), ids)
    texts = [inputs[i]['sql'] for i in ids]
    left = typed(binary, path, texts, {'tables':[]})
    pairs = [(str(i),sql,x['canonical']) for i,sql,x in zip(ids,texts,left,strict=True)]
    require(digest(pairs) == REVIEWED, ('unreviewed domain probes', digest(pairs)))
    right = typed(binary, path, [c for _,_,c in pairs], {'tables':[]})
    from check_domain_transitions_cli import prerequisites
    closed = []
    for (i,sql,_),a,b in zip(pairs,left,right,strict=True):
        row = prerequisites(i, a['static'])
        contract = row['staticContract']
        require(a['ast'] == b['ast'] and a['canonical'] == b['canonical'] and
                a['static'] == b['static'] and row['status'] == contract['status'] and
                contract['kind'] == 'type-prerequisites' and 'outputDomainState' not in row, (i,sql,row))
        if row['status'] == 'unsupported':
            require(row['diagnostic']['code'] == 'domain.catalog' and
                    contract['resolution'] == 'registration' and 'refutation' not in row, row)
            closed.append((i,'pending',False))
        else:
            require(row['status'] == 'invalid' and row['refutation'] == 'all-domain-catalogs' and
                    contract['resolution'] == 'catalog-independent-refutation', row)
            closed.append((i,row['diagnostic']['code'],contract['markerExcludesTyping']))
    require(digest(closed) == 'be27c9f4e544fe00a6c07dc69ed82f1a70192308f09eaf602464974c298e8047',
            ('domain prerequisites drift', digest(closed)))
    return pairs


def compare(answer, native, where, checked=False):
    code, rows = native
    require(answer['profile'] == PROFILE and
            answer['assurance'] == ('executable' if checked else 'declarative'),
            (where, answer['profile']))
    if code == '00000':
        require(answer['status'] == ('checked' if checked else 'valid') and
                answer['evidence'] == ('checker-acceptance' if checked else 'declarative-derivation') and
                answer['externalConditions'] and 'outputDomainState' in answer,
                (where, answer['status'], answer.get('diagnostic')))
        actual = json.loads(json.dumps(projection(answer['outputDomainState'])))
        require(actual == rows, (where, actual, rows))
    else:
        require(answer['status'] == ('rejected' if checked else 'invalid') and
                answer['diagnostic']['code'] == 'postgresql.' + code and 'outputDomainState' not in answer,
                (where, code, answer['status'], answer.get('diagnostic')))


def replay(binary, path, pairs, schema, observations):
    left = typed(binary, path, [s for _,s,_ in pairs], schema)
    right = typed(binary, path, [c for _,_,c in pairs], schema)
    for (i,sql,canonical),a,b in zip(pairs,left,right,strict=True):
        require(a['canonical'] == canonical == b['canonical'] and a['ast'] == b['ast'] and
                a['static'] == b['static'], ('rendering', i))
        compare(a['static'], observations[i], (i,sql))
        compare(b['static'], observations[i], (i,canonical))
    return {i:a['static'] for (i,_,_),a in zip(pairs,left,strict=True)}


# These exercise transformation order beyond the generated shortest contexts.
DEFAULTS = [
    ('DEFAULT::absent_cast', '42704'),
    ('DEFAULT::missing_schema.t', '3F000'),
    ('DEFAULT::public.witness_1', '42601'),
    ('DEFAULT COLLATE missing', '42601'),
    ('no_column', '0A000'),
    ('VALUE', '0A000'),
    ('DEFAULT AT TIME ZONE missing_zone', '0A000'),
    ('missing_zone AT TIME ZONE DEFAULT', '42601'),
    ('DEFAULT = ANY (SELECT 1)', '0A000'),
    ('DEFAULT = ANY (ARRAY[1])', '42601'),
    ('DEFAULT IN (SELECT 1)', '0A000'),
    ('DEFAULT IN (1)', '42601'),
    ('(SELECT 1)', '0A000'),
    ('ARRAY(SELECT 1)', '0A000'),
    ('EXISTS (SELECT 1)', '0A000'),
    ('DEFAULT + (SELECT 1)', '42601'),
    ('(SELECT 1) + DEFAULT', '0A000'),
    ('DEFAULT + absent', '42601'),
    ('absent + DEFAULT', '0A000'),
    ('ARRAY[DEFAULT]', '42601'),
    ('pg_catalog.length(DEFAULT)', '42601'),
    ('COALESCE(DEFAULT, 2)', '42601'),
    ('NULLIF(DEFAULT, 2)', '42601'),
    ('DEFAULT || missing', '42601'),
    ('1 + (DEFAULT::absent_cast)', '42704'),
    ('DEFAULT::int[]', '42601'),
    ('DEFAULT::absent_cast[]', '42704'),
    ('DEFAULT::public.witness_1[]', '42601'),
]
CONTROLS = [('ALTER DOMAIN public.witness_1 SET DEFAULT ' + e, code) for e,code in DEFAULTS] + [
    ('ALTER DOMAIN public.witness_1 ADD CHECK (DEFAULT::absent_cast)', '42704'),
    ('ALTER DOMAIN public.witness_1 ADD CHECK (DEFAULT::missing_schema.t)', '3F000'),
    ('ALTER DOMAIN public.witness_1 ADD CHECK (DEFAULT::public.witness_1)', '42601'),
    ('ALTER DOMAIN public.witness_1 ADD CHECK (DEFAULT IN (SELECT 1))', '0A000'),
    ('ALTER DOMAIN public.witness_1 ADD CHECK (DEFAULT IN (1))', '42601'),
]
CONTROL_DIGEST = 'ae9df7dbc72106185d2b0648518af53c14278b5082451068191a669b55bc4d04'


def controls(binary, path, db, schema):
    rendered = typed(binary, path, [s for s,_ in CONTROLS], schema)
    pairs = [(i,sql,x['canonical']) for i,((sql,_),x) in enumerate(zip(CONTROLS,rendered,strict=True))]
    require(digest(pairs) == CONTROL_DIGEST, ('unreviewed controls', digest(pairs)))
    expected = {}
    for i,sql,canonical in pairs:
        expected[i] = CONTROLS[i][1], None
        for s in (sql, canonical):
            actual = observe(db, s)
            require(actual == expected[i], (i,s,expected[i],actual))
    replay(binary, path, pairs, schema, expected)


def assurance(binary, path, schema, sql, observed):
    path.write_text(json.dumps(schema))
    for level in ['contract', 'checked']:
        run = subprocess.run([binary,'--assurance',level,'--schema',path],
                             text=True,capture_output=True,input=sql,timeout=30)
        require(run.returncode == (0 if observed[0] == '00000' else 1), (level,sql,run.stdout[:300]))
        compare(json.loads(run.stdout), observed, (level,sql), checked=level=='checked')


def guardrails(binary, path, schema, pairs):
    state = schema['domainState']
    inputs = {i:sql for i,sql,_ in pairs}
    for change, text in [
            ({'closedNames':[]}, inputs['949']),
            ({'domains':[]}, inputs['949']),
            ({'stockScalars':False}, inputs['945']),
            ({'closedNames':['witness_1']}, CONTROLS[0][0]),
            ({'types':state['types'] * 2}, inputs['949'])]:
        view, = typed(binary, path, [text], dict(schema, domainState={**state, **change}))
        st = view['static']
        require(st['status'] == 'unsupported' and st['diagnostic']['code'] == 'domain.coverage'
                and 'outputDomainState' not in st, (text,st['status'],st.get('diagnostic')))


def sequence(binary, path, db, pairs, absent, created):
    """Explicit snapshot handoff. Rejected statements have no successor."""
    forms = {i:(s,c) for i,s,c in pairs}
    for index in [0,1]:
        texts = [forms[i][index] for i in ['1400','945','949','1400']]
        with db.transaction(force_rollback=True):
            expected = []
            for s in texts[:2]:
                db.execute(s)
                expected.append(('00000', db.execute(DOMAIN_ROWS).fetchone()[0]))
            expected.extend(observe(db,s) for s in texts[2:])
            require([c for c,_ in expected] == ['00000','00000','42601','42710'] and
                    db.execute(DOMAIN_ROWS).fetchone()[0] == expected[1][1], 'native handoff')
        before = {'statementContexts':[absent, created]}
        first,second = typed(binary,path,texts[:2],before)
        require(first['static']['outputDomainState'] == created['domainState'], 'CREATE successor')
        changed = {'tables':[], 'domainState':second['static']['outputDomainState']}
        contexts = {'statementContexts':[absent, created, changed, changed]}
        for view,sql,actual in zip(typed(binary,path,texts,contexts),texts,expected,strict=True):
            compare(view['static'], actual, ('handoff',sql))
        # A shared snapshot never implies sequential execution of earlier DDL.
        shared = typed(binary,path,texts[:2],absent)
        compare(shared[0]['static'], expected[0], 'shared CREATE')
        compare(shared[1]['static'], ('42704',None), 'shared ALTER')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--binary', type=Path, default=EXE)
    parser.add_argument('--local-bin', type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / 'snapshot.json'
        pairs = reviewed(args.binary, path)
        snapshots, accepted, counts = {}, {}, {}
        with local_cluster(args.local_bin) as db:
            for name,setup in SETUP.items():
                with db.transaction(force_rollback=True):
                    if setup:
                        db.execute(setup)
                    schema = snapshots[name] = snapshot(db)
                    observed = {}
                    for i,sql,canonical in pairs:
                        left = observe(db,sql)
                        right = observe(db,canonical)
                        require(left == right, (name,i,sql,left,right))
                        observed[i] = left
                    require(digest([(i,x[0]) for i,x in observed.items()]) == RESULTS[name],
                            ('native first errors', name))
                    counts[name] = dict(sorted(Counter(x[0] for x in observed.values()).items()))
                    reports = replay(args.binary, path, pairs, schema, observed)
                    accepted[name] = {i:{'tables':[], 'domainState':r['outputDomainState']}
                                      for i,r in reports.items() if r['status']=='valid'}
                    if name == 'absent':
                        replay(args.binary, path, pairs, None, observed)
                    if name == 'domain':
                        controls(args.binary, path, db, schema)
                        guardrails(args.binary, path, schema, pairs)
                    for i,sql,canonical in pairs:
                        if i in {'945','949','999','1400','18205'}:
                            for s in (sql,canonical):
                                assurance(args.binary,path,schema,s,observed[i])
            sequence(args.binary,path,db,pairs,snapshots['absent'],accepted['absent']['1400'])
    print(f'PASS: {len(pairs)} domain pairs across fresh and three supplied snapshots, '
          f'{len(CONTROLS)} precedence controls, missing inventory guards and explicit handoff. {counts}')


if __name__ == '__main__':
    main()
