#!/usr/bin/env python3
"""PostgreSQL 16.15 COPY options, permissions and protocol comparisons."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from pathlib import Path
import json
import re
import struct
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_copy_cli import CATALOG, PROFILE
from check_copy_targets_cli import missing
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes


def setup(db):
    db.execute("""CREATE ROLE copy_reader;
        CREATE TABLE dummy(i integer);
        INSERT INTO dummy VALUES (8);
        CREATE TABLE witness_1(witness_1 integer DEFAULT 7);
        INSERT INTO witness_1 VALUES (1), (2);
        GRANT SELECT ON dummy, witness_1 TO copy_reader;
        GRANT INSERT, UPDATE, DELETE ON witness_1 TO copy_reader;""")


def prepare(db,mode):
    if mode=='absent':
        db.execute('DROP TABLE witness_1')
    elif mode=='fresh':
        db.execute('TRUNCATE witness_1')
    elif mode=='readonly':
        db.execute('REVOKE INSERT ON witness_1 FROM copy_reader')


def snapshot(db,mode):
    with db.transaction(force_rollback=True):
        prepare(db,mode)
        db.execute('SET LOCAL ROLE copy_reader')
        state = db.execute(CATALOG).fetchone()[0]
        require(not any(state['copyState'][k] for k in ('readFiles','writeFiles','runPrograms')),
                'unexpected server privileges')
        if mode=='fresh':
            for r in state['copyState']['relations']:
                r['freezeEligible'] = r['name']=='witness_1'
        names = ['missing'] + (['witness_1'] if mode=='absent' else [])
        for n in names:
            require(db.execute('SELECT to_regclass(%s) IS NULL',(n,)).fetchone()==(True,),('visible relation',n))
        state['copyState']['lookup'] = dict(absentNames=names,notFresh=[
            [r['schema'],r['name']] for r in state['copyState']['relations'] if not r['freezeEligible']])
        return state


def observe(db,sql,mode):
    import psycopg
    # Only the client protocol reaches the server. Never execute a file
    # name or program, including in the denied-role fixtures.
    require(re.search(r'\b(?:FROM|TO)\s+STD(?:IN|OUT)\b',sql,re.I) and
            not re.search(r"\b(?:FROM|TO)\s+(?:PROGRAM\b|')",sql,re.I),('non-protocol endpoint',sql))
    input_mode = bool(re.search(r'\bFROM\s+STD(?:IN|OUT)\b',sql,re.I))
    try:
        with db.transaction(force_rollback=True):
            prepare(db,mode)
            db.execute('SET LOCAL ROLE copy_reader')
            data = b''
            with db.cursor().copy(sql) as stream:
                if input_mode:
                    packet = b'11\n'
                    if 'BINARY' in sql.upper():
                        packet = b'PGCOPY\n\xff\r\n\0'+bytes(8)+struct.pack('>hiih',1,4,11,-1)
                    elif 'HEADER' in sql.upper():
                        packet = b'witness_1\n11\n'
                    stream.write(packet)
                else:
                    data = b''.join(bytes(block) for block in stream)
            rows = None if mode=='absent' else [v for v, in db.execute('SELECT * FROM witness_1 ORDER BY 1')]
            return '00000',data.hex(),rows
    except psycopg.Error as e:
        return e.sqlstate,None,None


RANGES = [(54,54),(289,289),(1188,1188),(1190,1191),(1193,1202),(1204,1250),(1729,1732)]
REVIEWED = 'd3f2f7279dcf0d563cedab4f6aa2516fdea7af624010d73c70bc976cab98568a'
CONTROLS = [
    'COPY dummy FROM STDIN (bogus)', 'COPY witness_1(nope) FROM STDIN (bogus)',
    'COPY witness_1(witness_1,witness_1) FROM STDIN (bogus)',
    'COPY witness_1 FROM STDIN (bogus) WHERE DEFAULT',
    'COPY witness_1 FROM STDIN (freeze,format csv,force_not_null(nope))',
    'COPY witness_1 FROM STDIN (freeze,format csv)', 'COPY witness_1 TO STDOUT (freeze)',
    'COPY witness_1 FROM STDIN (FREEZE true)', 'COPY (DELETE FROM missing) TO STDOUT (bogus)',
    'COPY (DELETE FROM missing) TO STDOUT', 'COPY (DELETE FROM missing) TO STDOUT (format csv)',
    'COPY (SELECT * FROM missing) TO STDOUT', 'COPY (SELECT * FROM missing) TO STDOUT (bogus)',
    'COPY dummy FROM STDIN (freeze)', 'COPY missing TO STDOUT', 'COPY missing TO STDOUT (bogus)',
    'COPY missing FROM STDIN', 'COPY missing FROM STDIN (bogus)',
    'COPY (UPDATE missing SET i=0 RETURNING i) TO STDOUT',
    'COPY (INSERT INTO missing VALUES (1) RETURNING i) TO STDOUT',
    'COPY dummy TO STDOUT', 'COPY (SELECT i FROM dummy) TO STDOUT',
    'COPY (SELECT witness_1 FROM witness_1 ORDER BY 1) TO STDOUT',
    'COPY (DELETE FROM witness_1 WHERE witness_1=1 RETURNING witness_1) TO STDOUT',
    'COPY (UPDATE witness_1 SET witness_1=3 WHERE witness_1=1 RETURNING witness_1) TO STDOUT',
    'COPY (INSERT INTO witness_1 VALUES (7) RETURNING witness_1) TO STDOUT',
    'COPY witness_1 FROM STDIN (format csv,header)',
    'COPY witness_1 TO STDOUT (format csv,header)', 'COPY witness_1 TO STDOUT (format binary)',
    'COPY witness_1 FROM STDIN WHERE witness_1 > 12',
    'COPY witness_1 FROM STDIN WHERE witness_1 < 12',
    'COPY witness_1 FROM STDIN (FORMAT csv,FREEZE,FORCE_NOT_NULL(witness_1))',
    'COPY witness_1(witness_1,witness_1,nope) FROM STDIN',
    'COPY witness_1(nope,witness_1,witness_1) FROM STDIN',
    'COPY witness_1 FROM STDIN (FORMAT csv, FORCE_NOT_NULL(witness_1,witness_1,nope))',
    'COPY witness_1 FROM STDIN (FORMAT csv, FORCE_NOT_NULL(nope,witness_1,witness_1))',
    "COPY witness_1 FROM STDIN (FREEZE, DELIMITER 'abc')",
    'COPY witness_1 FROM STDIN (FREEZE,FORMAT csv,FORCE_NOT_NULL(witness_1,witness_1))',
    'COPY witness_1(nope) FROM STDIN (bogus) WHERE DEFAULT',
    'COPY witness_1(nope) FROM STDIN (bogus) WHERE true',
    'COPY dummy FROM STDIN (bogus) WHERE true',
    'COPY dummy FROM STDIN (bogus) WHERE DEFAULT',
    'COPY witness_1 FROM STDIN (FREEZE) WHERE false',
    'COPY witness_1 FROM STDIN (FREEZE) WHERE nonexistent',
    'COPY witness_1 FROM STDIN (FREEZE) WHERE DEFAULT',
    'COPY witness_1 FROM STDIN (bogus) WHERE nonexistent',
    'COPY witness_1 FROM STDIN (FREEZE) WHERE witness_1 IS NOT NULL',
    'COPY witness_1 FROM STDIN (FREEZE) WHERE witness_1 = 11',
    'COPY witness_1 FROM STDIN (FREEZE) WHERE witness_1 = 12',
]
CONTROL_DIGEST = '0dbe5bceaa5354cfefec997b10b1834cb4c12e02f6511be27bf9dcffe03a7b2d'
FILE_IDS = {1193,1204}
READONLY = {54,1195,1197,1211,1214,1729,1731,30001,30002,30004,30005,30006,30007,30020}
NATIVE = {
    'present': '521ae4442450168f19125ae11375c49c0d4452833747f55a41f064466d172a3c',
    'fresh': '9f4535195592765ce8c43add657e4627c51dc97ed0f7a54888117c7223e697c9',
    'absent': '9136483a9c1e3e217a8573055d6b3a8103d65d980cefac794f0c2ece1eb3cd79',
    'readonly': '05d4b547ca5a6ba5752834c6673dd730b3bc13f7fccdce21aeb03f51b7e88086',
}


# Independently classified structural failures and inventory-dependent
# relation transfers. Invalid options have priority in the prerequisite
# report only. The ordered evaluator still predicts the native first error.
PROTOCOL = {289,1205,1206}
DEPENDENT = {54,1188,1190,1191,1193,1194,1196,1208,1211,1213,1214,1215,1224,1731,1732}
SUBJECT = {1198,1199,1200,1201,1202,1729,1730,30009,30010,30032,30033,30044}
BAD_CONTROLS = {30000,30001,30002,30003,30008,30012,30015,30017,30036,
                30038,30039,30040,30041,30045}
KEYWORD = {1731:'abort',1732:'between'}


def expectation(i):
    """Intrinsic restrictions before projecting the available relation names."""
    if i in PROTOCOL:
        return 'valid',None
    if i in SUBJECT:
        return 'invalid','subject'
    if i==1204:
        return 'invalid','destination'
    if (i<30000 and i not in DEPENDENT) or i in BAD_CONTROLS:
        return 'invalid','options'
    return 'unsupported','lookup'


def pairs(binary,path):
    inputs = probes()
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(ids)==len(set(ids))==66 and all(inputs[i]['mode']=='default' for i in ids),ids)
    rows = [(i,inputs[i]['sql']) for i in ids]+list(enumerate(CONTROLS,30000))
    documents = typed(binary,path,[q for i,q in rows],dict(tables=[]))
    items = [(i,q,d['canonical']) for (i,q),d in zip(rows,documents,strict=True)]
    require((digest(items[:66]),digest(items[66:]))==(REVIEWED,CONTROL_DIGEST),
            ('unreviewed COPY',digest(items[:66]),digest(items[66:])))
    for (i,q,c),doc in zip(items,documents,strict=True):
        cmd = doc['ast']['copyCommand']['cmd']
        require((cmd['endpoint'] in ('stdin','stdout'))==(i not in FILE_IDS),('endpoint',i,q))
        if i in FILE_IDS:
            require(cmd['endpoint']==dict(file=dict(path='value_1')),('file',q))
    for ctx in [dict(tables=[]),dict(tables=[],rawModeVariables=[])]:
        second = typed(binary,path,[c for i,q,c in items],ctx)
        for (i,q,c),doc,again in zip(items,documents,second,strict=True):
            result = doc['static']
            require(result==again['static'] and doc['ast']==again['ast'] and again['canonical']==c,
                    ('compact round trip',i,q))
            status,reason = expectation(i)
            if status=='unsupported':
                # Each catalog-sensitive pair uses one ordinary relation.
                # Preserve the independent endpoint and subject checks.
                name = ('missing' if i in {30011,30014,30016,30018,30019} else
                        'dummy' if i in {30013,30020,30021} else 'witness_1')
                missing(result,[name])
                proof = result['staticContract']
                require(proof['channel']==('file' if i in FILE_IDS else 'protocol') and
                        proof['input']==doc['ast']['copyCommand']['cmd']['fromInput'],(i,q,proof))
            elif status=='valid':
                compare(result,['00000'],i,q)
            else:
                contract = result['staticContract']
                require(contract['kind']=='copy-prerequisites' and contract['status']==status and
                        contract['resolution']==reason and contract['obligations']==[
                            dict(field='copyState',type='CopyContract.State')] and
                        contract['channel']==('file' if i in FILE_IDS else 'protocol') and
                        contract['input']==doc['ast']['copyCommand']['cmd']['fromInput'] and
                        result['diagnostic']['code']=='copy.impossible',
                        ('COPY prerequisite',i,q,result))
            if 'rawModeVariables' not in ctx:
                checked_report(binary,path,q,result)
                checked_report(binary,path,c,result)
    return items


def observations(db,mode,rows):
    answers = {}
    for i,q,c in rows:
        if i in FILE_IDS:
            answers[i] = ('42501',None,None)
            continue
        left,right = observe(db,q,mode),observe(db,c,mode)
        require(left==right,('COPY rendering',mode,i,q,c,left,right))
        answers[i] = left
    return answers


def compare(result,answer,i,q):
    require(result['profile']==PROFILE and result['assurance']=='declarative',('COPY profile',i))
    code = answer[0]
    if code!='00000':
        status,diagnostic = (('unsupported','copy.scope') if code=='outside' else
                             ('invalid','copy.catalog' if code=='malformed' else 'postgresql.'+code))
        require(result['status']==status and result['diagnostic']['code']==diagnostic and
                not any(k in result for k in ('outputColumns','copyColumns','copyOptions')),
                ('COPY diagnostic',i,q,code,result.get('diagnostic')))
        return
    require(result['status']=='valid' and result['evidence']=='declarative-derivation' and
            result['catalogUnchanged'] and result['outputColumns']==[],('COPY decision',i,q,result.get('diagnostic')))
    cols = [] if i in (289,1205,1206) else [KEYWORD.get(i,'i' if i in (30020,30021) else 'witness_1')]
    require([c['name'] for c in result['copyColumns']]==cols and
            all(c['type']=='int32' for c in result['copyColumns']),('transfer columns',i,result['copyColumns']))
    fmt = 'binary' if 'BINARY' in q.upper() else 'csv' if 'CSV' in q.upper() else 'text'
    options = result['copyOptions']
    require(options['format']==fmt and options['encoding']=='UTF8' and
            options['header']==('on' if 'HEADER' in q.upper() else 'off') and
            options['freeze']==('FREEZE' in q.upper()) and
            options['forceNotNull']==(['witness_1'] if i==30031 else []) and
            options['delimiter']==(',' if fmt=='csv' else '\t') and
            options['nullMarker']==('value_1' if i in (1213,1224) else '' if fmt=='csv' else '\\N'),
            ('transfer options',i,q,options))


def replay(binary,path,ctx,rows,answers):
    left = typed(binary,path,[q for i,q,c in rows],ctx)
    right = typed(binary,path,[c for i,q,c in rows],ctx)
    jobs = []
    for (i,q,c),a,b in zip(rows,left,right,strict=True):
        require('copyCommand' in a['ast'] and a['ast']==b['ast'] and a['canonical']==b['canonical']==c and
                a['static']==b['static'],('COPY round trip',i,q))
        compare(a['static'],answers[i],i,q)
        jobs.extend((s,a['static']) for s in (q,c))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda t:checked_report(binary,path,*t),jobs))


def guards(binary,path,ctx,items,answers):
    def run(state,ids,code):
        replay(binary,path,state,[items[i] for i in ids],{i:[code] for i in ids})

    partial = deepcopy(ctx)
    del partial['copyState']['lookup']
    run(partial,[1211,30005,30007,30014,30015,30016,30017],'outside')
    replay(binary,path,partial,[items[i] for i in [54,1191,1214,30020]],answers)
    for bad in (dict(absentNames=['witness_1'],notFresh=[]),
                dict(absentNames=['missing','missing'],notFresh=[]),
                dict(absentNames=[],notFresh=[['public','missing']])):
        state = deepcopy(ctx)
        state['copyState']['lookup'] = bad
        run(state,[54,1211,30014],'malformed')
    state = deepcopy(ctx)
    next(r for r in state['copyState']['relations'] if r['name']=='witness_1')['freezeEligible'] = True
    run(state,[54,1211],'malformed')


def complements(db,binary,path,items,seen):
    for i,column in KEYWORD.items():
        with db.transaction(force_rollback=True):
            db.execute(f'ALTER TABLE witness_1 RENAME COLUMN witness_1 TO "{column}"')
            rows = [items[i]]
            answers = observations(db,'present',rows)
            require(answers[i]==('00000','',[1,2,11]),('keyword column',i,answers))
            seen[i].add(True)
            replay(binary,path,snapshot(db,'present'),rows,answers)

    # Purely hypothetical server-file grants. Neither path is opened.
    ctx = snapshot(db,'present')
    ctx['copyState'].update(readFiles=True,writeFiles=True)
    replay(binary,path,ctx,[items[i] for i in sorted(FILE_IDS)],{1193:['00000'],1204:['42602']})
    for i,outcomes in seen.items():
        status,_ = expectation(i)
        if status!='unsupported':
            require(outcomes=={status=='valid'},('not independent',i,outcomes))
        elif i<30000:
            require(outcomes=={True,False},('missing witness',i,outcomes))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    counts = {}
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder)/'catalog.json'
        pairs_to_check = pairs(args.binary,path)
        items = {i:(i,q,c) for i,q,c in pairs_to_check}
        seen = {i:set() for i in items if i not in FILE_IDS}
        setup(db)
        for mode in ('present','fresh','absent','readonly'):
            rows = [r for r in pairs_to_check if mode!='readonly' or r[0] in READONLY]
            ctx = snapshot(db,mode)
            answers = observations(db,mode,rows)
            native = [(i,x) for i,x in answers.items() if i not in FILE_IDS]
            for i,answer in native:
                seen[i].add(answer[0]=='00000')
            require(digest(native)==NATIVE[mode],('changed COPY rows, bytes or SQLSTATEs',mode,digest(native)))
            counts[mode] = [dict(Counter(x[0] for i,x in native if (i<30000)==gen)) for gen in [True,False]]
            replay(args.binary,path,ctx,rows,answers)
            if mode=='present':
                guards(args.binary,path,ctx,items,answers)
        complements(db,args.binary,path,items,seen)
    print(f'Passed 64 generated and {len(CONTROLS)} control COPY protocol pairs in three catalogs, '
          '14 permission checks and two static-only denied files.',counts)


if __name__=='__main__':
    main()
