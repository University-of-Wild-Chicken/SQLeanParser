#!/usr/bin/env python3
"""Compare supplied PostgreSQL 16 session settings against fresh backend images."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_session_guc_cli import seed

PROFILE = 'sqlean-pg16-session-settings-v0.1'
TRACKED = ['quote_all_identifiers','role','session_authorization','is_superuser','search_path','xmloption','timezone',
           'client_encoding','transaction_deferrable','default_transaction_deferrable',
           'transaction_isolation','default_transaction_isolation','transaction_read_only',
           'default_transaction_read_only']
CLOSED = ['witness_1','witness_1.witness_1','witness_1.witness_1.witness_1','witness_1.abort','witness_1.between']


def snapshot(db,bin_dir):
    pg = [str(Path(bin_dir)/'psql'),'-h',db.info.host,'-U',db.info.user,'-d',db.info.dbname]
    state = seed(pg)
    state.update(entries=[e for e in state['entries'] if e['name'].lower() in TRACKED],
                 allSettings=False,closedNames=CLOSED)
    for role in state['roles']:
        role.update(parameterGrants=[n for n in role['parameterGrants'] if n in TRACKED],catalogTextSearch=[])
    require(sorted(e['name'].lower() for e in state['entries'])==sorted(TRACKED),'missing setting')
    # The server can accept POSIX specifications absent from pg_timezone_names.
    # Record displays as supplied hook facts, just as for named zones.
    for spelling,display in [('witness_1','WITNESS_1'),('value_1','VALUE_1'),('alpha_2','ALPHA_2'),
                             ('+04:30','+04:30')]:
        with db.transaction(force_rollback=True):
            actual = db.execute("SELECT set_config('TimeZone',%s,true)",(spelling,)).fetchone()[0]
            require(display==actual,('zone spelling',spelling,actual))
            state['timeZones'].append(display)
    return state


def read(db):
    return db.execute("""SELECT json_object_agg(n,current_setting(n,true))
                         FROM unnest(%s::text[]) AS u(n)""",(TRACKED+CLOSED,)).fetchone()[0]


def observe(base,q,phase,setup=(),finish='COMMIT'):
    import psycopg
    notices = []
    with psycopg.connect(host=base.info.host,port=base.info.port,dbname=base.info.dbname,user=base.info.user,
                         autocommit=True,prepare_threshold=None) as db:
        db.execute("LOAD 'plpgsql'")
        if phase!='idle':
            db.execute('BEGIN')
            if phase=='snapshot':
                db.execute('SELECT 1')
        for stmt in setup:
            db.execute(stmt)
        db.add_notice_handler(lambda message:notices.append(message.message_primary))
        try:
            cursor = db.execute(q)
        except psycopg.Error as e:
            return [e.sqlstate]
        rows = [list(r) for r in cursor.fetchall()] if cursor.description else []
        tag = cursor.statusmessage
        effective = read(db)
        if phase!='idle':
            db.execute(finish)
        after = read(db)
        return ['00000',rows,tag,notices,effective,after,[c.name for c in cursor.description or ()]]


RANGES = [(136,136),(461,462),(585,597),(599,625),(628,641),(645,646),(652,652),(655,657),(667,667),(2120,2121)]
REVIEWED = '14a3380165244a052a262120d92f4d0391c07607171539b6dbd01cb0fc05c2ba'
CONTROLS = [
    'SET ROLE settings_reader', 'SET ROLE settings_member', 'SET ROLE NONE', 'SET LOCAL ROLE settings_reader',
    'SET LOCAL ROLE settings_member', 'SET LOCAL ROLE NONE', 'SET SESSION AUTHORIZATION settings_reader',
    'SET LOCAL SESSION AUTHORIZATION settings_reader', 'RESET ROLE', 'RESET SESSION AUTHORIZATION',
    'SHOW ROLE', 'SHOW SESSION AUTHORIZATION', 'SHOW is_superuser',
    'SET SESSION AUTHORIZATION sqlean_test', 'SET ROLE sqlean_test',
    "SET TIME ZONE 'alpha_2'", "SET TIME ZONE '+04:30'", "SET TIME ZONE 'Europe/London'",
    "SET TIME ZONE INTERVAL '-02:30' HOUR TO MINUTE", "SET TIME ZONE INTERVAL '12' MINUTE",
    "SET TIME ZONE INTERVAL 'mystery_2562047789' HOUR", "SET TIME ZONE INTERVAL 'mystery_2562047788' HOUR",
    "SET TIME ZONE INTERVAL 'mystery_7' MINUTE", "SET TIME ZONE INTERVAL 'mystery_153722867281' HOUR TO MINUTE",
    "SET NAMES 'UTF8'", "SET NAMES 'utf-8'", "SET NAMES 'unknown_charset'", "SET LOCAL NAMES 'unknown_charset'",
    'SET LOCAL TRANSACTION ISOLATION LEVEL SERIALIZABLE', 'SET TRANSACTION READ ONLY',
    'SET SESSION CHARACTERISTICS AS TRANSACTION ISOLATION LEVEL REPEATABLE READ',
    'SET SESSION CHARACTERISTICS AS TRANSACTION READ ONLY', 'SHOW TRANSACTION ISOLATION LEVEL',
    'SET LOCAL witness_1.witness_1 = 5', 'SET LOCAL SESSION AUTHORIZATION DEFAULT',
    'SET SESSION AUTHORIZATION settings_member', 'SET ROLE settings_grantee',
    'SET LOCAL TRANSACTION READ ONLY', 'SET LOCAL ROLE settings_grantee',
]
CONTROL_DIGEST = '5f79749fd2c3e121b0d5ebab0cabed87e1cd69fca2b4373cd5b1b7fafdf6b8be'
NATIVE = {
    'idle': '0f56f2fa95608d55dd48c7f69062fe56c9ab5278d56315e20489bcc6d0d4632a',
    'active': '0f56f2fa95608d55dd48c7f69062fe56c9ab5278d56315e20489bcc6d0d4632a',
    'snapshot': '6a1f285fa9413e9a5d8f8f236d31222cd4eede31b8850ed13832335a87b994f9',
}


def pairs(binary,path,db):
    from check_session_lookup_cli import GENERATED
    from check_setting_prerequisites_cli import idle_lookup
    from check_setting_prerequisites_cli import MODE_DEFAULTS, check_mode_default, check_authorization_reset
    from check_setting_prerequisites_cli import NAMED_IDENTITIES, check_named_identity
    from check_setting_prerequisites_cli import PLACEHOLDER_WRITES, check_placeholder

    inputs = probes()
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(ids)==len(set(ids))==66 and all(inputs[i]['mode']=='default' for i in ids),ids)
    rows = [(i,inputs[i]['sql']) for i in ids]+list(enumerate(CONTROLS,30000))
    documents = typed(binary,path,[q for i,q in rows],dict(tables=[]))
    items = [(i,q,d['canonical']) for (i,q),d in zip(rows,documents,strict=True)]
    require((digest(items[:66]),digest(items[66:]))==(REVIEWED,CONTROL_DIGEST),
            ('unreviewed settings',digest(items[:66]),digest(items[66:])))
    for (i,q,c),doc in zip(items[:66],documents[:66],strict=True):
        if i in PLACEHOLDER_WRITES:
            check_placeholder(i, q, doc["static"])
            continue
        if i in NAMED_IDENTITIES:
            check_named_identity(i, q, doc["static"])
            continue
        if i == 602:
            check_authorization_reset(i, q, doc["static"])
            continue
        if i in MODE_DEFAULTS:
            check_mode_default(i, q, doc["static"])
            continue
        if i in {136, 461, 462, 599, 603, 618, 619, 620, 622, 625, 655, 656, 657, 2120, 2121}:
            r = doc['static']
            require(r['status']=='valid' and r['staticContract']['resolution']=='stock-setting'
                    and r['outputColumns']==[],('bare stock setting',i,q,r))
            continue
        status,code = (('invalid','postgresql.22007') if i in {616,617,645,646,652} else
                       ('invalid','postgresql.22023') if i==621 else
                       ('invalid','guc.snapshot') if i==604 else ('unsupported','guc_catalog'))
        r = idle_lookup(db, q, c, doc['static']) if i in GENERATED else doc['static']
        require((r['status'],r['diagnostic']['code'])==(status,code),('bare table context',i,q))
    return items


def actual(db,q,c,phase,setups=((),())):
    left,right = (observe(db,sql,phase,setup) for sql,setup in zip([q,c],setups,strict=True))
    require(left==right,('native rendering',phase,q,c,left[0],right[0]))
    if left[0]!='00000':
        return left
    rollback = left[5]
    if phase!='idle':
        a,b = (observe(db,sql,phase,setup,'ROLLBACK') for sql,setup in zip([q,c],setups,strict=True))
        require(a==b and a[:5]==left[:5] and a[6:]==left[6:],('independent transaction',q))
        rollback = a[5]
    return left+[rollback]


def compare(r,before,answer,case):
    code = answer[0]
    require(r['profile']==PROFILE and r['assurance']=='declarative',('setting profile',case))
    if code!='00000':
        status,diagnostic = (('unsupported','guc.scope') if code=='unknown' else
                             ('invalid','guc.catalog' if code=='malformed' else 'postgresql.'+code))
        require(r['status']==status and r['diagnostic']['code']==diagnostic and
                not any(k.startswith('output') for k in r),('setting diagnostic',case,code,r.get('diagnostic')))
        return
    require(r['status']=='valid' and r['evidence']=='declarative-derivation' and r['catalogUnchanged'],
            ('missing setting result',case,r.get('diagnostic')))
    _,rows,tag,notices,current,commit,columns,rollback = answer
    require((r['resultRows'],r['commandTag'],r['warnings'],[c['name'] for c in r['outputColumns']])==
            (rows,tag,notices,columns),('result descriptor',case))
    out = r['outputSessionSettings']
    require({**out,'entries':before['entries']}==before,('unexpected session change',case))
    entries = {e['name'].lower():e for e in out['entries']}
    require(len(entries)==len(out['entries']) and set(entries)<=set(TRACKED+CLOSED),('setting inventory',case))
    for e in before['entries']:
        after = entries[e['name'].lower()]
        for k,v in e.items():
            if k not in ('current','onCommit','onRollback'):
                require(after[k]==v,('setting metadata',case,e['name'],k))
    for label,image in [('current',current),('onCommit',commit),('onRollback',rollback)]:
        for k,v in image.items():
            predicted = entries.get(k,{}).get(label,{}).get('display')
            require(predicted==v,('session image',case,k,label,predicted,v))


def replay(binary,path,state,items,answers):
    ctx = dict(tables=[],sessionSettings=state)
    left = typed(binary,path,[q for i,q,c in items],ctx)
    right = typed(binary,path,[c for i,q,c in items],ctx)
    jobs = []
    for (i,q,c),a,b in zip(items,left,right,strict=True):
        require('guc' in a['ast'] and a['ast']==b['ast'] and a['canonical']==b['canonical']==c and
                a['static']==b['static'],('session round trip',i,q))
        compare(a['static'],state,answers[i],(i,q))
        jobs.extend((s,a['static']) for s in (q,c))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda t:checked_report(binary,path,*t),jobs))
    return [a['static'] for a in left]


def guards(binary,path,state,items):
    def run(snapshot,ids,code='unknown'):
        replay(binary,path,snapshot,[items[i] for i in ids],{i:[code] for i in ids})

    run({**state,'timeZones':[]},[597,615,30015,30016,30017])
    run({**state,'closedNames':[]},[595,605,606,628])
    run({**state,'entries':[e for e in state['entries'] if e['name'].lower() not in ['timezone','client_encoding']]},
        [616,617,621,30020,30026])
    run({**state,'phase':'failed'},[597,600,616,617,621,30001,30006],'25P02')
    run({**state,'roles':state['roles']+state['roles'][:1]},[600,616,621],'malformed')
    mismatch = deepcopy(state)
    next(e for e in mismatch['entries'] if e['name']=='role')['onCommit']['display'] = 'not_observed'
    run(mismatch,[600,601,30000,30001,30006])
    mismatch = deepcopy(state)
    next(e for e in mismatch['entries'] if e['name']=='is_superuser')['onRollback']['display'] = 'off'
    run(mismatch,[602,30002,30009])


def handoffs(binary,path,db,initial,items):
    # Keep observation SELECTs out of the command sequence. Each predecessor
    # is replayed on a fresh connection before testing the next transition.
    chains = [
        ([30007,30002,30010,30011,30012,30001,30005,30012,30009],'00000'),
        ([30000,30007,30001,30004,30010,30011,30005,30009],'00000'),
        ([30006,30001,30012,30036],'42501'),
        ([30006,30038],'42501'),
        ([30006,30014],'42501'),
        ([30006,30013,30036,30008],'00000'),
        ([606,628,614,30033,628,667,628],'00000'),
    ]
    for ids,last in chains:
        state = initial
        setups = ([],[])
        for step,i in enumerate(ids):
            _,q,c = items[i]
            observed = actual(db,q,c,'active',setups)
            expected = last if step==len(ids)-1 else '00000'
            require(observed[0]==expected,('handoff',ids,i,observed[0]))
            result, = replay(binary,path,state,[items[i]],{i:observed})
            if expected=='00000':
                state = result['outputSessionSettings']
                setups[0].append(q)
                setups[1].append(c)


def registered(binary,path,db,initial,items):
    # The same generated names must resolve when roles are present.
    db.execute('CREATE ROLE witness_1; CREATE ROLE value_1')
    roles = db.execute("""SELECT json_agg(json_build_object(
        'name',r.rolname,'superuser',r.rolsuper,
        'readAllSettings',pg_has_role(r.oid,'pg_read_all_settings','USAGE'),
        'settable',(SELECT json_agg(t.rolname) FROM pg_roles t WHERE pg_has_role(r.oid,t.oid,'SET')),
        'parameterGrants',ARRAY(SELECT name FROM pg_settings WHERE lower(name)=ANY(%s) AND
                           context='superuser' AND has_parameter_privilege(r.oid,name,'SET')),
        'catalogTextSearch',ARRAY[]::text[])) FROM pg_roles r""",(TRACKED,)).fetchone()[0]
    state = {**initial,'roles':roles,'phase':'active'}
    rows = [items[i] for i in (600,601,623,624)]
    answers = {i:actual(db,q,c,'active') for i,q,c in rows}
    require(all(x[0]=='00000' for x in answers.values()),'unresolved registered roles')
    replay(binary,path,state,rows,answers)
    _,q,c = items[30006]
    result, = replay(binary,path,state,[items[30006]],{30006:actual(db,q,c,'active')})
    denied = [items[600],items[623]]
    answers = {i:actual(db,a,b,'active',([q],[c])) for i,a,b in denied}
    require(all(x[0]=='42501' for x in answers.values()),'unexpected SET right')
    replay(binary,path,result['outputSessionSettings'],denied,answers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    counts = {}
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder)/'catalog.json'
        rows = pairs(args.binary,path,db)
        items = {i:(i,q,c) for i,q,c in rows}
        initial = snapshot(db,args.local_bin)
        for phase in ('idle','active','snapshot'):
            state = {**initial,'phase':'idle' if phase=='idle' else 'active','snapshotTaken':phase=='snapshot'}
            answers = {i:actual(db,q,c,phase) for i,q,c in rows}
            require(digest([(i,v[0]) for i,v in answers.items()])==NATIVE[phase],('changed SQLSTATEs',phase))
            counts[phase] = [dict(Counter(x[0] for i,x in answers.items() if (i<30000)==generated))
                             for generated in [True,False]]
            replay(args.binary,path,state,rows,answers)
            if phase=='active':
                guards(args.binary,path,state,items)
                handoffs(args.binary,path,db,state,items)
        registered(args.binary,path,db,initial,items)
    print(f'Passed 66 generated and {len(CONTROLS)} control session setting pairs across three snapshots, '
          'including independent commit and rollback images and seven successor chains.',counts)


if __name__=='__main__':
    main()
