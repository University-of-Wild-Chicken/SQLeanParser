#!/usr/bin/env python3
"""Foreign wrapper, server and mapping statements on isolated PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_conversion_cli import snapshot_query
from check_create_schema_cli import STATE
from check_domain_production_pairs_cli import typed
from check_foreign_catalog_cli import PROFILE, normalize, options
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes


RANGES = [(24,25),(46,46),(62,63),(85,85),(102,102),(164,166),(294,294),(318,318),
          (361,361),(2227,2263),(2290,2299)]
REVIEWED = 'c49b949fbdfc01a178106c92cc26b12e777672c649858657e33e93e03a3f122e'
# The stock extension provides a genuine fdw_handler declaration. The tests
# do not create a foreign table, read data through a wrapper or contact a server.
INIT = """
CREATE EXTENSION file_fdw;
CREATE SCHEMA app;
CREATE ROLE fdw_plain;
CREATE FUNCTION public.nonhandler() RETURNS integer LANGUAGE SQL AS 'SELECT 1';
CREATE FUNCTION public.onlyargs(integer) RETURNS integer LANGUAGE SQL AS 'SELECT 1';
CREATE FUNCTION public.file_fdw_handler(integer) RETURNS integer LANGUAGE SQL AS 'SELECT 1';
CREATE FUNCTION app.file_fdw_handler() RETURNS integer LANGUAGE SQL AS 'SELECT 1';
CREATE PROCEDURE public.fdw_proc() LANGUAGE SQL AS 'SELECT 1';
"""
WRAPPER = 'CREATE FOREIGN DATA WRAPPER witness_1'
SERVER = 'CREATE SERVER witness_1 FOREIGN DATA WRAPPER witness_1'
OPT = " OPTIONS (witness_1 'first')"
SETUPS = {
    'absent':'',
    'wrapper':WRAPPER,
    'server':WRAPPER+'; '+SERVER,
    'mapping':"CREATE ROLE witness_1; "+WRAPPER+OPT+'; '+SERVER+OPT+
              '; CREATE USER MAPPING FOR USER SERVER witness_1'+OPT,
}
NAMES = ['witness_1','file_fdw_handler','file_fdw_validator','onlyargs','nonhandler','fdw_proc','missing']
CONTROLS = [
    'CREATE FOREIGN DATA WRAPPER custom HANDLER file_fdw_handler',
    "ALTER FOREIGN DATA WRAPPER custom HANDLER public.file_fdw_handler OPTIONS (ADD mode 'first')",
    'ALTER FOREIGN DATA WRAPPER custom NO HANDLER',
    'CREATE SERVER local_only FOREIGN DATA WRAPPER custom',
    "CREATE USER MAPPING FOR CURRENT_USER SERVER local_only OPTIONS (mode 'a')",
    "ALTER USER MAPPING FOR USER SERVER local_only OPTIONS (SET mode 'b')",
    'DROP USER MAPPING FOR SESSION_USER SERVER local_only',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER public.file_fdw_handler NO VALIDATOR',
    'CREATE FOREIGN DATA WRAPPER custom NO VALIDATOR HANDLER file_fdw_handler',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER app.file_fdw_handler',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER nonhandler',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER onlyargs',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER fdw_proc',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER missing',
    'CREATE FOREIGN DATA WRAPPER custom VALIDATOR missing',
    'CREATE FOREIGN DATA WRAPPER custom VALIDATOR onlyargs',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER absent.file_fdw_handler',
    'CREATE FOREIGN DATA WRAPPER custom VALIDATOR absent.file_fdw_validator',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER missing HANDLER nonhandler',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER nonhandler HANDLER missing',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER file_fdw_handler HANDLER missing',
    'CREATE FOREIGN DATA WRAPPER custom NO HANDLER HANDLER missing',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER missing VALIDATOR absent.missing',
    'CREATE FOREIGN DATA WRAPPER custom VALIDATOR absent.missing HANDLER missing',
    'CREATE FOREIGN DATA WRAPPER custom HANDLER file_fdw_handler VALIDATOR missing',
    "CREATE FOREIGN DATA WRAPPER custom HANDLER file_fdw_handler OPTIONS (mode 'x', mode 'y')",
    "CREATE FOREIGN DATA WRAPPER custom HANDLER file_fdw_handler OPTIONS (mode 'x=y')",
    'CREATE FOREIGN DATA WRAPPER witness_1 HANDLER missing',
    'ALTER FOREIGN DATA WRAPPER witness_1 HANDLER file_fdw_handler',
    'ALTER FOREIGN DATA WRAPPER witness_1 HANDLER app.file_fdw_handler',
    'ALTER FOREIGN DATA WRAPPER witness_1 HANDLER file_fdw_handler VALIDATOR missing',
    'ALTER FOREIGN DATA WRAPPER witness_1 HANDLER missing NO HANDLER',
    "ALTER FOREIGN DATA WRAPPER witness_1 HANDLER file_fdw_handler OPTIONS (SET witness_1 'again')",
    "ALTER FOREIGN DATA WRAPPER witness_1 HANDLER file_fdw_handler OPTIONS (DROP witness_1)",
    'ALTER FOREIGN DATA WRAPPER witness_1 VALIDATOR missing HANDLER missing',
    'CREATE SERVER IF NOT EXISTS witness_1 FOREIGN DATA WRAPPER missing',
    'CREATE USER MAPPING FOR PUBLIC SERVER witness_1',
    'DROP USER MAPPING IF EXISTS FOR PUBLIC SERVER witness_1',
]


def scalar(db,q):
    return db.execute(q).fetchone()[0]


def foreign(db):
    def rows(q):
        return scalar(db,f"SELECT coalesce(json_agg(rowdoc),'[]') FROM ({q}) q(rowdoc)")
    def routine(field):
        return f"""(SELECT json_build_array(nspname,proname) FROM pg_proc p JOIN pg_namespace n
                    ON p.pronamespace=n.oid WHERE p.oid={field})"""
    wrappers = rows(f"""SELECT json_build_object('name',fdwname,'owner',pg_get_userbyid(fdwowner),'usage',
        has_foreign_data_wrapper_privilege(oid,'USAGE'),'handler',{routine('fdwhandler')},
        'validator',{routine('fdwvalidator')},'options',{options('fdwoptions')})
        FROM pg_foreign_data_wrapper ORDER BY fdwname""")
    servers = rows(f"""SELECT json_build_object('name',srvname,'owner',pg_get_userbyid(srvowner),
        'wrapper',fdwname,'kind',srvtype,'version',srvversion,'options',{options('srvoptions')},
        'usage',has_server_privilege(v.oid,'USAGE'))
        FROM pg_foreign_server v JOIN pg_foreign_data_wrapper w ON w.oid=srvfdw ORDER BY srvname""")
    mappings = rows(f"""SELECT json_build_object('role',CASE WHEN umuser<>0 THEN pg_get_userbyid(umuser) END,
        'server',srvname,'options',{options('umoptions')}) FROM pg_user_mappings ORDER BY srvname,umuser""")
    actor,session,su,roles = db.execute("""SELECT current_user,session_user,rolsuper,
        array(SELECT rolname FROM pg_roles ORDER BY rolname) FROM pg_roles WHERE rolname=current_user""").fetchone()
    return dict(actor=actor,sessionUser=session,roles=roles,superuser=su,wrappers=wrappers,
                servers=servers,mappings=mappings)


def snapshot(db):
    cat = snapshot_query(lambda q:scalar(db,q),['int4','text','_text','oid','fdw_handler'],NAMES)
    cat.update(languages=[],casts=[],transforms=[])
    return dict(tables=[],schemaState=scalar(db,STATE),conversionState=cat,foreignState=foreign(db))


def observe(db,q):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(q)
            return '00000',foreign(db)
    except psycopg.Error as e:
        return e.sqlstate,None


EXTRA = '5677b43245f5edf438a45971e0b724a40bf5344b3910009c11286a74509c5d60'
RESULTS = {
    'absent':'cc59fc6d6e55c875aac7bcc44eda2ef1dba422a42768753d1a14bfdfbbbda5c1',
    'wrapper':'18e432085e7d101d5b276c0caca7ae6dd9e497e70771c48519561dda935f32c9',
    'server':'89a2ce94e1defb6bff55b998c070e7b01421d3907508bc10d4028c46e602d2a2',
    'mapping':'51a9f444f36b591d08439835f74bc6f043b46910155d5c1ff89b0b55e2ac119d',
}


DUPLICATES = {2234,2235,2236,2239,30018,30019,30020,30021,30031}
CONFLICTS = {2241,2242,2243,2247,2249,30025}


def pairs(binary,path):
    from check_mapping_actions_cli import check_action
    from check_server_actions_cli import check_action as check_server
    candidates = probes()
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(set(ids))==len(ids)==60 and all(candidates[i]['mode']=='default' for i in ids),ids)
    rows = [(i,candidates[i]['sql']) for i in ids]+list(enumerate(CONTROLS,30000))
    docs = typed(binary,path,[q for i,q in rows],dict(tables=[]))
    items = [(i,q,r['canonical']) for (i,q),r in zip(rows,docs,strict=True)]
    require((digest(items[:60]),digest(items[60:]))==(REVIEWED,EXTRA),('unreviewed foreign DDL',digest(items)))
    other = typed(binary,path,[c for i,q,c in items],dict(tables=[]))
    for (i,q,c),doc,rendered in zip(items,docs,other,strict=True):
        result = doc['static']
        require(doc['ast']==rendered['ast'] and rendered['canonical']==c and
                result==rendered['static'],('compact round trip',i,q))
        if i in {25,63,165,166,294,2244,2245,2246,2248,*range(2250,2264),30003,30035}:
            check_server(result,doc['ast'],c)
            for text in (q,c):
                checked_report(binary,path,text,result)
            continue
        if i in {46,85,102,318,361,*range(2290,2300),30004,30005,30006,30036,30037}:
            # The table-only input fixes a conditional mapping edit. The
            # actual catalog and SQLSTATE still depend on the setup below.
            check_action(result,doc['ast'])
            for text in (q,c):
                checked_report(binary,path,text,result)
            continue
        # Check both the conditional action and the earlier obligations.
        # The subsequent native replays use different installed functions.
        from check_wrapper_transitions_cli import GENERATED, previous
        if i in {2230, 2232, 30029}:
            from check_role_routine_lookup_cli import restore
            result = restore(result, "42704")
        if i in {30009, 30016, 30017, 30023}:
            from check_initial_control_principals_cli import earlier_foreign
            result = earlier_foreign(result, "wrapper-namespace", "3F000")
        changed = i in GENERATED or i - 30000 in {0,1,2,7,8,10,11,12,13,14,15,22,24,26,27,28,30,32,33,34}
        require(("wrapperTransition" in result) == changed, (i, q, result))
        if changed:
            code = result["wrapperTransition"]["sqlstate"]
            require(result["status"] == ("invalid" if code else "valid") and result["externalConditions"]
                    and result.get("diagnostic", {}).get("code") == ("postgresql." + code if code else None), result)
            result = previous(result)
        reason = ('duplicate-function-clause' if i in DUPLICATES else
                  'option-conflict' if i in CONFLICTS else 'lookup')
        invalid = reason!='lookup'
        named = ' HANDLER ' in q.replace(' NO HANDLER','') or ' VALIDATOR ' in q.replace(' NO VALIDATOR','')
        plan = result['staticContract']
        needs = ['foreignState']+(['schemaState','conversionState'] if named else [])
        require(plan['kind']=='foreign-prerequisites' and plan['stage']=='catalog-check' and
                plan['status']==result['status']==('invalid' if invalid else 'unsupported') and
                plan['resolution']==reason and plan['conditions'] and plan['namedFunctions']==named and
                plan['guarded']==(' IF ' in q) and [v['field'] for v in plan['obligations']]==needs and
                result['diagnostic']['code']==('foreign.conflict' if invalid else 'foreign.catalog') and
                result.get('refutation')==('foreign-clauses' if invalid else None) and
                result['evidence']=='none' and 'outputForeignState' not in result, ('compact',i,q,result))
        if i in {24,62,85,318,2231,2237,2248,2250,2298} or invalid:
            for text in (q,c):
                checked_report(binary,path,text,doc['static'])
    return items


def compare(result,ctx,expected,case):
    state,after = expected
    require(result['profile']==PROFILE,('profile',case,result['profile']))
    if state!='00000':
        status,error = (('unsupported',state) if state.startswith('foreign.') else
                        ('invalid','postgresql.'+state))
        require(result['status']==status and result['diagnostic']['code']==error and
                not any(k.startswith('output') for k in result),('foreign diagnostic',case,error,result))
        return
    require(result['status']=='valid',(case,result.get('diagnostic')))
    out = result['outputForeignState']
    require(normalize(out)==normalize(after),('foreign successor',case,
            [k for k in after if normalize(out)[k]!=normalize(after)[k]]))
    require(result.get('catalogUnchanged',False)==(ctx['foreignState']==out),('catalog change flag',case))


def replay(binary,path,ctx,items,answers):
    left = typed(binary,path,[q for i,q,c in items],ctx)
    right = typed(binary,path,[c for i,q,c in items],ctx)
    jobs = []
    for (i,q,c),a,b in zip(items,left,right,strict=True):
        require(a['ast']==b['ast'] and 'foreignDDL' in a['ast'] and
                a['canonical']==b['canonical']==c and a['static']==b['static'],('round trip',i,q))
        compare(a['static'],ctx,answers[i],(i,q))
        jobs.extend((s,a['static']) for s in (q,c))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda t:checked_report(binary,path,*t),jobs))


def guards(binary,path,ctx,items):
    def change(i,edit,code='foreign.function'):
        part = deepcopy(ctx)
        edit(part)
        replay(binary,path,part,[items[i]],{i:(code,None)})

    def temporary(x):
        tmp = 'pg_temp_42'
        x['schemaState']['namespaces'].append(dict(name=tmp,owner=x['foreignState']['actor']))
        x['conversionState']['usableSchemas'].append(tmp)
        x['conversionState']['searchPath'].insert(1,tmp)

    change(30000,temporary)
    change(30000,lambda x:x['foreignState']['roles'].append('not_in_schema'))
    change(30000,lambda x:x.pop('conversionState'))
    change(30009,lambda x:x.pop('schemaState'))
    change(30000,lambda x:x['conversionState'].update(superuser=False))
    change(30000,lambda x:x['schemaState'].update(currentUser='fdw_plain'))
    change(30013,lambda x:x['conversionState']['closedFunctions'].remove('missing'))
    change(30018,lambda x:x.pop('conversionState'))
    change(30021,lambda x:x.pop('conversionState'),'42601')
    q = 'CREATE FOREIGN DATA WRAPPER custom VALIDATOR file_fdw_validator'
    canonical = 'CREATE FOREIGN DATA WRAPPER "custom" VALIDATOR "file_fdw_validator";'
    replay(binary,path,ctx,[(0,q,canonical)],{0:('foreign.validator',None)})


def handoff(binary,path,db,items,k):
    with db.transaction(force_rollback=True):
        ctx = snapshot(db)
        frames = []
        inputs = [items[i][k] for i in range(30000,30007)]
        for q in inputs:
            frames.append(ctx)
            result, = typed(binary,path,[q],ctx)
            checked_report(binary,path,q,result['static'])
            db.execute(q)
            compare(result['static'],ctx,('00000',foreign(db)),q)
            ctx = dict(ctx,foreignState=result['static']['outputForeignState'])
        rows = typed(binary,path,inputs,dict(statementContexts=frames))
        for row,frame,after,q in zip(rows,frames,frames[1:]+[ctx],inputs,strict=True):
            compare(row['static'],frame,('00000',after['foreignState']),q)
    shared = typed(binary,path,inputs,frames[0])
    for row,q in zip(shared,inputs,strict=True):
        compare(row['static'],frames[0],observe(db,q),q)


def restricted(binary,path,db,items):
    with db.transaction(force_rollback=True):
        db.execute('SET LOCAL ROLE fdw_plain')
        ctx = snapshot(db)
        require(not ctx['foreignState']['superuser'],'unexpected superuser privilege')
        rows = [items[i] for i in [2229,30000,30011,30013,30017,30018,30028]]
        actual = {}
        for i,q,c in rows:
            actual[i] = observe(db,q)
            require(actual[i]==observe(db,c)==('42501',None),('wrapper privilege',q,actual[i]))
        replay(binary,path,ctx,rows,actual)



def complementary(binary,path,db,items,observed):
    # Make each unresolved name real without performing foreign I/O.
    for label,setup,ids,expect in [
        ('handler', WRAPPER+"; ALTER FUNCTION file_fdw_handler() RENAME TO witness_1;"
         "ALTER FUNCTION file_fdw_validator(text[],oid) RENAME TO witness_1", (2229,2231,2237), '00000'),
        ('qualified', WRAPPER+"; CREATE SCHEMA witness_1;"
         "ALTER FUNCTION file_fdw_handler() SET SCHEMA witness_1;"
         "ALTER FUNCTION file_fdw_validator(text[],oid) SET SCHEMA witness_1;"
         "ALTER FUNCTION witness_1.file_fdw_handler() RENAME TO witness_1;"
         "ALTER FUNCTION witness_1.file_fdw_validator(text[],oid) RENAME TO witness_1", (2230,2232), '00000'),
        ('keywords', WRAPPER+'; '+SERVER+
         " OPTIONS (abort 'a', between 'b', authorization 'c', all 'd')", range(2251,2255), '00000'),
        ('permission', WRAPPER+'; '+SERVER+
         "; CREATE USER MAPPING FOR fdw_plain SERVER witness_1; SET LOCAL ROLE fdw_plain", (361,2298), '42501')]:
        with db.transaction(force_rollback=True):
            db.execute(setup)
            rows = [items[i] for i in ids]
            ctx = snapshot(db)
            actual = {}
            for i,q,c in rows:
                actual[i] = observe(db,q)
                require(actual[i]==observe(db,c) and actual[i][0]==expect, (label,i,q,actual[i][0]))
                observed[i].add(actual[i][0]=='00000')
            # A native success can still depend on evaluation of an installed validator.
            answers = dict(actual)
            for i in set(ids) & {2231,2232,2237}:
                answers[i] = ("foreign.validator",None)
            replay(binary,path,ctx,rows,answers)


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
        db.execute(INIT)
        restricted(args.binary,path,db,items)
        observed = {i:set() for i in items}
        complementary(args.binary,path,db,items,observed)
        for label,setup in SETUPS.items():
            with db.transaction(force_rollback=True):
                if setup:
                    db.execute(setup)
                ctx = snapshot(db)
                actual = {}
                for i,q,c in rows:
                    actual[i] = observe(db,q)
                    observed[i].add(actual[i][0]=='00000')
                    require(actual[i]==observe(db,c),('native rendering',label,i))
                require(digest([(i,q,actual[i][0]) for i,q,c in rows])==RESULTS[label],
                        ('changed first errors',label))
                counts[label] = dict(Counter(x[0] for x in actual.values()))
                replay(args.binary,path,ctx,rows,actual)
                if label=='absent':
                    guards(args.binary,path,ctx,items)
                    for k in (1,2):
                        handoff(args.binary,path,db,items,k)
        for i in items:
            if i<30000:
                expected = {False} if i in DUPLICATES | CONFLICTS else {False,True}
                require(observed[i]==expected,('native feasibility',i,observed[i],expected))
    print(f'Passed 60 generated and {len(CONTROLS)} control foreign catalog pairs across four snapshots and 11 complementary cases, '
          'including named handler lookup, ordering, ownership and successor handoffs.',counts)


if __name__=='__main__':
    main()
