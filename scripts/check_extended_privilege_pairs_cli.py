#!/usr/bin/env python3
"""PostgreSQL 16.15 large-object, routine and parameter privileges on rollback snapshots."""
import argparse
import hashlib
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_extended_privileges_cli import observations, parameter_rows, PARAMS, PROFILE
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import ROLES, catalog_row
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes

RANGES = [(2122,2130), (3189,3191), (3195,3195), (3201,3203), (3215,3217), (3221,3222),
          (3228,3230), (3243,3245), (3249,3250), (3256,3258), (3282,3290), (3296,3298), (3307,3309)]
SETUPS = {
    'absent': '',
    'present': """
      CREATE SCHEMA witness_1;
      CREATE FUNCTION public."authorization"() RETURNS integer RETURN 1;
      CREATE PROCEDURE witness_1.p() LANGUAGE SQL AS 'SELECT 1';
      CREATE FUNCTION witness_1.f(int) RETURNS integer RETURN $1;
      CREATE AGGREGATE witness_1.sum_int(int) (SFUNC=int4pl,STYPE=int);
      SELECT lo_create(1), lo_create(4294967295), lo_create(2147483648), lo_create(2454267026);
    """,
    'overloaded': """
      CREATE SCHEMA witness_1;
      CREATE PROCEDURE public."authorization"() LANGUAGE SQL AS 'SELECT 1';
      CREATE FUNCTION public."authorization"(int) RETURNS integer RETURN 1;
      CREATE FUNCTION public."authorization"(text) RETURNS integer RETURN 1;
      GRANT SET ON PARAMETER witness_1.witness_1 TO pg_monitor;
    """,
}

# The prefix conversion uses the pinned host's unsigned long. Intermediate
# cases distinguish integer tokens (parsed as values) from FCONST spelling.
OID_CASES = [
    ('4294967296','22003'), ('-2147483649','22003'), ('4294967295',None), ('-2147483648',None),
    ('-1',None), ('-0',None), ('+1.2','22P02'), ('1.0','22P02'), ('1e2','22P02'), ('1e-1','22P02'),
    ('0004294967295','22P02'), ('00022222222222',None), ('0x80000000',None), ('0x8000_0000','22P02'),
    ('0b10000000000000000000000000000000',None), ('0o20000000000','22P02'), ('1_000_000_000_000','22P02'),
    ('0x0001',None), ('0b001',None), ('0o001',None), ('0_1',None), ('0001',None),
    ('18446744073709551615',None), ('18446744073709551616','22003'), ('18446744071562067968',None),
    ('18446744071562067967','22003'), ('-18446744069414584321',None), ('-18446744073709551616','22003'),
    ('18446744073709551615.0','22P02'), ('18446744073709551616.0','22003'),
]
CONTROLS = [
    ('GRANT ALL ON LARGE OBJECT 1.25 TO absent_user','22P02'),
    ('GRANT ALL ON LARGE OBJECT 1, 1.25 TO CURRENT_ROLE',None),
    ('GRANT ALL ON LARGE OBJECT 1.25 TO CURRENT_ROLE GRANTED BY absent_user',None),
    ('GRANT ALL ON LARGE OBJECT 1.25 TO CURRENT_USER GRANTED BY CURRENT_USER','22P02'),
    ('GRANT ALL ON LARGE OBJECT 1.25 TO CURRENT_ROLE GRANTED BY CURRENT_ROLE','22P02'),
    ('GRANT ALL ON LARGE OBJECT 1.25 TO CURRENT_ROLE GRANTED BY SESSION_USER',None),
    ('GRANT ALL ON LARGE OBJECT 1.25 TO CURRENT_ROLE GRANTED BY pg_monitor',None),
    ('GRANT ALL ON LARGE OBJECT 1.25 TO CURRENT_ROLE GRANTED BY PUBLIC',None),
    ('GRANT nonsense ON LARGE OBJECT 1.25 TO unknown_name','22P02'),
    ('GRANT ALL ON LARGE OBJECT 1.25 TO PUBLIC WITH GRANT OPTION','22P02'),
    ('REVOKE ALL ON LARGE OBJECT -2147483649 FROM SESSION_USER','22003'),
    ('GRANT SELECT ON LARGE OBJECT 1, -1 TO pg_monitor',None),
    ('GRANT ALL ON FUNCTION unavailable TO CURRENT_ROLE',None),
    ('GRANT ALL ON FUNCTION "authorization"(integer) TO pg_monitor',None),
    ('REVOKE ALL ON ALL ROUTINES IN SCHEMA unavailable FROM CURRENT_ROLE',None),
    ('GRANT ALL ON ALL ROUTINES IN SCHEMA witness_1 TO pg_monitor',None),
    ('GRANT SET ON PARAMETER witness_1.witness_1 TO pg_monitor WITH GRANT OPTION',None),
    ('REVOKE SET ON PARAMETER witness_1.witness_1 FROM pg_monitor',None),
] + [(f'GRANT SELECT ON LARGE OBJECT {v} TO CURRENT_USER',code) for v,code in OID_CASES]
EARLY = {i:'22P02' for i in list(range(2122,2125))+list(range(2126,2131))+[3221,3249]}
EARLY.update({30000+j:code for j,(_,code) in enumerate(CONTROLS) if code})
# The initial catalog can check the issuer and the first large-object address.
# Unlike EARLY, these errors depend on the role and object inventory.
INITIAL = {30001:'42704',30002:'42704',30005:'22P02',30006:'0A000',30007:'42704'}
REVIEWED = '54f9e690e3461596cdaa74ff62c0ddeda71e330574214ae371a4d2ca0ab1e15f'
STATES = {
    'absent': '6348384d8b56d10cee20f448563824e1d97dfbcfbe83542e05fd5f23dbbce8b8',
    'present': '990deb856a727db5915134d7b7b6ac96ad454bbe9fe202f5bba8c2c4278b2cb4',
    'overloaded': 'e4a682440d7ab6f8b03bc52d165955ccaf233c00eb250e870ad89c2c7b8546a2',
}
ROUTINES = ['authorization','unavailable']
QUERIES = [
    catalog_row('pg_namespace','nspname','nspowner',"nspname IN ('witness_1','public','unavailable','pg_catalog')"),
    catalog_row('pg_proc','proname','proowner',
                "proname IN ('authorization','unavailable') OR pronamespace=to_regnamespace('witness_1')",
                ns='pronamespace',kind='prokind',args='proargtypes::oid[]',acl='proacl'),
    catalog_row('pg_type','typname','typowner',"oid IN (23,25)",ns='typnamespace',kind='typtype'),
    catalog_row('pg_largeobject_metadata','o.oid::text','lomowner','true',acl='lomacl'),
]
OBJECTS = 'SELECT json_agg(obj) FROM ('+' UNION ALL '.join(QUERIES)+') q'
ACTORS = ROLES.replace('ACTOR','current_user')+" WHERE rolname IN (current_user,session_user,'pg_monitor','pg_database_owner')"


def scalar(db,query):
    value, = db.execute(query).fetchone()
    return value


def snapshot(db):
    rows = scalar(db,OBJECTS)
    ctx = scalar(db,"""SELECT json_build_object('database',current_database(),'actor',current_user,
         'sessionUser',session_user,'roles',("""+ACTORS+"""),'searchPath',current_schemas(true),
         'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')))""")
    require(ctx['searchPath']==['pg_catalog','public'] and scalar(db,'SELECT pg_my_temp_schema()=0'),
            'unexpected routine search path')
    oids = [r['oid'] for r in rows if r['catalog']=='pg_proc']
    args = db.execute("SELECT oid,coalesce(proallargtypes,proargtypes::oid[]) FROM pg_proc WHERE oid=ANY(%s::oid[])",
                      (oids,)).fetchall()
    names = dict(owners=dict(ctx,objects=rows),relations=[],members=[],
                 signatures=[dict(oid=oid,allArgs=types) for oid,types in args])
    graph = dict(names=names,columns=[],temporarySchema=None,additional=[],dependencies=[],closed=[],pinned=[])
    registry = dict(bootstrap=scalar(db,"SELECT rolname FROM pg_roles WHERE oid=10"),
                    knownParameters=scalar(db,"SELECT json_agg(name ORDER BY name) FROM pg_settings"),
                    parameterAliases=[],parameterAcls=scalar(db,PARAMS),closedRoutineNames=ROUTINES,
                    completeRoutineSchemas=['witness_1'],closedLargeObjects=[0,1,4294967295,2147483648,2454267026])
    return dict(tables=[],routineDropState=graph,extendedPrivilegeState=registry)


def observe(db,text):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            return '00000',observations(scalar(db,OBJECTS)),parameter_rows(scalar(db,PARAMS))
    except psycopg.Error as exc:
        return exc.sqlstate,None,None


def inputs():
    rows = probes()
    ids = [i for a,b in RANGES for i in range(a,b+1)]
    require(len(ids)==47==len(set(ids)) and all(rows[i]['mode']=='default' for i in ids),ids)
    return [(i,rows[i]['sql']) for i in ids]+[(30000+j,q) for j,(q,_) in enumerate(CONTROLS)]


def compare(model,observed,case):
    code,objects,params = observed
    require(model['profile']==PROFILE,(case,model['profile']))
    if code=='00000':
        require(model['status']=='valid',(case,model.get('diagnostic')))
        actual = observations(model['outputRoutineDropState']['names']['owners']['objects'])
        selected = parameter_rows(model['outputExtendedPrivilegeState']['parameterAcls'])
        require((actual,selected)==(objects,params),('stored ACLs',case,actual,selected,objects,params))
    else:
        expected = ('unsupported',code) if code.startswith('extended_privilege.') else ('invalid','postgresql.'+code)
        require((model['status'],model.get('diagnostic',{}).get('code'))==expected and
                not any(k.startswith('output') for k in model),('privilege diagnostic',case,expected,model))


def compact(i, cmd, contract):
    require(
        contract["kind"] == "extended-privilege-prerequisites"
        and contract["stage"] == "catalog-check"
        and contract["conditions"]
        and contract["status"] == "valid"
        and contract["resolution"] == "conditional-owner-edit"
        and contract["obligations"]
        == [
            dict(field="routineDropState", type="RoutineDropContract.State"),
            dict(field="extendedPrivilegeState", type="ExtendedPrivilegeContract.State"),
        ],
        ("compact contract", i, contract),
    )
    edit, payload = next(iter(cmd["edit"].items()))
    require(
        contract["edit"] == dict(payload, operation=edit)
        and contract["privileges"] == dict(all=True, columns=[])
        and contract["grantor"] is None
        and contract["grantees"] == ["CURRENT_ROLE"],
        ("compact command", i, cmd),
    )
    kind, body = next(iter(cmd["targets"].items()))
    if kind == "parameters":
        target = dict(
            catalog="pg_parameter_acl", paths=body["paths"], customNames=[len(p) > 1 for p in body["paths"]]
        )
    elif kind == "largeObjects":
        target = dict(catalog="pg_largeobject", oids=body["oids"])
    elif kind == "routines":
        target = dict(
            catalog="pg_proc",
            kind=body["kind"].upper(),
            routines=[dict(path=t["path"], arity=None) for t in body["targets"]],
        )
    else:
        target = dict(catalog="pg_proc", kind=body["kind"].upper(), schemas=body["schemas"])
    require(contract["target"] == target, ("compact target", i, target, contract))


def registrations(binary,path,pairs):
    """Keep the original registration obligations outside the empty profile."""
    rows = [p for p in pairs if p[0] in INITIAL]
    supplied = dict(tables=[dict(name='t',columns=[dict(name='i',type='integer')])])
    left = typed(binary,path,[s for i,s,c in rows],supplied)
    right = typed(binary,path,[c for i,s,c in rows],supplied)
    result = {}
    for (i,s,c),a,b in zip(rows,left,right,strict=True):
        model = a['static']
        require(a['ast']==b['ast'] and a['canonical']==b['canonical']==c and model==b['static'],
                ('supplied round trip',i))
        compare(model,('extended_privilege.catalog',None,None),(i,s))
        plan = model['staticContract']
        require(model['evidence']=='none' and 'controlPrincipal' not in model and
                'externalConditions' not in model and 'priorDiagnostic' not in model and
                plan['kind']=='extended-privilege-prerequisites' and plan['stage']=='catalog-check' and
                plan['resolution']=='registration' and plan['status']=='unsupported' and
                plan['obligations']==[dict(field='routineDropState',type='RoutineDropContract.State'),
                                      dict(field='extendedPrivilegeState',type='ExtendedPrivilegeContract.State')] and
                plan['target']==dict(catalog='pg_largeobject',
                                     oids=a['ast']['extendedPrivileges']['command']['targets']['largeObjects']['oids']),
                ('deferred issuer or OID',i,model))
        for sql in (s,c):
            checked_report(binary,path,sql,model)
        result[i] = model
    return result


def verify(binary,path,env,pairs,expected):
    deferred = registrations(binary,path,pairs) if env==dict(tables=[]) else {}
    left = typed(binary,path,[s for i,s,c in pairs],env)
    right = typed(binary,path,[c for i,s,c in pairs],env)
    jobs = []
    for (i,s,c),a,b in zip(pairs,left,right,strict=True):
        require(a['ast']==b['ast'] and 'extendedPrivileges' in a['ast'] and
                a['canonical']==b['canonical']==c and a['static']==b['static'],('round trip',i,s))
        if i in deferred:
            model = a['static']
            code = INITIAL[i]
            compare(model,(code,None,None),(i,s))
            prior = deferred[i]
            conditions = model['externalConditions']
            require(len(conditions)==3 and 'bootstrap superuser' in conditions[0] and
                    'large objects' in conditions[2] and
                    model==dict(prior,status='invalid',priorDiagnostic=prior['diagnostic'],
                                diagnostic=dict(code='postgresql.'+code,
                                                message='Initial catalog check failed at privilege-lookup'),
                                controlPrincipal=dict(rule='privilege-lookup',sqlstate=code),
                                externalConditions=conditions),('initial privilege lookup',i,model))
        elif env==dict(tables=[]) and i not in EARLY:
            from check_extended_acl_actions_cli import effect, inspect
            cmd = a['ast']['extendedPrivileges']['command']
            inspect(i,a['static'],cmd,effect(cmd))
            if i<30000:
                compact(i,cmd,a['static']['staticContract'])
        else:
            compare(a['static'],expected[i],(i,s))
            require('staticContract' not in a['static'],('registry or OID precedence',i))
        jobs.extend((sql,a['static']) for sql in (s,c))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda job: checked_report(binary,path,*job),jobs))


def guarded(binary,path,pairs,env):
    by_id = {i:(i,s,c) for i,s,c in pairs}
    for i,remove in [(2125,'closedLargeObjects'),(3189,'closedRoutineNames'),(3201,'completeRoutineSchemas')]:
        missing = deepcopy(env)
        missing['extendedPrivilegeState'][remove] = []
        verify(binary,path,missing,[by_id[i]],{i:('extended_privilege.scope',None,None)})
    # A partial or inconsistent registry must still be diagnosed, including
    # when the first OID alone would be rejected with no registry supplied.
    repeated = deepcopy(env)
    repeated['extendedPrivilegeState']['closedLargeObjects'].append(1)
    oversized = deepcopy(env)
    oversized['extendedPrivilegeState']['closedLargeObjects'].append(2**32)
    for missing in [repeated,oversized,dict(tables=[],extendedPrivilegeState=env['extendedPrivilegeState']),
                    dict(tables=[],routineDropState=env['routineDropState'])]:
        verify(binary,path,missing,[by_id[2122]],{2122:('extended_privilege.catalog',None,None)})


    # An omitted role or schema cannot prove nonexistence in a projected inventory.
    projected = deepcopy(env)
    owner = projected['routineDropState']['names']['owners']
    owner['closedNames'] = []
    rows = [by_id[30002],by_id[30014]]
    verify(binary,path,projected,rows,{i:('extended_privilege.scope',None,None) for i,s,c in rows})
    owner['closedNames'] = [['pg_authid','absent_user'],['pg_namespace','unavailable']]
    verify(binary,path,projected,rows,{30002:('42704',None,None),30014:('3F000',None,None)})


def shifted_role(binary,path,db,pairs):
    codes = {30003:'22P02',30004:'22P02',30005:'0A000',30006:'22P02'}
    rows = [p for p in pairs if p[0] in codes]
    with db.transaction(force_rollback=True):
        db.execute('SET LOCAL ROLE pg_monitor')
        require(scalar(db,'SELECT current_user<>session_user'),'role unchanged')
        env = snapshot(db)
        for i,s,c in rows:
            require(observe(db,s)==observe(db,c)==(codes[i],None,None),('issuer precedence',i))
        verify(binary,path,env,rows,{i:(code,None,None) for i,code in codes.items()})


def compile_parameter_fixture(bins, path):
    source = Path(__file__).resolve().parents[1] / "fixtures/parameter_privileges/registered.c"
    require(
        hashlib.sha256(source.read_bytes()).hexdigest()
        == "8946f88e89086f53a9a9dcc3169cbc13c0d0792dbced0a113c349657894f54bf",
        "parameter fixture changed",
    )
    inc = bins.resolve().parents[3] / "include/postgresql/16/server"
    if not (inc / "postgres.h").is_file():
        inc = Path(subprocess.check_output([bins / "pg_config", "--includedir-server"], text=True).strip())
    lib = path.parent / "registered.so"
    subprocess.run(["cc", "-shared", "-fPIC", "-I", inc, source, "-o", lib], check=True)
    return lib


def parameter_controls(binary, path, db, pairs, bins):
    """Register single-component names locally, after all stock session checks."""
    import psycopg

    lib = compile_parameter_fixture(bins, path)
    selected = [p for p in pairs if p[0] in {3195, 3222, 3250, *range(3282, 3291)}]
    plain = {3195, 3283, 3284, 3285, 3286, 3287}
    revoke = {3222, 3250}

    def replay(expected):
        env = snapshot(db)
        results = {}
        for i, s, c in selected:
            observed = observe(db, s)
            require(
                observed == observe(db, c) and observed[0] == expected(i),
                ("parameter ACL", i, observed[0], expected(i)),
            )
            results[i] = observed
        verify(binary, path, env, selected, results)

    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL ROLE pg_monitor")
        replay(lambda i: "42602" if i in plain else "00000" if i in revoke else "42501")
    db.execute(psycopg.sql.SQL("LOAD {}").format(psycopg.sql.Literal(str(lib))))
    with db.transaction(force_rollback=True):
        db.execute("GRANT ALL ON PARAMETER witness_1 TO CURRENT_ROLE WITH GRANT OPTION")
        env = snapshot(db)["extendedPrivilegeState"]
        require(
            {"witness_1", "abort", "between"} <= set(env["knownParameters"]) and env["parameterAcls"],
            "module registration or prior grant missing",
        )
        replay(lambda i: "00000")
        db.execute("SET LOCAL ROLE pg_monitor")
        replay(lambda i: "42501")
    # A stored grant can turn the denial into a warning. Its presence
    # must prevent the direct-owner absence rule from firing.
    with db.transaction(force_rollback=True):
        db.execute("GRANT SET ON PARAMETER witness_1 TO pg_monitor")
        db.execute("SET LOCAL ROLE pg_monitor")
        row = next(p for p in selected if p[0] == 3195)
        require(observe(db, row[1])[0] == observe(db, row[2])[0] == "00000", "warning control")
        verify(binary, path, snapshot(db), [row], {3195: ("extended_privilege.scope", None, None)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    rows = inputs()
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'schema.json'
        left = typed(args.binary,path,[s for i,s in rows],dict(tables=[]))
        pairs = [(i,s,r['canonical']) for (i,s),r in zip(rows,left,strict=True)]
        require(digest(pairs)==REVIEWED,('unreviewed privilege cases',digest(pairs)))
        verify(args.binary,path,dict(tables=[]),pairs,
               {i:(EARLY.get(i,'extended_privilege.catalog'),None,None) for i,s,c in pairs})
        counts = {}
        with local_cluster(args.local_bin) as db:
            shifted_role(args.binary,path,db,pairs)
            for label,prep in SETUPS.items():
                with db.transaction(force_rollback=True):
                    if prep:
                        db.execute(prep)
                    env = snapshot(db)
                    expected = {}
                    for i,s,c in pairs:
                        expected[i] = observe(db,s)
                        require(expected[i]==observe(db,c),('native round trip',label,i))
                        if i in EARLY:
                            require(expected[i][0]==EARLY[i],('first OID',i,expected[i][0]))
                        if label=='absent' and i in INITIAL:
                            require(expected[i][0]==INITIAL[i],('initial issuer or OID',i,expected[i][0]))
                    require(digest([(i,r[0]) for i,r in expected.items()])==STATES[label],
                            ('native first errors',label))
                    counts[label] = dict(sorted(Counter(r[0] for r in expected.values()).items()))
                    verify(args.binary,path,env,pairs,expected)
                    if label=='present':
                        guarded(args.binary,path,pairs,env)
            parameter_controls(args.binary,path,db,pairs,args.local_bin)
    print(f'Passed 47 extended privilege pairs and {len(CONTROLS)} controls, both spellings and '
          f'assurance tiers, including {len(EARLY)} early errors, 11 registry checks, four issuer controls and 37 parameter replays.',counts)


if __name__=='__main__':
    main()
