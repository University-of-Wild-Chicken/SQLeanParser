#!/usr/bin/env python3
"""Compare stored routine, large-object and configuration-parameter ACLs with PostgreSQL 16."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT
from check_base_types_cli import canonical, invoke
from check_create_schema_cli import native
from check_object_owner_cli import catalog_row
from check_postgresql_cli import connection
from check_routine_drop_catalog_cli import SEARCH, inventory, state_for

PROFILE='sqlean-pg16-routine-lo-parameter-privileges-v0.1'
SETUP="""
CREATE SCHEMA r_drop; CREATE SCHEMA r_alt; CREATE SCHEMA s; CREATE SCHEMA testns;
SET search_path=r_drop,r_alt,pg_catalog,public;
CREATE ROLE bob; CREATE ROLE carol;
CREATE ROLE regress_heaptest_role; CREATE ROLE regress_role_joe; CREATE ROLE regress_priv_user3;
CREATE ROLE regress_minimal; CREATE ROLE regress_log_memory; CREATE ROLE regress_priv_user2;
CREATE ROLE regress_host_resource_admin; CREATE ROLE regress_dblink_user; CREATE ROLE regress_testrolx;
CREATE ROLE regress_pg_walinspect;
CREATE FUNCTION f(int) RETURNS int RETURN $1; CREATE FUNCTION f(text) RETURNS text RETURN $1;
CREATE FUNCTION r_alt.f(int) RETURNS int RETURN $1; CREATE PROCEDURE p(int) LANGUAGE sql AS 'SELECT 1';
CREATE FUNCTION s.const() RETURNS int RETURN 1; CREATE FUNCTION testns.sample() RETURNS int RETURN 1;
CREATE PROCEDURE testns.pc(int) LANGUAGE sql AS 'SELECT 1';
CREATE AGGREGATE testns.tot(int) (SFUNC=int4pl, STYPE=int4);
CREATE PROCEDURE priv_testproc1(int) LANGUAGE sql AS 'SELECT 1';
CREATE FUNCTION priv_testfunc1(int) RETURNS int RETURN $1; CREATE FUNCTION priv_testfunc2(int) RETURNS int RETURN $1;
CREATE AGGREGATE priv_testagg1(int) (SFUNC=int4pl, STYPE=int4);
SELECT lo_create(1001); SELECT lo_create(2001); SELECT lo_create(2002);
GRANT EXECUTE ON FUNCTION f(int) TO bob WITH GRANT OPTION;
GRANT SELECT,UPDATE ON LARGE OBJECT 1001 TO bob WITH GRANT OPTION;
GRANT SET ON PARAMETER work_mem TO bob WITH GRANT OPTION;
"""
PARAMS="""SELECT coalesce(json_agg(json_build_object('name',parname,'acl',
    (SELECT coalesce(json_agg(json_build_object('grantor',pg_get_userbyid(g.grantor),
    'grantee',CASE WHEN g.grantee<>0 THEN pg_get_userbyid(g.grantee) END,'privilege',g.privilege_type,
    'grantable',g.is_grantable)),'[]') FROM aclexplode(paracl) g))),'[]') FROM pg_parameter_acl"""
CASES=["GRANT EXECUTE ON FUNCTION f(integer),f(text) TO carol",
       "REVOKE GRANT OPTION FOR EXECUTE ON FUNCTION f(int) FROM bob",
       "REVOKE EXECUTE ON PROCEDURE p(int) FROM PUBLIC",
       "GRANT EXECUTE ON ROUTINE testns.tot(int),testns.pc(int) TO bob WITH GRANT OPTION",
       "GRANT EXECUTE ON FUNCTION f(int) TO CURRENT_ROLE WITH GRANT OPTION",
       "GRANT ALL ON ALL ROUTINES IN SCHEMA testns,s TO carol",
       "GRANT SELECT,UPDATE ON LARGE OBJECT 2001,2002 TO bob",
       "REVOKE GRANT OPTION FOR UPDATE ON LARGE OBJECT 1001 FROM bob",
       "GRANT SET, ALTER SYSTEM ON PARAMETER \"CUSTOM.GUC\",work_mem TO carol WITH GRANT OPTION",
       "REVOKE GRANT OPTION FOR SET ON PARAMETER work_mem FROM bob",
       "REVOKE ALL ON PARAMETER work_mem FROM bob",
       "REVOKE ALL ON PARAMETER absent FROM bob",
       "GRANT SELECT ON PARAMETER absent TO bob",
       "GRANT SET ON PARAMETER absent TO carol", "GRANT EXECUTE ON FUNCTION f TO bob",
       "GRANT EXECUTE ON PROCEDURE f(int) TO bob","GRANT EXECUTE(foo) ON FUNCTION f(int) TO bob",
       "GRANT bogus ON FUNCTION f(int) TO bob","GRANT EXECUTE ON ROUTINE f(int) TO PUBLIC WITH GRANT OPTION",
       "GRANT USAGE ON PROCEDURE p(int) TO bob","GRANT ALL ON LARGE OBJECT 999 TO bob",
       "GRANT ALL ON LARGE OBJECT 4294967296 TO bob","GRANT ALL ON LARGE OBJECT 1.25 TO bob",
       "GRANT ALL ON PARAMETER work_mem TO bob GRANTED BY carol",
       "GRANT ALL ON ALL ROUTINES IN SCHEMA absent TO bob"]
TARGETS=re.compile(r"\bON\s+(?:ALL\s+)?(?:FUNCTIONS?|PROCEDURES?|ROUTINES?|PARAMETER|LARGE\s+OBJECT)\b",re.I)

def observations(rows):
    return sorted((r['catalog'],r['oid'],normalize_acl(r.get('acl'))) for r in rows if r['catalog'] in ('pg_proc','pg_largeobject'))

def normalize_acl(acl):
    if acl is None:
        return None
    return sorted((a['grantor'],a['grantee'] or '',a['privilege'],a['grantable']) for a in acl)

def parameter_rows(rows):
    return sorted((r['name'],normalize_acl(r['acl'])) for r in rows)

def fixtures(exe):
    corpora=([json.loads(x) for x in (ROOT/'fixtures/statement_families/concrete.jsonl').read_text().splitlines()],
             json.loads((ROOT/'fixtures/postgresql_grammar/synthetic.json').read_text()))
    selected=[]
    for rows,expected in zip(corpora,(100,98)):
        count=0
        for r in rows:
            if r.get('grammar_family') not in ['GrantStmt','RevokeStmt']:
                continue
            sql=r['sql']
            if ' . * ' in sql:
                assert invoke(exe,['--assurance','syntax'],sql).returncode!=0
                continue
            text=canonical(exe,sql)
            assert canonical(exe,text)==text
            count+=1
            if TARGETS.search(sql):
                selected.append(sql)
        assert count==expected
    return selected

def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--local-bin',required=True)
    args.add_argument('--exe',type=Path,default=ROOT/'.lake/build/bin/sqlean')
    args=args.parse_args()
    exe=args.exe.resolve()
    rows=fixtures(exe)
    schemas="'r_drop','r_alt','s','testns','public','pg_catalog'"
    interesting="""pronamespace IN ('r_drop'::regnamespace,'r_alt'::regnamespace,'s'::regnamespace,'testns'::regnamespace)
        OR (pronamespace='pg_catalog'::regnamespace AND proname IN ('int8','pg_log_backend_memory_contexts'))"""
    queries=[catalog_row('pg_namespace','nspname','nspowner','nspname IN ('+schemas+')'),
             catalog_row('pg_proc','proname','proowner',interesting,ns='pronamespace',kind='prokind',args='proargtypes::oid[]',acl='proacl'),
             catalog_row('pg_type','typname','typowner',"""typnamespace='pg_catalog'::regnamespace AND typname IN
                ('regclass','bool','text','int8','int4','int2','pg_lsn')""",ns='typnamespace',kind='typtype'),
             catalog_row('pg_largeobject_metadata','o.oid::text','lomowner','true',acl='lomacl')]
    with connection(args) as pg,TemporaryDirectory() as tmp:
        native(pg,SETUP)
        assert int(native(pg,'SHOW server_version_num'))//10000==16
        actor=native(pg,'SELECT current_user')
        ctx=state_for(pg,actor,inventory(pg,queries,lambda _objs:set()))
        pg_rows="SELECT json_agg(obj) FROM ("+" UNION ALL ".join(queries)+") q"
        closed={o['name'] for o in ctx['names']['owners']['objects'] if o['catalog']=='pg_proc'}
        closed.update(['authorization','verify_heapam','testagg5','testagg4','testagg9','citext_eq','setter',
                       'pg_get_wal_stats','dblink_connect_u','gf1','witness_1'])
        st=dict(bootstrap=native(pg,"SELECT rolname FROM pg_roles WHERE oid=10"),
                knownParameters=json.loads(native(pg,'SELECT json_agg(name) FROM pg_settings')),parameterAliases=[],
                parameterAcls=json.loads(native(pg,PARAMS)),closedRoutineNames=sorted(closed),
                completeRoutineSchemas=['s','r_drop','r_alt','testns'],closedLargeObjects=[1001,2001,2002,999])
        path=Path(tmp)/'catalog.json'
        path.write_text(json.dumps({'tables':[],'routineDropState':ctx,'extendedPrivilegeState':st}))
        successes=errors=0
        for sql in list(dict.fromkeys(rows+CASES)):
            for text in [sql,canonical(exe,sql)]:
                observed=subprocess.run([*pg,'-XAtq','-v','ON_ERROR_STOP=1','-v','VERBOSITY=verbose'],
                    input='BEGIN;'+SEARCH+text.rstrip(';')+';'+pg_rows+';'+PARAMS+';ROLLBACK;',capture_output=True,text=True,timeout=25)
                reports=[]
                for tier,good,bad in [('contract','valid','invalid'),('checked','checked','rejected')]:
                    proc=invoke(exe,['--assurance',tier,'--schema',str(path)],text)
                    out=json.loads(proc.stdout)
                    status=bad if observed.returncode else good
                    assert (proc.returncode,out['status'],out['profile'])==(EXIT_CODES[status],status,PROFILE),(sql,out,observed.stderr)
                    reports.append(out)
                if observed.returncode:
                    code=re.search(r'ERROR:  ([0-9A-Z]{5}):',observed.stderr).group(1)
                    assert all(o['diagnostic']['code']=='postgresql.'+code for o in reports),(text,code,reports[0])
                    errors+=1
                else:
                    objs,pa=map(json.loads,observed.stdout.splitlines())
                    for out in reports:
                        predicted=out['outputRoutineDropState']['names']['owners']['objects']
                        assert observations(objs)==observations(predicted),(text,observations(objs),observations(predicted))
                        assert parameter_rows(pa)==parameter_rows(out['outputExtendedPrivilegeState']['parameterAcls']),(text,pa,out)
                    successes+=1
    print(f'Passed 198 native-valid GRANT/REVOKE syntax round trips, 2 excluded actions, {len(rows)} extended upstream/generated '
          f'fixtures and {successes} native catalog plus {errors} SQLSTATE comparisons in both assurance tiers.')

if __name__=='__main__':
    main()
