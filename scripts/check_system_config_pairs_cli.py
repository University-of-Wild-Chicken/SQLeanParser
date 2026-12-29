#!/usr/bin/env python3
"""Replay ALTER SYSTEM in a disposable cluster with and without a registered parameter."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_extended_privilege_pairs_cli import compile_parameter_fixture
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_system_config_cli import CATALOG, PROFILE


IDS = [35,224,4771,4772,4773,4774]
REVIEWED = 'cda06a32d0e419e40176ec50c9b62762533a63b941762238a8bf4d141cf2a9ed'
ACTIONS = ['reset-all','default','set','set','default','reset']


def compact(binary,path):
    population = probes()
    queries = [population[i]['sql'] for i in IDS]
    left = typed(binary,path,queries,dict(tables=[]))
    rows = [(i,q,d['canonical']) for i,q,d in zip(IDS,queries,left,strict=True)]
    require(digest(rows)==REVIEWED,'unreviewed system configuration pairs')
    right = typed(binary,path,[c for _,_,c in rows],dict(tables=[],rawModeVariables=[]))
    for (i,q,c),a,b,action in zip(rows,left,right,ACTIONS,strict=True):
        r = a['static']
        needs = ['superuser'] if i==35 else ['parameter','file-eligibility','alter-system-privilege']
        if action=='set':
            needs.append('value-domain')
        facts = dict(kind='system-config-prerequisites',stage='catalog-check',status='unsupported',
                     resolution='registration',target=[] if i==35 else ['witness_1'],action=action,
                     obligations=['systemConfigState','idle-transaction','file-entries']+needs)
        # The stock configuration has no witness_1. The native fixture
        # below registers the same spelling in a separate backend.
        expected = dict(kind="auto-configuration-edit", parameters=[], closedLookup=True,
                        write=dict(clearAll=True, remove=[], append=[]) if i == 35 else None)
        require(r==b['static'] and a['ast']==b['ast'] and b['canonical']==c and
                r['profile']==PROFILE and r['status']==('valid' if i==35 else 'invalid') and
                r.get('diagnostic',{}).get('code')==(None if i==35 else 'postgresql.42704') and
                r['fileAction']==expected and r['staticContract']==facts and
                'outputSystemConfigState' not in r,('compact ALTER SYSTEM',i,r))
        checked_report(binary,path,c,r)
    return rows


def native(db,q):
    import psycopg
    try:
        db.execute(q)
        return '00000'
    except psycopg.Error as error:
        return error.sqlstate


def transactions(db,binary,path,rows):
    phase = path.parent/'tx.json'
    for name,wanted in [('active','25001'),('failed','25P02')]:
        phase.write_text(json.dumps(dict(phase=name)))
        for i,q,c in rows:
            for text in (q,c):
                db.execute('BEGIN')
                if name=='failed':
                    require(native(db,'SELECT 1/0')=='22012','failed phase setup')
                code = native(db,text)
                db.execute('ROLLBACK')
                proc = subprocess.run([binary,'--assurance','contract','--schema',path,'--transaction-state',phase],
                                      text=True,input=text,capture_output=True,timeout=30)
                r = json.loads(proc.stdout)
                require(proc.returncode==1 and code==wanted and r['status']=='invalid' and
                        r['diagnostic']['code']=='postgresql.'+wanted and r['refutation']=='transaction' and
                        r['staticContract']['resolution']=='transaction' and 'outputSystemConfigState' not in r,
                        ('transaction',name,i,code,r))


def replay(db,binary,path,rows,mode):
    editor = mode in ('denied','granted')
    role = 'limited' if editor else 'sqlean_test'
    parameters = [dict(name=n,domain='boolean',fileAllowed=True,mayAlter=may) for n,may in db.execute("""
        SELECT name,has_parameter_privilege(%s,name,'ALTER SYSTEM') FROM pg_settings
        WHERE name IN ('enable_indexscan','witness_1') AND vartype='bool' ORDER BY name""",(role,))]
    require(len(parameters)==(1 if mode=='absent' else 2),('parameter registration',mode,parameters))
    db.execute('ALTER SYSTEM SET enable_indexscan = off')
    if mode!='absent':
        db.execute('ALTER SYSTEM SET witness_1 = off')
    entries = db.execute(CATALOG).fetchone()[0]
    state = dict(superuser=not editor,parameters=parameters,entries=entries)
    schema = dict(tables=[],systemConfigState=state)
    left = typed(binary,path,[q for _,q,_ in rows],schema)
    right = typed(binary,path,[c for _,_,c in rows],schema)
    for (i,q,c),a,b in zip(rows,left,right,strict=True):
        r = a['static']
        require(r==b['static'] and a['ast']==b['ast'] and r['profile']==PROFILE and
                'staticContract' not in r,('registered ALTER SYSTEM',mode,i))
        for text in (q,c):
            db.execute('ALTER SYSTEM SET enable_indexscan = off')
            if mode!='absent':
                db.execute('ALTER SYSTEM SET witness_1 = off')
            require(db.execute(CATALOG).fetchone()[0]==entries,('file setup',mode,i))
            if editor:
                db.execute('SET ROLE limited')
            code = native(db,text)
            db.execute('RESET ROLE')
            after = db.execute(CATALOG).fetchone()[0]
            if mode=='absent' and i!=35:
                require(code=='42704' and after==entries and r['status']=='unsupported' and
                        r['diagnostic']['code']=='alter_system.parameter',('unregistered',mode,i,code,r))
            elif mode=='denied' or (editor and i==35):
                require(code=='42501' and after==entries and r['status']=='invalid' and
                        r['diagnostic']['code']=='postgresql.42501',('permission',mode,i,code,r))
            else:
                require(code=='00000' and r['status']=='valid' and r['outputSystemConfigState']==dict(state,entries=after)
                        and r.get('catalogUnchanged',False)==(entries==after),('file entries',mode,i,code,r,after))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as folder,local_cluster(args.local_bin) as db:
        path = Path(folder)/'state.json'
        rows = compact(args.binary,path)
        transactions(db,args.binary,path,rows)
        db.execute('CREATE ROLE limited')
        replay(db,args.binary,path,rows,'absent')
        lib = compile_parameter_fixture(args.local_bin,path)
        db.execute(psycopg.sql.SQL('LOAD {}').format(psycopg.sql.Literal(str(lib))))
        for mode in ('registered','denied','granted'):
            if mode=='granted':
                db.execute('GRANT ALTER SYSTEM ON PARAMETER witness_1 TO limited')
            replay(db,args.binary,path,rows,mode)
        db.execute('ALTER SYSTEM RESET ALL')
    print('Passed six ALTER SYSTEM pairs in four parameter and privilege states and two transaction phases.')


if __name__=='__main__':
    main()
