#!/usr/bin/env python3
"""Check range options and composite alteration passes against isolated PostgreSQL catalogs."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_composite_alterations_cli import state_query
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_structured_types_cli import PROFILE


IDS = [328,1159,1163,1164,1165,1166,1180,1182,1184,1185,2675,6467,6469,6471,6472]
REVIEWED = '58d1e3e44b99681d307326c745bebba95ba8d122c49c821c5a03c8b89f0d95b2'
IMPOSSIBLE = {328,1159,1163,1166,1185,2675,6472}
SETUPS = {
    'absent': '',
    'column': 'CREATE TYPE witness_1 AS (witness_1 INT)',
    'other': 'CREATE TYPE witness_1 AS (x INT); CREATE COLLATION witness_1 FROM "C"',
    'table': 'CREATE TABLE witness_1(i int)',
    'collation': 'CREATE TYPE witness_1 AS (witness_1 INT); CREATE COLLATION witness_1 FROM "C"',
}
QUERY = state_query(arrays={'_int4'},collations=('C','default','test0','witness_1'))


def compact(binary,path):
    population = probes()
    queries = [population[i]['sql'] for i in IDS]
    left = typed(binary,path,queries,dict(tables=[]))
    rows = [(i,q,d['canonical']) for i,q,d in zip(IDS,queries,left,strict=True)]
    require(digest(rows)==REVIEWED,'unreviewed structured type production pairs')
    right = typed(binary,path,[c for _,_,c in rows],dict(tables=[],rawModeVariables=[]))
    for (i,q,c),a,b in zip(rows,left,right,strict=True):
        r = a['static']
        action = 'range' if i in (328,2675) else 'alter'
        status,code = (('invalid','structured_type.shape') if i in IMPOSSIBLE else
                       ('unsupported','structured_type.coverage'))
        n = 3 if i==1163 else 2 if i in {1159,1164,1165,1166} else 1
        facts = dict(kind='structured-type-prerequisites',stage='catalog-check',status=status,
                     action=action,count=n,resolution='type-definition' if i in IMPOSSIBLE else 'lookup',
                     target=['witness_1']*(2 if i==2675 else 1),
                     obligations=[dict(field='structuredTypeState',type='StructuredTypeContract.State')])
        require(r==b['static'] and a['ast']==b['ast'] and b['canonical']==c, ('type rendering',i))
        checked_report(binary,path,c,r)
        if i not in IMPOSSIBLE:
            from check_type_transitions_cli import generated
            r = generated(i,r)
        require(r['profile']==PROFILE and r['status']==status and r['diagnostic']['code']==code and
                r['staticContract']==facts and 'outputStructuredTypeState' not in r,('type shape',i,r))
    return rows


def snapshot(db):
    return db.execute(QUERY).fetchone()[0]


def observe(db,q):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(q)
            return '00000',snapshot(db)
    except psycopg.Error as error:
        return error.sqlstate,None


def replay(db,binary,path,rows,mode,setup):
    accepted = set()
    with db.transaction(force_rollback=True):
        if setup:
            db.execute(setup)
        before = snapshot(db)
        state = dict(tables=[],structuredTypeState=before)
        left = typed(binary,path,[q for _,q,_ in rows],state)
        right = typed(binary,path,[c for _,_,c in rows],state)
        for (i,q,c),a,b in zip(rows,left,right,strict=True):
            r = a['static']
            code,after = observe(db,q)
            require((code,after)==observe(db,c) and a['ast']==b['ast'] and r==b['static'] and
                    'staticContract' not in r,('type replay',mode,i,code))
            if after is None:
                require(r['status']=='invalid' and r['diagnostic']['code']=='postgresql.'+code and
                        'outputStructuredTypeState' not in r,('type rejection',mode,i,code,r))
            else:
                accepted.add(i)
                require(i not in IMPOSSIBLE and r['status']=='valid' and r['outputStructuredTypeState']==after,
                        ('type transition',mode,i,r.get('diagnostic')))
                if i in {1180,1182,1184,6467,6469,6471}:
                    attr = after['alterRelations'][0]['layout'][-1]
                    require(attr['oid']==(23 if i in {1180,6467} else 1007),('SETOF attribute',mode,i,attr))
        require(snapshot(db)==before,('structured type rollback',mode))
    return accepted


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as folder,local_cluster(args.local_bin) as db:
        path = Path(folder)/'schema.json'
        rows = compact(args.binary,path)
        db.execute('CREATE SCHEMA app; CREATE SCHEMA later; CREATE SCHEMA blocked; SET search_path=app,later,pg_catalog')
        accepted = {mode: replay(db,args.binary,path,rows,mode,setup) for mode,setup in SETUPS.items()}
        require(not accepted['absent'] and set.union(*accepted.values())==set(IDS)-IMPOSSIBLE,accepted)
    print('Passed 15 structured type pairs in five inventories, including seven structural rejections.')


if __name__=='__main__':
    main()
