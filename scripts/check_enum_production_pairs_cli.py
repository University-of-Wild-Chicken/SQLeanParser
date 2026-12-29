#!/usr/bin/env python3
"""Check enum production pairs against absent, empty and populated PostgreSQL 16 enums."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_enum_actions_cli import inspect
from check_enum_ddl_cli import initial
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes


IDS = [21,149,150,151,327,2673,2674,*range(2793,2802)]
REVIEWED = '61756aadea05633d59571befd96611a18ff6b7f49564010893c35be848fc6b6e'
CREATE = {327,2673,2674,2793,2794}
IMPOSSIBLE = {149,150,151,2793,2794,2797,2799,2801}
GUARDED = {2796,2798,2800}


def compact(binary,path):
    population = probes()
    queries = [population[i]['sql'] for i in IDS]
    left = typed(binary,path,queries,dict(tables=[]))
    rows = [(i,q,d['canonical']) for i,q,d in zip(IDS,queries,left,strict=True)]
    require(digest(rows)==REVIEWED,'unreviewed enum production pairs')
    right = typed(binary,path,[c for _,_,c in rows],dict(tables=[],rawModeVariables=[]))
    for (i,q,c),a,b in zip(rows,left,right,strict=True):
        r = a['static']
        cmd = a['ast']['enumDDL']['command']
        action = 'add-if-absent' if i in GUARDED else next(iter(cmd['edit']))
        require(r==b['static'] and a['ast']==b['ast'] and b['canonical']==c and
                r['profile']=='sqlean-pg16-enum-ddl-v0.1' and 'outputCatalog' not in r and
                r['staticContract']['action']==action,
                ('compact enum',i,r))
        if i in IMPOSSIBLE:
            facts = dict(kind='enum-prerequisites',stage='catalog-check',status='invalid',action=action,
                         resolution='labels',target=[x for x in (cmd['schema'],cmd['name']) if x],
                         obligations=[dict(field='typeCatalog',type='NominalContract.Snapshot')])
            require(r['status']=='invalid' and r['diagnostic']['code']=='enum.labels' and
                    r['staticContract']==facts,('enum exclusion',i,r))
        else:
            inspect(r,cmd)
        checked_report(binary,path,c,r)
    return rows


def snapshot(db):
    state = initial()
    catalog = state['typeCatalog']
    catalog['closedNamespaces'].append('witness_1')
    for schema,name,array,labels in db.execute("""
        SELECT n.nspname,t.typname,a.typname,
               ARRAY(SELECT e.enumlabel::text FROM pg_enum e WHERE e.enumtypid=t.oid ORDER BY e.enumsortorder)
          FROM pg_type t JOIN pg_type a ON a.oid=t.typarray JOIN pg_namespace n ON n.oid=t.typnamespace
         WHERE n.nspname IN ('app','witness_1') AND t.typtype='e' ORDER BY n.nspname,t.typname"""):
        catalog['enums'].append(dict(schema=schema,name=name,labels=labels))
        catalog['otherTypes'].append(dict(schema=schema,name=array))
    return state


def observe(db,q):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(q)
            return '00000',snapshot(db)
    except psycopg.Error as error:
        return error.sqlstate,None


def expected(i,mode):
    if i in CREATE:
        if mode!='absent':
            return '42710','enum_duplicate_type'
        if i in {2793,2794}:
            return '23505','enum_duplicate_label'
    elif mode=='absent':
        return '42704','enum_binding'
    elif mode=='present' and i not in GUARDED:
        return '42710','enum_duplicate_label'
    elif mode=='empty' and i in {151,2801}:
        return '22023','enum_old_label'
    elif mode=='empty' and i not in {21,2795,2796}:
        return '22023','enum_neighbor'
    return '00000',None


def replay(db,binary,path,rows,mode):
    with db.transaction(force_rollback=True):
        if mode!='absent':
            for schema in ['app','witness_1']:
                labels = "'value_1'" if mode=='present' else ''
                db.execute(f'CREATE TYPE {schema}.witness_1 AS ENUM ({labels})')
        before = snapshot(db)
        left = typed(binary,path,[q for _,q,_ in rows],before)
        right = typed(binary,path,[c for _,_,c in rows],before)
        for (i,q,c),a,b in zip(rows,left,right,strict=True):
            r = a['static']
            code,after = observe(db,q)
            wanted,diagnostic = expected(i,mode)
            require(code==wanted and (code,after)==observe(db,c) and a['ast']==b['ast'] and
                    r==b['static'] and 'staticContract' not in r,('enum replay',mode,i,code,wanted))
            if after is None:
                status = 'unsupported' if diagnostic=='enum_binding' else 'invalid'
                require(r['status']==status and r['diagnostic']['code']==diagnostic and 'outputCatalog' not in r,
                        ('enum rejection',mode,i,r))
            else:
                require(i not in IMPOSSIBLE and r['status']=='valid' and r['outputCatalog']==after and
                        r['catalogUnchanged']==(before==after),('enum transition',mode,i,r,after))
        require(snapshot(db)==before,('enum rollback',mode))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as folder,local_cluster(args.local_bin) as db:
        path = Path(folder)/'schema.json'
        rows = compact(args.binary,path)
        db.execute('CREATE SCHEMA app; CREATE SCHEMA witness_1; SET search_path=app,pg_catalog')
        for mode in ['absent','empty','present']:
            replay(db,args.binary,path,rows,mode)
    print('Passed 16 enum pairs across three inventories, eight conditional edits and eight structural rejections.')


if __name__=='__main__':
    main()
