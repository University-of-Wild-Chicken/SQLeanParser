#!/usr/bin/env python3
"""Replay ALTER TEXT SEARCH with stock and custom parser token inventories."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_definition_lookup_cli import reviewed as lookup
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_cli import sql_literal
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_text_search_cli import CONFIGS, DICTS, PROFILE, options, ordered
from check_typed_production_incidence_cli import server_headers


BRIDGE = Path(__file__).resolve().parents[1]/'fixtures/postgresql_grammar/oracle/token_names.c'
IDS = [44,45,*range(262,267),*range(4793,4811),*range(18225,18229)]
REVIEWED = 'aba8635da76f3c794f05d567d82dad594e33c08b4c7144cb72337104e23d1888'
MODES = ['absent','stock','empty','mapped','reader']


def reviewed(binary,path):
    population = probes()+probes(True)
    queries = [population[i]['sql'] for i in IDS]
    docs = typed(binary,path,queries,dict(tables=[]))
    rows = [(i,q,d['canonical']) for i,q,d in zip(IDS,queries,docs,strict=True)]
    require(len(rows)==len(set(IDS))==29 and digest(rows)==REVIEWED, 'unreviewed text search inputs')
    return rows


def setup(db,library):
    db.execute(f"""CREATE SCHEMA witness_1;
        CREATE ROLE mapping_reader;
        GRANT USAGE ON SCHEMA witness_1 TO mapping_reader;
        CREATE FUNCTION public.sqlean_token_names(internal) RETURNS internal
            AS {sql_literal(str(library))} LANGUAGE C STRICT;
        CREATE TEXT SEARCH PARSER public.mapping_test (
            START=pg_catalog.prsd_start, GETTOKEN=pg_catalog.prsd_nexttoken,
            END=pg_catalog.prsd_end, LEXTYPES=public.sqlean_token_names);
        SET search_path=public,witness_1,pg_catalog""")
    require(db.execute("SELECT tokid,alias FROM ts_token_type('mapping_test') ORDER BY tokid").fetchall()
            ==[(1,'witness_1'),(2,'other')], 'token inventory')


def install(db,mode):
    if mode=='absent':
        return
    parser = 'pg_catalog.default' if mode=='stock' else 'public.mapping_test'
    for ns in ['public','witness_1']:
        db.execute(f"""CREATE TEXT SEARCH DICTIONARY {ns}.witness_1 (TEMPLATE=pg_catalog.simple);
            CREATE TEXT SEARCH CONFIGURATION {ns}.witness_1 (PARSER={parser})""")
    if mode in ('mapped','reader'):
        for ns in ['public','witness_1']:
            db.execute(f"""ALTER TEXT SEARCH CONFIGURATION {ns}.witness_1
                ADD MAPPING FOR witness_1,other WITH public.witness_1,witness_1.witness_1""")
    db.execute('CREATE TEXT SEARCH DICTIONARY public."time" (TEMPLATE=pg_catalog.simple)')
    if mode=='reader':
        db.execute('SET LOCAL ROLE mapping_reader')


def snapshot(db):
    ds = db.execute(DICTS).fetchone()[0]
    for d in ds:
        d['options'] = options(d.pop('raw'))
    path = db.execute('SELECT current_schemas(true)').fetchone()[0]
    return dict(database='postgres',namespaces=path,searchPath=path,dictionaries=ds,
                configurations=db.execute(CONFIGS).fetchone()[0],stopLists=['english'],
                synonymFiles=['synonym_sample'])


def observe(db,q):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(q)
            return '00000', snapshot(db)
    except psycopg.Error as error:
        return error.sqlstate,None


def compact(binary,path,rows):
    def ref(item):
        return [item[k] for k in ('database','schema','name') if item[k] is not None]

    left = typed(binary,path,[q for i,q,c in rows],dict(tables=[]))
    right = typed(binary,path,[c for i,q,c in rows],dict(tables=[],rawModeVariables=[]))
    from check_search_bindings_cli import GENERATED
    for (i,q,c),a,b in zip(rows,left,right,strict=True):
        result = a['static']
        require(a['ast']==b['ast'] and result==b['static'] and b['canonical']==c and
                result['profile']==PROFILE and 'outputTextSearchState' not in result,
                ('conditional text search edit',i))
        if i in GENERATED:
            bound = result['searchBinding']
            require(result['externalConditions'] and result['status']=='invalid' and
                    result['diagnostic']['code']=='postgresql.22023' and bound['sqlstate']=='22023' and
                    bound['before']==bound['after'] and
                    'witness_1' not in bound['before']['configurations'][0]['tokens'], (i, result))
        else:
            prior = lookup(i,result)
            require(prior['status']=='unsupported' and prior['diagnostic']['code']=='textsearch.catalog'
                    and 'searchBinding' not in result, (i, result))
        cmd = a['ast']['textSearch']['cmd']
        tokens,dicts,keys,guard = [],[],[],False
        if 'dictionary' in cmd:
            action = 'dictionary'
            target = cmd[action]['target']
            keys = [k for k,v in cmd[action]['changes']]
        else:
            target = cmd['configuration']['target']
            (action,data), = cmd['configuration']['edit'].items()
            tokens = list(dict.fromkeys(data['tokens']))
            if action=='assign':
                action = 'alter' if data['override'] else 'add'
                dicts = data['dicts']
            elif action=='replace':
                dicts = [data['old'],data['new']]
            else:
                guard = data['ifExists']
        expected = dict(kind='text-search-prerequisites',stage='catalog-check',status='unsupported',
                        action=action,target=ref(target),tokens=tokens,dictionaries=list(map(ref,dicts)),
                        ifExists=guard,options=keys,
                        obligations=[dict(field='textSearchState',type='TextSearchContract.State')])
        require(result['staticContract']==expected,('lookup details',i,result['staticContract']))
        checked_report(binary,path,c,result)


def replay(db,binary,path,rows,mode,outcomes):
    expected = {
        'absent': {'42704':29},
        'stock': {'22023':22,'00000':7},
        'empty': {'42704':3,'00000':26},
        'mapped': {'00000':24,'23505':5},
        'reader': {'42501':29},
    }
    with db.transaction(force_rollback=True):
        install(db,mode)
        state = snapshot(db)
        schema = dict(tables=[],textSearchState=state)
        left = typed(binary,path,[q for i,q,c in rows],schema)
        right = typed(binary,path,[c for i,q,c in rows],schema)
        counts = Counter()
        for (i,q,c),a,b in zip(rows,left,right,strict=True):
            code,after = observe(db,q)
            require((code,after)==observe(db,c),('native rendering',mode,i))
            result = a['static']
            require(result==b['static'] and a['ast']==b['ast'] and result['profile']==PROFILE,
                    ('typed rendering',mode,i))
            if code=='00000':
                require(result['status']=='valid' and ordered(result['outputTextSearchState'])==after,
                        ('catalog successor',mode,i))
            else:
                require(result['status']=='invalid' and result['diagnostic']['code']=='postgresql.'+code
                        and 'outputTextSearchState' not in result,('catalog rejection',mode,i,code))
            counts[code] += 1
            outcomes[i].add(code=='00000')
        require(counts==expected[mode] and snapshot(db)==state,('rollback and errors',mode,counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        path = Path(folder)/'snapshot.json'
        library = Path(folder)/'token_names.so'
        subprocess.run(['cc','-shared','-fPIC','-I',server_headers(args.local_bin),BRIDGE,'-o',library],check=True)
        rows = reviewed(args.binary,path)
        compact(args.binary,path,rows)
        outcomes = {i:set() for i in IDS}
        with local_cluster(args.local_bin) as db:
            setup(db,library)
            for mode in MODES:
                replay(db,args.binary,path,rows,mode,outcomes)
        require(all(row=={True,False} for row in outcomes.values()),outcomes)
    print('Passed 29 text search pairs with positive and negative outcomes across five catalogs.')


if __name__=='__main__':
    main()
