#!/usr/bin/env python3
"""Check generated CREATE FOREIGN TABLE and IMPORT FOREIGN SCHEMA on a disposable Unix socket."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_create_schema_cli import native
from check_domain_production_pairs_cli import typed
from check_foreign_definitions_cli import hierarchy
from check_foreign_tables_cli import bootstrap, snapshot, PROFILE, ROOT, SCHEMAS
from check_postgresql_cli import connection, sql_literal
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes


IDS = [64,109,295,296,297,2266,2267,2269,2270,2271,2274,2276,2277,2278,2281,
       2283,2284,2285,2286,2287,2288,2289]
REVIEWED = '96b1284e8cfbb231f1600030eb3b6669200fe224cb6fd9d5f577d35280060c9d'
PATH = 'SET search_path=app,limited;'
SCHEMA = 'witness_1'
PARENTS = {'ordinary':'', 'list':' PARTITION BY LIST(witness_1)', 'range':' PARTITION BY RANGE(witness_1)'}


def reviewed(binary,path):
    population = probes()
    queries = [population[i]['sql'] for i in IDS]
    docs = typed(binary,path,queries,dict(tables=[]))
    rows = [(i,q,d['canonical']) for i,q,d in zip(IDS,queries,docs,strict=True)]
    require(digest(rows)==REVIEWED, 'unreviewed foreign table commands')
    return rows


def inventory(pg,mode):
    f,s = snapshot(pg,ROOT,prefix=PATH,namespaces=[*SCHEMAS,SCHEMA])
    if mode in PARENTS:
        s['hierarchy'] = hierarchy(pg,schema='limited',names="('witness_1')")
    if mode=="occupied":
        s["hierarchy"] = hierarchy(pg,schema="app",names="('witness_1')")
    if mode=='import':
        require(native(pg,"SELECT count(*) FROM pg_class WHERE relnamespace='witness_1'::regnamespace")=='0',
                'loopback schema must be empty')
        s['remotes'].append(dict(server=SCHEMA,mappingRole=ROOT,schema=SCHEMA,present=True,tables=[]))
    return dict(tables=[],foreignState=f,foreignTableState=s)


def install(pg,mode):
    if mode=='missing':
        return
    if mode=='import':
        socket = sql_literal(pg[pg.index('-h')+1])
        native(pg,f"""CREATE SERVER witness_1 FOREIGN DATA WRAPPER postgres_fdw
                         OPTIONS (host {socket},dbname 'postgres');
                      CREATE USER MAPPING FOR sqlean_test SERVER witness_1 OPTIONS (user 'sqlean_test')""")
        return
    native(pg,'CREATE SERVER witness_1 FOREIGN DATA WRAPPER bare')
    if mode=='occupied':
        native(pg,'CREATE TABLE app.witness_1(k integer)')
    if mode in PARENTS:
        native(pg,'CREATE TABLE limited.witness_1(witness_1 integer)'+PARENTS[mode])


def observe(db,q):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(q)
            rows = db.execute("""SELECT c.relname,v.srvname,coalesce(c.relpartbound IS NOT NULL,false),
                   (SELECT array_agg(attname ORDER BY attnum) FROM pg_attribute
                    WHERE attrelid=c.oid AND attnum>0 AND NOT attisdropped),t.ftoptions
                FROM pg_class c JOIN pg_foreign_table t ON t.ftrelid=c.oid
                JOIN pg_foreign_server v ON v.oid=t.ftserver WHERE c.relnamespace='app'::regnamespace""").fetchall()
            return '00000',rows
    except psycopg.Error as exc:
        return exc.sqlstate,None


def compact(binary,path,rows):
    import check_foreign_table_creation_cli as creation
    import check_foreign_server_lookup_cli as lookup
    left = typed(binary,path,[q for i,q,c in rows],dict(tables=[]))
    right = typed(binary,path,[c for i,q,c in rows],dict(tables=[],rawModeVariables=[]))
    for (i,q,c),a,b in zip(rows,left,right,strict=True):
        result = a['static']
        if i in creation.GENERATED:
            require(a['ast']==b['ast'] and b['canonical']==c and result==b['static'] and
                    result['staticContract']['target']==[SCHEMA] and result['staticContract']['server']==SCHEMA and
                    creation.inspect(result)==creation.generated_effect(i), ('conditional creation', i, result))
            checked_report(binary,path,q,result)
            checked_report(binary,path,c,result)
            continue
        if i in lookup.GENERATED:
            checked_report(binary,path,q,result)
            result = lookup.restore(result, q.startswith('IMPORT'))
        bound = i in (2276, 2277)
        parent = i in (296, 297, 2266, 2270, 2274, 2278, 2281, 2283, 2284, 2285)
        invalid = bound or parent or i == 2269
        code, resolution = (("bound", "bound") if bound else
                            ("missing_parent", "closed-relations") if parent else
                            ("definition", "foreign-definition") if i == 2269 else ("catalog", "lookup"))
        require(a['ast']==b['ast'] and b['canonical']==c and a['static']==b['static'] and
                result['profile']==PROFILE and result['status']==('invalid' if invalid else 'unsupported') and
                result['diagnostic']['code']=='foreign_table.'+code and
                'outputForeignTableState' not in result,('paired compact result',i,result))
        facts = result['staticContract']
        require(facts['kind']=='foreign-table-prerequisites' and facts['server']==SCHEMA and
                facts['resolution']==resolution and facts['target']==[SCHEMA] and
                [x['field'] for x in facts['obligations']]==([] if parent or i==2269 else ['foreignState','foreignTableState']),
                ('lookup',i,facts))
        if parent:
            require(facts["missingRelation"] == [SCHEMA] and result["refutation"] == "foreign-declaration", (i, facts))
        if q.startswith('IMPORT'):
            require(facts['action']=='import' and facts['remote']==SCHEMA,('import',i))
        else:
            require(facts['action']=='create' and facts['partition']==('PARTITION OF' in q) and
                    facts['ifNotExists']==('IF NOT EXISTS' in q),('definition',i))
        checked_report(binary,path,c,a['static'])


def replay(db,pg,binary,path,rows,mode):
    expected = {
        'missing': {'42P01':12,'42704':9,'0A000':1},
        'empty': {'42P01':12,'00000':4,'0A000':1},
        'occupied': {'00000':9,'42P07':7,'42703':1},
        'ordinary': {'42P17':10,'00000':6,'0A000':1},
        'list': {'00000':10,'42809':2,'42601':2,'42P16':2,'0A000':1},
        'range': {'00000':10,'42809':2,'42601':2,'42P16':2,'0A000':1},
        'import': {'00000':4,'HV00D':1},
    }
    state = inventory(pg,mode)
    selected = [r for r in rows if mode=='missing' or (r[1].startswith('IMPORT')==(mode=='import'))]
    left = typed(binary,path,[q for i,q,c in selected],state)
    right = typed(binary,path,[c for i,q,c in selected],state)
    successes = set()
    counts = Counter()
    for (i,q,c),a,b in zip(selected,left,right,strict=True):
        code,after = observe(db,q)
        require((code,after)==observe(db,c),('native pair',i,mode))
        r = a['static']
        require(r==b['static'] and a['ast']==b['ast'] and r['profile']==PROFILE,('typed pair',i,mode))
        counts[code] += 1
        if code=='00000':
            require(r['status']=='valid',('expected valid',i,mode,r.get('diagnostic')))
            successes.add(i)
            out = r['outputForeignTableState']
            if not after:
                require(out==state['foreignTableState'],('unexpected change',i,mode))
            else:
                table, = out['tables']
                options = [f'{k}={v}' for k,v in table['options']] or None
                columns = [col['name'] for col in table['columns']] or None
                links = out.get('hierarchy',{}).get('links',[])
                partition = any(link['partitionBound'] is not None for link in links)
                require(after==[(table['name'],table['server'],partition,columns,options)] and
                        table['schema']=='app',('successor',i,mode,after,table))
        else:
            diagnostic = 'foreign_table.name' if mode=='missing' and q.startswith('IMPORT') else 'postgresql.'+code
            require(r['status']=='invalid' and 'outputForeignTableState' not in r and
                    r['diagnostic']['code']==diagnostic,('rejection',i,mode,code,r.get('diagnostic')))
    require(counts==expected[mode],('native outcomes',mode,counts))
    return successes


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,default=EXE)
    parser.add_argument('--local-bin',type=Path,required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp,connection(args) as pg:
        path = Path(tmp)/'schema.json'
        rows = reviewed(args.binary,path)
        compact(args.binary,path,rows)
        bootstrap(pg)
        native(pg,'CREATE SCHEMA witness_1')
        successes = set()
        for mode in ['missing','empty','occupied',*PARENTS,'import']:
            install(pg,mode)
            with psycopg.connect(host=pg[pg.index('-h')+1],user=ROOT,dbname='postgres',autocommit=True) as db:
                require(db.info.server_version==160015 and db.execute('SELECT inet_server_addr()').fetchone()==(None,),
                        'expected a local PostgreSQL 16.15 socket')
                db.execute(PATH)
                successes.update(replay(db,pg,args.binary,path,rows,mode))
            if mode in PARENTS:
                native(pg,'DROP TABLE limited.witness_1')
            if mode=='occupied':
                native(pg,'DROP TABLE app.witness_1')
            if mode!='missing':
                native(pg,'DROP SERVER witness_1 CASCADE')
        require(set(IDS)-successes=={2276,2277,2287},('unwitnessed',set(IDS)-successes))
    print('Passed 22 foreign table and import pairs with 19 successes across seven inventories.')


if __name__=='__main__':
    main()
