#!/usr/bin/env python3
"""Replay the raw grammar and catalog effects of PostgreSQL 16 CREATE STATISTICS sources."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT
from check_base_types_cli import canonical, invoke
from check_create_schema_cli import native
from check_postgresql_cli import connection
from check_postgresql_raw_actions_cli import compile_oracle, oracle, typed
from check_statistics_cli import CATALOG, PROFILE, STATE, TABLE, normalize

CASES=[
    'CREATE STATISTICS st ON a,b FROM ONLY (public.items)',
    'CREATE STATISTICS st ON a,b FROM items * AS renamed',
    'CREATE STATISTICS st ON a,b FROM ONLY items renamed(x,y,z)',
    'CREATE STATISTICS st ON (items.a+1),(b+2) FROM items AS renamed',
    'CREATE STATISTICS st ON (a+1),(items.a+1) FROM ONLY items',
    'CREATE STATISTICS st ON ((a+1)*b),(b*(a+1)) FROM items',
    'CREATE STATISTICS st ON a,b FROM items TABLESAMPLE system(10) REPEATABLE(1)',
    'CREATE STATISTICS st ON a,b FROM LATERAL CURRENT_TIMESTAMP(2) WITH ORDINALITY AS c(x)',
    'CREATE STATISTICS st ON a,b FROM (items LEFT JOIN items t ON true) AS grouped(a,b)',
    'CREATE STATISTICS st ON a,b FROM items TABLESAMPLE system(10), ONLY items',
    'CREATE STATISTICS st ON a,b FROM wrong_database.public.items',
]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-bin',required=True,type=Path)
    parser.add_argument('--exe',type=Path,default=ROOT/'.lake/build/bin/sqlean')
    args=parser.parse_args()
    exe=args.exe.resolve()
    concrete=[json.loads(s) for s in (ROOT/'fixtures/statement_families/concrete.jsonl').read_text().splitlines()]
    synth=json.loads((ROOT/'fixtures/postgresql_grammar/synthetic.json').read_text())
    rows=[r['sql'] for r in concrete+synth if r['grammar_family']=='CreateStatsStmt']
    with connection(args) as pg,TemporaryDirectory() as tmp:
        lib=compile_oracle(args.local_bin.resolve(),Path(tmp))
        version,raw=oracle(pg,lib,rows)
        accepted=[]
        for sql in rows:
            text=typed(exe,sql)
            assert (text is not None)==(raw[sql]=='00000'),(sql,raw[sql],text)
            if text is not None:
                assert typed(exe,text)==text,sql
                accepted.append((sql,text))
        _,rendered=oracle(pg,lib,[v for _,v in accepted])
        assert all(rendered[v]=='00000' for _,v in accepted) and len(accepted)==98
        native(pg,'CREATE SCHEMA app; CREATE TABLE items(a int,b int,s text); CREATE TABLE witness_1(witness_1 int,between int); CREATE TABLE between(witness_1 int);')
        actor=native(pg,'SELECT current_user')
        database=native(pg,'SELECT current_database()')
        cases=CASES+[f'CREATE STATISTICS st ON a,b FROM {database}.public.items']
        cases+= [s for s,_ in accepted if re.search(r'TABLESAMPLE|\bJOIN\b|\bLATERAL\b|FROM CURRENT_|\bBETWEEN\b|FROM witness_1 \*|FROM XMLTABLE|FROM \(VALUES|FROM ext_stats_test,|FROM tftest\(',s,re.I)]
        tables=[TABLE]
        for name,cols in [('witness_1',['witness_1','between']),('between',['witness_1'])]:
            tables.append(dict(TABLE,name=name,columns=[{'name':n,'type':'int'} for n in cols]))
        roles=dict(STATE,database=database,currentUser=actor,sessionUser=actor,roles=[actor],
                   objects=[dict(id={'kind':'table','name':t['name'],'schema':'public'},owner=actor,
                                 columns=[c['name'] for c in t['columns']]) for t in tables])
        stat=dict(creationSchema='public',createSchemas=['public','app'],entries=[])
        path=Path(tmp)/'stats.json'
        path.write_text(json.dumps(dict(tables=tables,privilegeState=roles,statisticsState=stat)))
        successes=errors=0
        for sql in dict.fromkeys(cases):
            for text in [sql,canonical(exe,sql)]:
                result=subprocess.run([*pg,'-XAtq','-v','ON_ERROR_STOP=1','-v','VERBOSITY=verbose'],
                    input='BEGIN;SET search_path=public,app;'+text.rstrip(';')+';'+CATALOG+';ROLLBACK;',
                    capture_output=True,text=True)
                for tier,good,bad in [('contract','valid','invalid'),('checked','checked','rejected')]:
                    p=invoke(exe,['--assurance',tier,'--schema',str(path)],text)
                    out=json.loads(p.stdout)
                    status=bad if result.returncode else good
                    assert (out['status'],out['profile'],p.returncode)==(status,PROFILE,EXIT_CODES[status]),(text,result.stderr,out)
                    if result.returncode:
                        code=re.search(r'ERROR:  ([A-Z0-9]{5}):',result.stderr).group(1)
                        assert out['diagnostic']['code']=='postgresql.'+code,(text,code,out)
                    else:
                        predicted=out['outputStatisticsState']['entries']
                        for e in predicted:
                            e['expressions']=[normalize(pg,v) for v in e['expressions']]
                        assert predicted==json.loads(result.stdout),(text,predicted,result.stdout)
                successes+=not result.returncode
                errors+=bool(result.returncode)
    print(f'Passed 98/100 CREATE STATISTICS raw grammar witnesses, 2 matching action rejections and '
          f'{successes} physical catalog plus {errors} SQLSTATE comparisons in both tiers on PostgreSQL {version}.')

if __name__=='__main__':
    main()
