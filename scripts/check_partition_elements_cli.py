#!/usr/bin/env python3
"""Compare partition key syntax and the pg_partitioned_table attributes, expressions and classes."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_base_types_cli import invoke
from check_create_population_cli import compare, observe, pg
from check_postgresql_cli import connection
from check_postgresql_raw_actions_cli import compile_oracle, oracle, typed

CASES={
    'CREATE TABLE p(x int) PARTITION BY range ((DEFAULT))':('00000','42601'),
    'CREATE TABLE p(x int) PARTITION BY range ((x))':('00000','00000'),
    'CREATE TABLE p(x int) PARTITION BY hash (x)':('00000','00000'),
    'CREATE TABLE p(x int) PARTITION BY "HaSh" ((x+1))':('00000','00000'),
    'CREATE TABLE p(x int) PARTITION BY range (x pg_catalog.int4_ops)':('00000','00000'),
    'CREATE TABLE p(x int) PARTITION BY range ((x+1) pg_catalog.int4_ops)':('00000','00000'),
    'CREATE TABLE p(x int) PARTITION BY range (x pg_catalog.int4_ops,(x+1) pg_catalog.int4_ops)':('00000','00000'),
    'CREATE TABLE p(x text) PARTITION BY list (x COLLATE pg_catalog."C" pg_catalog.text_ops)':('00000','00000'),
    'CREATE TABLE p(x text) PARTITION BY range ((x) COLLATE "C" pg_catalog.text_pattern_ops)':('00000','00000'),
    'CREATE TABLE p(x text) PARTITION BY range (substr(x,1) COLLATE "C" pg_catalog.text_ops)':('00000','00000'),
    'CREATE TABLE p(x int) PARTITION BY range (x COLLATE pg_catalog."C")':('00000','42804'),
    'CREATE TABLE p(x int) PARTITION BY range (x pg_catalog.text_ops)':('00000','42804'),
    'CREATE TABLE p(x text) PARTITION BY list (x pg_catalog.int4_ops)':('00000','42804'),
}
BAD=['CREATE TABLE p() PARTITION BY range (DEFAULT)','CREATE TABLE p(x int) PARTITION BY range (x+1)',
     'CREATE TABLE p(x int) PARTITION BY range (1)']
BAD += ['CREATE TABLE p(x int) PARTITION BY range ('+key+')' for key in
        ['ROW(x)','CASE WHEN true THEN x END','x.y','ARRAY[x]','abs(x) FILTER (WHERE true)',
         'sum(x) OVER ()','x::int','GROUPING(x)','between(x)']]
FUNCTION_KEYS = ['CREATE TABLE p(x int) PARTITION BY range ('+key+')' for key in
                 ['CURRENT_DATE','COALESCE(x,0)','CAST(x AS integer)','count(*)','collation for (x)','pg_catalog."row"(x)']]



def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-bin',type=Path,required=True)
    parser.add_argument('--exe',type=Path,default=EXE)
    args=parser.parse_args()
    corpus=(ROOT/'fixtures/postgresql_grammar/production_witnesses.jsonl').read_text().splitlines()
    witness=next(r['sql'] for r in map(json.loads,corpus) if r['id']=='production-witness-0447')
    cases={witness:('22023','22023'),**CASES}
    with connection(args) as server, TemporaryDirectory() as temp:
        pg(server,'CREATE SCHEMA ddl')
        library=compile_oracle(args.local_bin.resolve(),Path(temp))
        forms=[]
        for source,expected in cases.items():
            canonical=typed(args.exe,source)
            assert canonical is not None and typed(args.exe,canonical)==canonical,(source,canonical)
            forms.extend((s,expected) for s in [source,canonical])
        function_forms=[]
        for source in FUNCTION_KEYS:
            canonical=typed(args.exe,source)
            assert canonical is not None and typed(args.exe,canonical)==canonical,(source,canonical)
            function_forms.extend([source,canonical])
        version,raw=oracle(server,library,[s for s,_ in forms]+BAD+function_forms)
        assert all(raw[s]=='00000' for s in function_forms)
        assert all(raw[s]=='42601' and typed(args.exe,s) is None for s in BAD)
        for sql,(rawstate,state) in forms:
            assert raw[sql]==rawstate,(sql,raw[sql],rawstate)
            schema,native,relations,after=observe(server,sql)
            assert native==state,(sql,state,native)
            path=Path(temp)/'schema.json'
            path.write_text(json.dumps(schema))
            for tier in ['contract','checked']:
                proc=invoke(args.exe,['--assurance',tier,'--schema',str(path)],sql)
                report=json.loads(proc.stdout)
                status=('valid' if tier=='contract' else 'checked') if state=='00000' else ('invalid' if tier=='contract' else 'rejected')
                assert (report['status'],proc.returncode)==(status,EXIT_CODES[status]),(sql,report)
                if state=='00000':
                    compare(report['outputCatalog'],relations,after)
                else:
                    assert report['diagnostic']['code']=='postgresql.'+state,(sql,report)
    print(f'PostgreSQL {version}: {len(forms)} source/canonical raw and catalog/SQLSTATE observations in both tiers, '
          f'{len(function_forms)} windowless function comparisons and {len(BAD)} matching grammar exclusions.')


if __name__=='__main__':
    main()
