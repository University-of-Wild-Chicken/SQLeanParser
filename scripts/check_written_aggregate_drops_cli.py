#!/usr/bin/env python3
"""Check typed aggregate argument modes, names and ordered-set identities on the native server."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT
from check_base_types_cli import canonical, invoke
from check_create_schema_cli import native
from check_operator_objects_cli import PROFILE, TYPES, snapshot
from check_postgresql_cli import connection
from check_postgresql_raw_actions_cli import compile_oracle, oracle, typed

CASES=['DROP AGGREGATE app.total(IN item int)','DROP AGGREGATE IF EXISTS app.total(IN item text)',
       'DROP AGGREGATE app.total(ORDER BY IN item int)','DROP AGGREGATE app.plain(IN item int)',
       'DROP AGGREGATE IF EXISTS app.unknown(VARIADIC args int[])',
       'DROP AGGREGATE app.total(IN a int), app.total(IN b bigint)',
       'DROP AGGREGATE app.vari(VARIADIC direct int[] ORDER BY VARIADIC vals int[])',
       'DROP AGGREGATE app.vari(VARIADIC vals int[])','DROP AGGREGATE app.total(IN qty SETOF integer)',
       'DROP AGGREGATE app.unknown(OUT a int)','DROP AGGREGATE app.vari(VARIADIC x int[] ORDER BY int)',
       'DROP AGGREGATE app.vari(VARIADIC x int[] ORDER BY VARIADIC x text[])']
SETUP="""
CREATE SCHEMA app;
SET search_path=app,public;
CREATE AGGREGATE app.total(integer) (SFUNC=int4pl,STYPE=integer);
CREATE AGGREGATE app.total(bigint) (SFUNC=int8pl,STYPE=bigint);
CREATE FUNCTION app.plain(integer) RETURNS int RETURN $1;
CREATE FUNCTION app.trans(int,VARIADIC int[]) RETURNS int RETURN $1;
CREATE AGGREGATE app.vari(VARIADIC int[]) (SFUNC=app.trans,STYPE=int);
CREATE AGGREGATE app.authorization(*) (SFUNC=int8inc,STYPE=bigint,INITCOND='0');
CREATE AGGREGATE app.witness_1(*) (SFUNC=int8inc,STYPE=bigint,INITCOND='0');
CREATE FUNCTION app.least_trans(anyelement,VARIADIC anyarray) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1';
CREATE AGGREGATE app.least_agg(VARIADIC anyarray) (SFUNC=app.least_trans,STYPE=anyelement);
"""
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--local-bin',required=True,type=Path)
    p.add_argument('--exe',type=Path,default=ROOT/'.lake/build/bin/sqlean')
    args=p.parse_args()
    exe=args.exe.resolve()
    concrete=[json.loads(s) for s in (ROOT/'fixtures/statement_families/concrete.jsonl').read_text().splitlines()]
    synth=json.loads((ROOT/'fixtures/postgresql_grammar/synthetic.json').read_text())
    rows=[r['sql'] for r in concrete+synth if r['grammar_family']=='RemoveAggrStmt']
    with connection(args) as pg,TemporaryDirectory() as tmp:
        native(pg,SETUP)
        lib=compile_oracle(args.local_bin.resolve(),Path(tmp))
        version,states=oracle(pg,lib,rows+CASES)
        valid=[]
        for sql in rows+CASES:
            text=typed(exe,sql)
            assert (text is not None)==(states[sql]=='00000'),(sql,text,states[sql])
            if text is not None:
                assert typed(exe,text)==text,sql
                valid.append(text)
        assert sum(states[t]=='00000' for t in rows)==51
        _,rendered=oracle(pg,lib,valid)
        assert all(state=='00000' for state in rendered.values())
        names=['total','plain','unknown','authorization','witness_1','least_agg','vari']
        actor=native(pg,'SELECT current_user')
        st=snapshot(pg,actor,routine_names=names+['eqsel'],type_names=TYPES+['anyarray','_int4'])
        path=Path(tmp)/'aggregates.json'
        path.write_text(json.dumps({'tables':[],'operatorObjectState':st}))
        cases=[s for s in rows if re.search(r'\bAUTHORIZATION\b|\bleast_agg\b',s,re.I)]
        cases += [s for s in CASES if states[s]=='00000']
        data="""SELECT coalesce(json_agg(oid::bigint ORDER BY oid),'[]') FROM pg_proc
            WHERE pronamespace='app'::regnamespace AND prokind='a'"""
        successes=errors=0
        for sql in dict.fromkeys(cases):
            for text in [sql,canonical(exe,sql)]:
                result=subprocess.run([*pg,'-XAtq','-v','ON_ERROR_STOP=1','-v','VERBOSITY=verbose'],
                    input='BEGIN;SET search_path=pg_catalog,app;'+text.rstrip(';')+';'+data+';ROLLBACK;',
                    text=True,capture_output=True)
                for tier,good,bad in [('contract','valid','invalid'),('checked','checked','rejected')]:
                    cmd=invoke(exe,['--assurance',tier,'--schema',str(path)],text)
                    out=json.loads(cmd.stdout)
                    status=bad if result.returncode else good
                    assert (out['status'],out['profile'],cmd.returncode)==(status,PROFILE,EXIT_CODES[status]),(text,result.stderr,out)
                    if result.returncode:
                        code=re.search(r'ERROR:  ([A-Z0-9]{5}):',result.stderr).group(1)
                        assert out['diagnostic']['code']=='postgresql.'+code,(text,code,out['diagnostic'])
                    else:
                        predicted=out['outputOperatorObjectState']
                        procs={p['oid'] for p in predicted['catalog']['functions'] if p['schema']=='app' and p['kind']=='a'}
                        aggregates={a['oid'] for a in predicted['aggregates']}
                        assert procs==aggregates==set(json.loads(result.stdout)),(text,procs,aggregates,result.stdout)
                errors+=bool(result.returncode)
                successes+=not result.returncode
    print(f'Passed 51/65 DROP AGGREGATE raw grammar witnesses, 14 matching action rejections, '
          f'{successes} physical catalog and {errors} SQLSTATE comparisons in both tiers on PostgreSQL {version}.')

if __name__=='__main__':
    main()
