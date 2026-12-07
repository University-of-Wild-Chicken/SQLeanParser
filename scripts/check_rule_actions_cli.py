#!/usr/bin/env python3
"""Check PostgreSQL 16 rewrite actions, transition-row expansion and top-level CTE restrictions."""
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
from check_rule_cli import PROFILE, RULES, TARGETS

ACTIONS = [
    ('insert','INSERT INTO audit VALUES(new.*)'), ('update','INSERT INTO audit VALUES(old.*),(new.*)'),
    ('insert',"INSERT INTO large_log VALUES(null,null,'-',default),(new.*,'new',default)"),
    ('delete','INSERT INTO large_log VALUES(old.*,default,default)'),
    ('update',"VALUES(old.*, 'old'),(new.*, 'new')"),
    ('update','VALUES(old.a, old.*),(new.a,new.*)'),
    ('insert','INSERT INTO audit VALUES(old.*)'), ('delete','INSERT INTO audit VALUES(new.*)'),
    ('insert','VALUES(old.*)'), ('delete','VALUES(NEW.*)'),
    ('update','WITH t AS (SELECT OLD.*) UPDATE audit SET a=t.a FROM t'),
    ('insert','WITH t AS (SELECT OLD.*) UPDATE audit SET a=t.a FROM t'),
    ('delete','WITH t AS (SELECT NEW.*) UPDATE audit SET a=t.a FROM t'),
    ('update','WITH t AS (SELECT NEW.*) UPDATE audit SET a=t.a FROM t'),
    ('update','WITH t AS (SELECT 3 AS a) UPDATE audit SET a=t.a FROM t'),
    ('insert','(INSERT INTO audit VALUES(new.*); NOTIFY inserted)'),
]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--local-bin', required=True, type=Path)
    cli.add_argument('--exe', type=Path, default=ROOT/'.lake/build/bin/sqlean')
    args=cli.parse_args()
    exe=args.exe.resolve()
    real = [json.loads(s) for s in (ROOT/'fixtures/statement_families/concrete.jsonl').read_text().splitlines()]
    gen = json.loads((ROOT/'fixtures/postgresql_grammar/synthetic.json').read_text())
    fixtures = [r['sql'] for r in real+gen if r['grammar_family']=='RuleStmt']
    with connection(args) as pg, TemporaryDirectory() as tmp:
        lib=compile_oracle(args.local_bin.resolve(),Path(tmp))
        version,raw=oracle(pg,lib,fixtures)
        accepted=[]
        for source in fixtures:
            form=typed(exe,source)
            assert (form is not None)==(raw[source]=='00000'),(source,raw[source],form)
            if form is not None:
                assert typed(exe,form)==form,(source,form)
                accepted.append(form)
        assert len(accepted)==98
        _,raw_rendered=oracle(pg,lib,accepted)
        assert all(raw_rendered[f]=='00000' for f in accepted)
        native(pg,"""CREATE SCHEMA app; SET search_path=app,pg_catalog,public;
          CREATE TABLE src(a int,b int); CREATE TABLE audit(a int,b int);
          CREATE TABLE large_log(a int,b int,tag text,n int DEFAULT 42);""")
        lookup='SET search_path=app,pg_catalog,public;'
        state={'database':native(pg,'SELECT current_database()'),'searchPath':['app','pg_catalog','public'],
               'usableSchemas':['app','pg_catalog','public'],'targets':json.loads(native(pg,lookup+TARGETS)),
               'rules':json.loads(native(pg,lookup+RULES))}
        tables=[]
        for n,fields in [('src',['a','b']),('audit',['a','b']),('large_log',['a','b','tag','n'])]:
            tables.append({'name':n,'schema':'app','exposeUnqualified':True,'columns':[
                {'name':name,'type':'text' if name=='tag' else 'int'} for name in fields]})
        schema=Path(tmp)/'state.json'
        schema.write_text(json.dumps({'tables':tables,'ruleState':state}))
        successes=errors=0
        for event,action in ACTIONS:
            sql='CREATE RULE log_rule AS ON '+event+' TO src DO ALSO '+action
            for cmd in [sql,canonical(exe,sql)]:
                run=subprocess.run([*pg,'-XAtq','-v','ON_ERROR_STOP=1','-v','VERBOSITY=verbose'],
                    input='BEGIN;'+lookup+cmd.rstrip(';')+';'+RULES+';ROLLBACK;',capture_output=True,text=True)
                code=re.search(r'ERROR:\s+([A-Z0-9]{5}):',run.stderr)
                for tier,good,bad in [('contract','valid','invalid'),('checked','checked','rejected')]:
                    p=invoke(exe,['--assurance',tier,'--schema',str(schema)],cmd)
                    out=json.loads(p.stdout)
                    status=bad if run.returncode else good
                    assert (out['profile'],out['status'],p.returncode)==(PROFILE,status,EXIT_CODES[status]),(cmd,out,run.stderr)
                    if code:
                        assert out['diagnostic']['code']=='postgresql.'+code[1],(cmd,out,code[1])
                    else:
                        assert out['outputRules']==json.loads(run.stdout),(cmd,out,run.stdout)
                successes+=not run.returncode
                errors+=bool(run.returncode)
        for render in [lambda x:x,lambda x:canonical(exe,x)]:
            cmd=render('CREATE RULE observe AS ON UPDATE TO src DO ALSO INSERT INTO audit VALUES(old.*),(new.*)')
            rows=native(pg,'BEGIN;'+lookup+cmd.rstrip(';')+';INSERT INTO src VALUES(2,3);UPDATE src SET b=5;'+
                'SELECT json_agg(ARRAY[a,b] ORDER BY a,b) FROM audit;ROLLBACK;')
            assert json.loads(rows)==[[2,3],[2,5]],rows
    print(f'Passed {len(accepted)}/{len(fixtures)} native-accepted rule witnesses, {successes} physical catalog '
          f'and {errors} SQLSTATE comparisons in both tiers, and two firing sequences on PostgreSQL {version}.')


if __name__=='__main__':
    main()
