#!/usr/bin/env python3
"""Check ALTER TYPE command lists against PostgreSQL's attribute slots and pass ordering."""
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
from check_structured_types_cli import BUILTINS, NAMES, PROFILE, TARGETS, aggregate, snapshot


def state_query(*, arrays=frozenset(), collations=("C","default","test0")):
    extras = {'test_type', 'test_type3'}
    base = snapshot(NAMES | extras | {'bool'} | arrays, BUILTINS | {'bool'} | arrays,
                    TARGETS | extras, collations=collations)
    attr = """SELECT jsonb_agg(CASE WHEN attisdropped THEN 'null'::jsonb ELSE jsonb_build_object(
              'name',attname,'oid',atttypid::bigint,'modifier',atttypmod,'collation',attcollation::bigint)
              END ORDER BY attnum) FROM pg_attribute WHERE attrelid=r.oid AND attnum>0"""
    relations = aggregate(f"""SELECT n.nspname AS schema,r.relname AS name,pg_get_userbyid(r.relowner) AS owner,
        CASE WHEN relkind='c' THEN COALESCE(({attr}), '[]'::jsonb) END AS layout,
        true AS independent FROM pg_class r JOIN pg_namespace n ON n.oid=r.relnamespace
        WHERE n.nspname IN ('app','later') ORDER BY r.oid""")
    return f"SELECT b || jsonb_build_object('alterRelations',{relations}) FROM ({base}) q(b)"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--exe', type=Path, default=ROOT/'.lake/build/bin/sqlean')
    cli.add_argument('--local-bin', required=True, type=Path)
    args = cli.parse_args()
    exe = args.exe.resolve()
    concrete = [json.loads(s) for s in (ROOT/'fixtures/statement_families/concrete.jsonl').read_text().splitlines()]
    generated = json.loads((ROOT/'fixtures/postgresql_grammar/synthetic.json').read_text())
    fixtures = [r['sql'] for r in concrete + generated if r['grammar_family']=='AlterCompositeTypeStmt']
    with connection(args) as pg, TemporaryDirectory() as tmp:
        lib = compile_oracle(args.local_bin.resolve(),Path(tmp))
        version, raw = oracle(pg,lib,fixtures)
        canonical_forms = []
        for sql in fixtures:
            form = typed(exe,sql)
            assert (form is not None) == (raw[sql]=='00000'), (sql,raw[sql],form)
            if form is not None:
                assert typed(exe,form)==form, (sql,form)
                canonical_forms.append(form)
        _, rendered = oracle(pg,lib,canonical_forms)
        assert all(rendered[f]=='00000' for f in canonical_forms)
        assert len(fixtures)==75
        native(pg,"""CREATE SCHEMA app; CREATE SCHEMA later; CREATE SCHEMA blocked;
            CREATE ROLE guest; GRANT USAGE ON SCHEMA app,later TO guest;
            CREATE TYPE app.c AS (a integer, b text, obsolete integer);
            ALTER TYPE app.c DROP ATTRIBUTE obsolete;
            CREATE TYPE app.test_type AS (a int); CREATE TYPE app.test_type3 AS (a int);
            CREATE TABLE app.witness_1(witness_1 int); CREATE TYPE later.witness_1 AS (witness_1 int);
            CREATE COLLATION app.test0 FROM "C";""")
        db = native(pg,'SELECT current_database()')
        mask = 'ALTER TYPE c '
        cases = [(mask+x,'') for x in [
            'DROP ATTRIBUTE a, ADD ATTRIBUTE a varchar(7) COLLATE "C"',
            'ADD ATTRIBUTE a varchar(7) COLLATE "C", DROP ATTRIBUTE a',
            'DROP ATTRIBUTE b, ALTER ATTRIBUTE a SET DATA TYPE varchar(3) COLLATE test0, ADD ATTRIBUTE d boolean CASCADE',
            'ALTER ATTRIBUTE b TYPE varchar(3), ALTER ATTRIBUTE b TYPE varchar(5)',
            'ALTER ATTRIBUTE a TYPE int, ALTER ATTRIBUTE a TYPE text',
            'ALTER ATTRIBUTE b TYPE text COLLATE "C", ALTER ATTRIBUTE b TYPE text COLLATE test0',
            'DROP ATTRIBUTE IF EXISTS absent, DROP ATTRIBUTE b',
            'DROP ATTRIBUTE a, DROP ATTRIBUTE a',
            'ADD ATTRIBUTE q int, ALTER ATTRIBUTE q TYPE text',
            'DROP ATTRIBUTE a, ALTER ATTRIBUTE a TYPE missing',
            'DROP ATTRIBUTE a, ALTER ATTRIBUTE a TYPE text',
            'ADD ATTRIBUTE a missing, DROP ATTRIBUTE nope',
            'ADD ATTRIBUTE a missing, ADD ATTRIBUTE b int',
            'ADD ATTRIBUTE q anyelement, ADD ATTRIBUTE z int',
            'ALTER ATTRIBUTE b TYPE c, DROP ATTRIBUTE nope',
            'ADD ATTRIBUTE ctid int, ADD ATTRIBUTE z int',
            'DROP ATTRIBUTE a, ADD ATTRIBUTE "........pg.dropped.1........" text',
            'ADD ATTRIBUTE q int COLLATE "C", ADD ATTRIBUTE z int']]
        cases += [(f'ALTER TYPE {p} DROP ATTRIBUTE a, ADD ATTRIBUTE b int','')
                  for p in ['test_type3', 'test_type', db+'.app.test_type', 'wrong_db.app.c','missing','witness_1']]
        cases += [('ALTER TYPE later.witness_1 DROP ATTRIBUTE witness_1, DROP ATTRIBUTE witness_1',''),
                  (mask+'DROP ATTRIBUTE a, ADD ATTRIBUTE b int','SET LOCAL ROLE guest;')]
        state = Path(tmp)/'state.json'
        query = state_query()
        successes = errors = 0
        for sql,setup in cases:
            for cmd in (sql,canonical(exe,sql)):
                run = subprocess.run([*pg,'-XAtq','-v','ON_ERROR_STOP=1','-v','VERBOSITY=verbose'],
                    input='BEGIN;SET LOCAL search_path=app,later,pg_catalog;'+setup+query+';'+cmd+';'+query+';ROLLBACK;',
                    capture_output=True,text=True)
                observations = [json.loads(line) for line in run.stdout.splitlines()]
                assert observations, (sql,run.stderr)
                state.write_text(json.dumps({'schemas':[],'tables':[],'structuredTypeState':observations[0]}))
                code = re.search(r'ERROR:\s+([A-Z0-9]{5}):',run.stderr)
                for tier,good,bad in [('contract','valid','invalid'),('checked','checked','rejected')]:
                    p = invoke(exe,['--assurance',tier,'--schema',str(state)],cmd)
                    doc = json.loads(p.stdout)
                    status = bad if run.returncode else good
                    assert (doc['profile'],doc['status'],p.returncode)==(PROFILE,status,EXIT_CODES[status]), (sql,run.stderr,doc)
                    if code:
                        assert doc['diagnostic']['code']=='postgresql.'+code[1], (sql,code[1],doc)
                    else:
                        assert doc['outputStructuredTypeState']==observations[1], (sql,doc,observations[1])
                successes += not run.returncode
                errors += bool(run.returncode)
    print(f'Passed {len(canonical_forms)}/{len(fixtures)} native-accepted ALTER TYPE witnesses, '
          f'{successes} catalog and {errors} SQLSTATE comparisons in both tiers on PostgreSQL {version}.')


if __name__=='__main__':
    main()
