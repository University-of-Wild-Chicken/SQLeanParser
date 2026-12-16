#!/usr/bin/env python3
"""Replay heap inheritance, type and cluster dependencies, and domain constraint productions."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXE, EXIT_CODES
from check_base_types_cli import invoke
from check_create_schema_cli import native
from check_domain_definitions_cli import snapshot as domain_snapshot
from check_postgresql_cli import connection, sql_literal
from check_postgresql_raw_actions_cli import compile_oracle, oracle, typed
from check_relation_alterations_cli import RELS, SETUP, normalize, snapshot as relation_snapshot

IDS = {280,281,295,296,297,298,322,383,385,402,427,428,430,432,455,469}
CONTROLS = {
    **{"ALTER TABLE witness_1 ALTER witness_1 SET " + option + " 1.25": "22P02"
       for option in ("CACHE", "INCREMENT BY", "START WITH", "MAXVALUE", "MINVALUE")},
    "ALTER TABLE witness_1 ALTER witness_1 SET SEQUENCE NAME somewhere": "42601",
    "ALTER TABLE witness_1 ALTER witness_1 SET LOGGED": "XX000",
    "ALTER TABLE witness_1 ALTER witness_1 SET UNLOGGED": "XX000",
    "CREATE DOMAIN fresh INT UNIQUE WITH (fillfactor)": "42601",
    "ALTER DOMAIN dom ADD PRIMARY KEY (x) WITH (fillfactor=80)": "42601",
    'ALTER TABLE witness_1 CLUSTER ON idx1':'00000',
    'ALTER TABLE witness_1 CLUSTER ON partial_idx':'0A000',
    'ALTER TABLE witness_1 CLUSTER ON hash_idx':'0A000',
    'ALTER TABLE witness_1 CLUSTER ON absent':'42704',
    'ALTER TABLE witness_1 CLUSTER ON idx':'42809',
    'ALTER TABLE witness_1 SET WITHOUT CLUSTER':'00000',
    'ALTER TABLE compatible INHERIT parent':'00000',
    'ALTER TABLE inherited NO INHERIT parent':'00000',
    'ALTER TABLE incompatible INHERIT parent':'42804',
    'ALTER TABLE different_collation INHERIT parent':'42P21',
    'ALTER TABLE compatible INHERIT absent':'42P01',
    'ALTER TABLE compatible NO INHERIT parent':'42P01',
    'ALTER TABLE compatible OF public.rowtype':'00000',
    'ALTER TABLE compatible OF public.absent':'42704',
    'ALTER TABLE incompatible OF public.rowtype':'42804',
    'ALTER TABLE compatible OF public.compatible':'42809',
    'ALTER TABLE inherited OF public.rowtype':'42809',
    'ALTER TABLE typed_table NOT OF':'00000',
    'ALTER TABLE typed_table INHERIT parent':'42809',
    'ALTER TABLE compatible ALTER x RESTART WITH -1.25':'55000',
    'ALTER TABLE compatible ALTER absent RESTART WITH 1.25':'42703',
    'ALTER TABLE compatible ADD c INT COMPRESSION DEFAULT':'00000',
    'ALTER TABLE compatible ADD c INT STORAGE DEFAULT':'00000',
    'CREATE DOMAIN fresh INT NOT DEFERRABLE':'0A000',
    'ALTER DOMAIN dom ADD UNIQUE (x) INCLUDE (x)':'42601',
    'CREATE DOMAIN fresh INT REFERENCES parent MATCH FULL':'42601',
    'CREATE DOMAIN fresh INT REFERENCES parent MATCH SIMPLE':'42601',
    'ALTER DOMAIN dom ADD EXCLUDE (x WITH OPERATOR(pg_catalog.~))':'42601',
    'CREATE DOMAIN fresh INT UNIQUE USING INDEX TABLESPACE pg_default':'42601',
    'CREATE DOMAIN fresh INT GENERATED ALWAYS AS IDENTITY (NO CYCLE)':'XX000',
}
EXTRA_SETUP = """CREATE TABLE witness_1(witness_1 integer GENERATED ALWAYS AS IDENTITY);
 CREATE INDEX idx1 ON witness_1(witness_1); CREATE INDEX partial_idx ON witness_1(witness_1) WHERE witness_1>0;
 CREATE INDEX hash_idx ON witness_1 USING hash(witness_1); ALTER TABLE witness_1 CLUSTER ON idx1;
 CREATE TABLE parent(x text COLLATE "C"); CREATE TABLE compatible(x text COLLATE "C");
 CREATE TABLE incompatible(x int); CREATE TABLE different_collation(x text);
 CREATE TABLE inherited() INHERITS(parent); CREATE TYPE public.rowtype AS (x text COLLATE "C");
 CREATE TABLE typed_table OF public.rowtype; CREATE DOMAIN dom integer; CREATE TABLE cells(v dom); INSERT INTO cells VALUES (NULL);"""
NAMES = ['tab','idx','ft','witness_1','idx1','partial_idx','hash_idx','parent','compatible','incompatible',
         'different_collation','inherited','typed_table']
NAMES_SQL = '(' + ','.join(map(sql_literal,NAMES)) + ')'
RELATIONS = RELS.replace("('tab','idx','ft')", NAMES_SQL)
TYPES = ['rowtype','compatible','witness_1','absent']
TYPE_SQL = '(' + ','.join(map(sql_literal,TYPES)) + ')'
RELID = "jsonb_build_object('schema',n.nspname,'name',c.relname)"
TYPEID = "jsonb_build_object('schema',tn.nspname,'name',t.typname)"
FIELD = "jsonb_build_object('name',a.attname,'typeOid',a.atttypid::int,'modifier',a.atttypmod,'collation',a.attcollation::int)"
TABLES = f"""SELECT coalesce(jsonb_agg(jsonb_build_object('id',{RELID},
  'parents',coalesce((SELECT jsonb_agg(jsonb_build_object('schema',pn.nspname,'name',p.relname) ORDER BY i.inhseqno)
    FROM pg_inherits i JOIN pg_class p ON p.oid=i.inhparent JOIN pg_namespace pn ON pn.oid=p.relnamespace
    WHERE i.inhrelid=c.oid),'[]'), 'ofType',CASE WHEN t.oid IS NOT NULL THEN {TYPEID} END,
  'permanent',c.relpersistence='p','partition',c.relispartition,
  'transitionTrigger',EXISTS(SELECT FROM pg_trigger tr WHERE tr.tgrelid=c.oid AND (tgoldtable IS NOT NULL OR tgnewtable IS NOT NULL)),
  'fields',coalesce((SELECT jsonb_agg({FIELD} || jsonb_build_object('inheritanceCount',a.attinhcount,'isLocal',a.attislocal) ORDER BY attnum)
    FROM pg_attribute a WHERE attrelid=c.oid AND attnum>0 AND NOT attisdropped),'[]')) ORDER BY c.relname COLLATE "C"),'[]')
  FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace LEFT JOIN pg_type t ON t.oid=c.reloftype
  LEFT JOIN pg_namespace tn ON tn.oid=t.typnamespace WHERE n.nspname='public' AND c.relkind IN ('r','f') AND c.relname IN {NAMES_SQL}"""
INDEXES = f"""SELECT coalesce(jsonb_agg(jsonb_build_object('id',{RELID},
  'table',jsonb_build_object('schema',tn.nspname,'name',heap.relname),'clusterable',pg_index_has_property(c.oid,'clusterable'),
  'partialIndex',i.indpred IS NOT NULL,'valid',i.indisvalid,'clustered',i.indisclustered) ORDER BY c.relname COLLATE "C"),'[]')
  FROM pg_index i JOIN pg_class c ON c.oid=i.indexrelid JOIN pg_namespace n ON n.oid=c.relnamespace JOIN pg_class heap ON heap.oid=i.indrelid
  JOIN pg_namespace tn ON tn.oid=heap.relnamespace WHERE n.nspname='public' AND c.relname IN {NAMES_SQL}"""
TYPE_ROWS = f"""SELECT coalesce(jsonb_agg(jsonb_build_object('id',{TYPEID},'freestanding',c.relkind='c','usable',has_type_privilege(t.oid,'USAGE'),
  'fields',coalesce((SELECT jsonb_agg({FIELD} ORDER BY attnum) FROM pg_attribute a WHERE a.attrelid=c.oid AND attnum>0 AND NOT attisdropped),'[]'))
  ORDER BY t.typname COLLATE "C"),'[]') FROM pg_type t JOIN pg_namespace tn ON tn.oid=t.typnamespace JOIN pg_class c ON c.oid=t.typrelid
  WHERE tn.nspname='public' AND t.typname IN {TYPE_SQL}"""
PROJECTION = f"SELECT jsonb_build_array(({RELATIONS}),({TABLES}),({INDEXES}),({TYPE_ROWS}))"


def native_outcome(pg, sql):
    run = subprocess.run([*pg,'-XqAt','-v','VERBOSITY=verbose','-v','ON_ERROR_STOP=1'],
                         input='BEGIN;'+sql.rstrip(';')+';'+PROJECTION+';ROLLBACK;', text=True,capture_output=True)
    if run.returncode:
        error = re.search(r'ERROR:\s+([\dA-Z]{5}):',run.stderr)
        assert error, (sql,run.stderr)
        return error[1],None
    return '00000',json.loads(run.stdout)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exe', type=Path, default=EXE)
    parser.add_argument('--local-bin', type=Path, required=True)
    args=parser.parse_args()
    exe=args.exe.resolve()
    witnesses=[json.loads(line) for line in (ROOT/'fixtures/postgresql_grammar/production_witnesses.jsonl').read_text().splitlines()]
    cases={r['sql']:None for r in witnesses if int(r['id'].rsplit('-',1)[1]) in IDS}
    assert len(cases)==len(IDS)
    cases.update(CONTROLS)
    with connection(args) as pg, TemporaryDirectory() as tmp:
        native(pg,SETUP+EXTRA_SETUP)
        rels,tables,indexes,types=json.loads(native(pg,PROJECTION))
        state=relation_snapshot(pg,[(s,'',None) for s in cases])
        state['relations']=rels
        state['relationships']={'tables':tables,'indexes':indexes,'types':types,'closedTypes':TYPES}
        words={word.lower() for sql in cases for word in re.findall(r'[a-zA-Z_][a-zA-Z0-9_]*',sql)}
        state['closedNames']=sorted(set(state['closedNames']) | set(NAMES))
        file=Path(tmp)/'state.json'
        file.write_text(json.dumps({'tables':[],'domainState':domain_snapshot(pg,words),
                                    'relationAlterState':state}))
        forms=[]
        for sql,expected in cases.items():
            printed=typed(exe,sql)
            assert printed is not None and typed(exe,printed)==printed,(sql,printed)
            forms.extend((s,expected) for s in (sql,printed))
        version,raw=oracle(pg,compile_oracle(args.local_bin.resolve(),Path(tmp)),[s for s,_ in forms])
        assert all(v=='00000' for v in raw.values()),raw
        counts=Counter()
        for sql,expected in forms:
            statecode,projection=native_outcome(pg,sql)
            assert expected is None or statecode==expected,(sql,statecode,expected)
            for tier in ('contract','checked'):
                proc=invoke(exe,['--assurance',tier,'--schema',str(file)],sql)
                answer=json.loads(proc.stdout)
                status=('valid' if tier=='contract' else 'checked') if statecode=='00000' else ('invalid' if tier=='contract' else 'rejected')
                assert (answer['status'],proc.returncode)==(status,EXIT_CODES[status]),(sql,statecode,answer)
                if projection is None:
                    assert answer['diagnostic']['code']=='postgresql.'+statecode,(sql,statecode,answer)
                else:
                    after=answer['outputRelationAlterState']; deps=after['relationships']
                    observed,tabs,idx,tys=projection
                    assert normalize(after['relations'])==normalize(observed),(sql,'relation successor')
                    for key,observed in [('tables',tabs),('indexes',idx),('types',tys)]:
                        assert deps[key]==observed,(sql,key,[(a,b) for a,b in zip(deps[key],observed,strict=True) if a!=b])
            counts[statecode]+=1
    print(f'PostgreSQL {version}: {len(IDS)} production witnesses, {len(CONTROLS)} controls, '
          f'{len(forms)} source/canonical observations in both tiers: {dict(counts)}')


if __name__=='__main__':
    main()
