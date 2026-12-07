#!/usr/bin/env python3
"""Compare typed index expressions, predicate, physical attributes and options with PostgreSQL 16."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT
from check_base_types_cli import canonical, invoke
from check_create_schema_cli import native
from check_postgresql_cli import connection, sql_literal

PROFILE = "sqlean-pg16-expression-index-v0.1"
INSPECT = """
SELECT jsonb_build_object('schema',ns.nspname,'name',i.relname,'table',t.relname,'method',am.amname,
  'unique',x.indisunique,'nullsNotDistinct',x.indnullsnotdistinct,'hasPredicate',x.indpred IS NOT NULL,
  'tablespace',s.spcname,'storage',coalesce(to_jsonb(i.reloptions),'[]'),
  'keys',(SELECT jsonb_agg(jsonb_build_object('attnum',x.indkey[k],'className',opc.opcname,
            'flags',x.indoption[k],'collation',coll.collname,'parameters',coalesce(to_jsonb(a.attoptions),'[]')) ORDER BY k)
          FROM generate_series(0,x.indnkeyatts-1) k JOIN pg_opclass opc ON opc.oid=x.indclass[k]
          LEFT JOIN pg_collation coll ON coll.oid=x.indcollation[k]
          JOIN pg_attribute a ON a.attrelid=i.oid AND a.attnum=k+1),
  'includes',coalesce((SELECT jsonb_agg(x.indkey[k] ORDER BY k)
      FROM generate_series(x.indnkeyatts,x.indnatts-1) k),'[]')) ,
  pg_get_expr(x.indexprs,x.indrelid), pg_get_expr(x.indpred,x.indrelid)
FROM pg_index x JOIN pg_class i ON i.oid=x.indexrelid JOIN pg_class t ON t.oid=x.indrelid
JOIN pg_namespace ns ON ns.oid=i.relnamespace JOIN pg_am am ON am.oid=i.relam
LEFT JOIN pg_tablespace s ON s.oid=i.reltablespace
WHERE x.indisvalid AND x.indisready AND x.indimmediate AND i.relname={name} AND ns.nspname='public'
"""

VALID = [
    "CREATE UNIQUE INDEX uq ON t(a) WHERE a IS NOT NULL",
    "CREATE INDEX ON t((a+b), (a), a) WHERE flag",
    "CREATE UNIQUE INDEX ON t((a*3)) INCLUDE (s) NULLS NOT DISTINCT",
    "CREATE INDEX ON t ((coalesce(a,0))) WHERE a % 2 = 1",
    "CREATE INDEX ON ONLY public.t((s || s) COLLATE \"C\" DESC NULLS LAST)",
    "CREATE INDEX ix ON t * (a) WITH (fillfactor=72,deduplicate_items=off) TABLESPACE pg_default",
    "CREATE INDEX ix ON t USING gin(j) WITH (fastupdate=off)",
    "CREATE INDEX ix ON t USING brin(a) WITH (pages_per_range=2)",
    "CREATE INDEX ix ON t USING brin(x bytea_bloom_ops(n_distinct_per_range=-0.5))",
    "CREATE INDEX ix ON t(s) WHERE s LIKE '%berry'",
    "CREATE INDEX ix ON t(a) WHERE a>0 AND a<5",
    "CREATE UNIQUE INDEX named ON t(a) WITH (fillfactor=85)",
]
INVALID = [
    ("CREATE INDEX ON t((CURRENT_DATE))","42P17"), ("CREATE INDEX ON t((DEFAULT))","42601"),
    ("CREATE INDEX ON t(a) WHERE DEFAULT","42601"), ("CREATE INDEX ON t(a) WHERE a","42804"),
    ("CREATE INDEX ON t(((SELECT 1)))","0A000"), ("CREATE INDEX ON t((count(*)))","42803"),
    ("CREATE INDEX ON t((row_number() over ()))","42P20"),
    ("CREATE INDEX ON t USING brin(x bytea_bloom_ops(n_distinct_per_range=-1.1))","22023"),
    ("CREATE INDEX ON t(a int4_ops(foo=3))","22023"),
    ("CREATE INDEX ON t(a) WITH (foo.fillfactor=2)","22023"),
    ("CREATE INDEX ON t(a) WITH (fillfactor=2)","22023"),
    ("CREATE INDEX ON t(a) WITH (fillfactor=80,fillfactor=70)","22023"),
    ("CREATE INDEX ON t(a) TABLESPACE absent","42704"),
    ("CREATE INDEX ON t(a) TABLESPACE pg_global","22023"),
    ("CREATE INDEX ON t(a) INCLUDE ((b+1))","0A000"),
    ("CREATE INDEX ON t(a) INCLUDE (b DESC)","42P17"),
    ("CREATE UNIQUE INDEX ON t USING gin(j) WITH(fastupdate=on)","0A000"),
]

def verify_shapes(exe):
    concrete = [json.loads(line) for line in (ROOT/'fixtures/statement_families/concrete.jsonl').read_text().splitlines()]
    generated = json.loads((ROOT/'fixtures/postgresql_grammar/synthetic.json').read_text())
    for corpus, expect in ((concrete,50),(generated,48)):
        rows = [x for x in corpus if x.get('grammar_family') == 'IndexStmt']
        passed = 0
        assert len(rows)==50
        for row in rows:
            sql = row['sql']
            if ' . * ' in sql:
                assert invoke(exe,['--assurance','syntax'],sql).returncode != 0
            else:
                canon=canonical(exe,sql)
                assert canonical(exe,canon)==canon, sql
                passed+=1
        assert passed==expect

def check(exe,path,text,tier,status):
    r=invoke(exe,['--assurance',tier,'--schema',str(path)],text)
    doc=json.loads(r.stdout)
    assert (r.returncode,doc['status'],doc['profile'])==(EXIT_CODES[status],status,PROFILE),(text,tier,doc,r.stderr)
    return doc

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local-bin',required=True)
    parser.add_argument('--exe',type=Path,default=ROOT/'.lake/build/bin/sqlean')
    args=parser.parse_args()
    exe=args.exe.resolve()
    verify_shapes(exe)
    with connection(args) as pg,TemporaryDirectory() as tmp:
        assert 160000<=int(native(pg,'SHOW server_version_num'))<170000
        native(pg,'CREATE TABLE t(a integer,b integer,s text,flag boolean,j jsonb,x bytea)')
        layout=json.loads(native(pg,"SELECT json_build_object('database',current_database(),'databaseSpace','pg_default',"
            "'effectiveSpace','pg_default','spaces',(SELECT json_agg(json_build_object('name',spcname,"
            "'canCreate',has_tablespace_privilege(oid,'CREATE'))) FROM pg_tablespace))"))
        table={'name':'t','schema':'public','exposeUnqualified':True,'columns':[
            {'name':k,'type':v,'nullable':True} for k,v in [('a','int'),('b','int'),('s','text'),('flag','boolean'),('j','jsonb'),('x','bytea')]]}
        path=Path(tmp)/'schema.json'
        env={'tables':[table],'indexLayout':layout,'indexState':{'indexes':[],'otherRelations':[]}}
        path.write_text(json.dumps(env))
        for sql in VALID:
            observations=[]
            for text in [sql,canonical(exe,sql)]:
                proof=check(exe,path,text,'contract','valid')
                verified=check(exe,path,text,'checked','checked')
                assert verified['requestedIndex']==proof['requestedIndex']
                entry=proof['requestedIndex']
                native_sql=text.rstrip(';')+';'
                actual=native(pg,'BEGIN;'+native_sql+INSPECT.format(name=sql_literal(entry['name']))+';ROLLBACK')
                # psql unaligned separators can also occur in the deparsed concatenation expression.
                descriptor,tail=actual.split('|',1)
                assert json.loads(descriptor)==entry,(sql,json.loads(descriptor),entry)
                assert len(proof['indexExpressions'])==sum(k['attnum']==0 for k in entry['keys'])
                assert (proof['indexPredicate'] is not None)==entry['hasPredicate']
                tables=proof['outputCatalog']['tables']
                if entry['unique'] and (entry['hasPredicate'] or proof['indexExpressions']):
                    assert not tables[0]['uniqueKeys'],(text,tables)
                observations.append((entry,tail,proof['indexPredicate'],proof['indexExpressions']))
            assert observations[0]==observations[1],(sql,observations)
        for sql,state in INVALID:
            for text in (sql,canonical(exe,sql)):
                for tier,status in [('contract','invalid'),('checked','rejected')]:
                    doc=check(exe,path,text,tier,status)
                    assert doc['diagnostic']['code']=='postgresql.'+state,(text,state,doc)
                native(pg,text,state)
    print(f'Passed 98 native-accepted IndexStmt fixture round trips, two grammar action exclusions, '
          f'{2*len(VALID)} native index descriptors and {2*len(INVALID)} SQLSTATE comparisons in both assurance tiers.')

if __name__=='__main__':
    main()
