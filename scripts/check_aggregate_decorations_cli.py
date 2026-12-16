#!/usr/bin/env python3
"""Replay ordered-set and SQL/JSON aggregates, FILTER and grouping sets on PostgreSQL 16."""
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

QUERIES=[
    "SELECT percentile_disc(0.5) WITHIN GROUP(ORDER BY a DESC NULLS LAST) AS q FROM t",
    "SELECT percentile_cont(0.5) WITHIN GROUP(ORDER BY a) AS q FROM t",
    "SELECT percentile_disc(0.5) WITHIN GROUP(ORDER BY a USING >) AS q FROM t",
    "SELECT array_agg(a ORDER BY a USING >) AS a FROM t",
    "SELECT array_agg(DISTINCT a ORDER BY a USING <) AS a FROM t",
    "SELECT json_arrayagg(a ORDER BY a USING >) AS j FROM t",
    "SELECT count() FROM t",
    "SELECT count(a,b) FROM t",
    "SELECT a, percentile_cont(a/10::numeric) WITHIN GROUP (ORDER BY a) AS q FROM t GROUP BY a",
    "SELECT rank(a) WITHIN GROUP (ORDER BY a) AS r FROM t GROUP BY a",
    "SELECT a,rank(a) WITHIN GROUP (ORDER BY a) AS r FROM t GROUP BY a HAVING rank(a) WITHIN GROUP (ORDER BY a)>0",
    "SELECT mode() WITHIN GROUP(ORDER BY b) AS m FROM t",
    "SELECT rank(2) WITHIN GROUP(ORDER BY a) AS r, dense_rank(2) WITHIN GROUP(ORDER BY a) AS d FROM t",
    "SELECT cume_dist(2) WITHIN GROUP(ORDER BY a) AS c,percent_rank(2) WITHIN GROUP(ORDER BY a) AS p FROM t",
    "SELECT array_agg(a ORDER BY b DESC NULLS LAST) AS a FROM t",
    "SELECT array_agg(DISTINCT a ORDER BY a) FILTER(WHERE a>0) AS a FROM t",
    "SELECT string_agg(DISTINCT b,',') FILTER(WHERE length(b)>1) AS s FROM t",
    "SELECT sum(ALL a ORDER BY b) AS s FROM t",
    "SELECT json_arrayagg(a ORDER BY b DESC NULLS LAST RETURNING jsonb) AS j FROM t",
    "SELECT json_arrayagg(a NULL ON NULL RETURNING text) FILTER(WHERE a>1) AS j FROM t",
    "SELECT json_objectagg(a : b ABSENT ON NULL WITH UNIQUE KEYS RETURNING jsonb) AS j FROM t",
    "SELECT json_arrayagg(json_array(a, a+1 RETURNING text) FORMAT JSON) AS j FROM t",
    "SELECT a,b,count(*) AS n FROM t GROUP BY GROUPING SETS ((a,b),(),())",
    "SELECT a, count(*) AS n FROM t GROUP BY a, GROUPING SETS ((b),())",
    "SELECT a,b,count(*) AS n FROM t GROUP BY CUBE(a,b)",
    "SELECT a,b,count(*) AS n FROM t GROUP BY ROLLUP((a,b))",
    "SELECT a,sum(a) AS n FROM t GROUP BY DISTINCT GROUPING SETS (a, a, ())",
    "SELECT sum(a) AS n FROM t GROUP BY GROUPING SETS(GROUPING SETS(ROLLUP(a),GROUPING SETS(CUBE(a)))) ORDER BY 1 DESC",
    "SELECT json_arrayagg(a RETURNING integer) FROM t",
]

def hypothetical_collations():
    """Pair direct arguments with ordering keys, independently for each key."""
    source=" FROM (VALUES ('fred'),('jim')) v(x)"
    grouped=""" FROM (SELECT 'bar'::text COLLATE "C" AS c,'foo'::text COLLATE "POSIX" AS p) v GROUP BY c,p"""
    one="'adam'::text COLLATE \"C\""
    two="'a'::text COLLATE \"C\",'z'::text COLLATE \"POSIX\""
    cases={}
    for function in ("rank","dense_rank","percent_rank","cume_dist"):
        for direct,keys,relation,state in [
            (one, 'x COLLATE "POSIX"', source, "42P21"),
            (one, 'x COLLATE "C"', source, "00000"),
            (two, 'x COLLATE "C",x COLLATE "POSIX"', source, "00000"),
            (two, 'x COLLATE "C",x COLLATE "C"', source, "42P21"),
            ("c", "p", grouped, "42P21"),
            ("c", 'p COLLATE "C"', grouped, "00000"),
            ('c COLLATE "POSIX"', "p", grouped, "00000"),
        ]:
            cases[f"SELECT {function}({direct}) WITHIN GROUP (ORDER BY {keys}){relation}"]=state
    return cases


HYPOTHETICAL_COLLATIONS=hypothetical_collations()
QUERIES.extend(HYPOTHETICAL_COLLATIONS)

BAD=[
    'SELECT rank(DISTINCT 1) WITHIN GROUP (ORDER BY a) FROM t',
    'SELECT rank(VARIADIC a) WITHIN GROUP (ORDER BY a) FROM t',
    'SELECT rank(a ORDER BY a) WITHIN GROUP (ORDER BY a) FROM t',
]
DISPLAY={'int32':'integer','bigint':'bigint','int32[]':'integer[]'}
CATALOG="""SELECT json_agg(json_build_array(attname,format_type(atttypid,atttypmod),collname) ORDER BY attnum)
    FROM pg_attribute a LEFT JOIN pg_collation c ON c.oid=a.attcollation WHERE attrelid='pg_temp.agg_view'::regclass
    AND attnum>0 AND NOT attisdropped"""


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--local-bin',type=Path,required=True)
    cli.add_argument('--exe',type=Path,default=ROOT/'.lake/build/bin/sqlean')
    args=cli.parse_args()
    exe=args.exe.resolve()
    real=[json.loads(s) for s in (ROOT/'fixtures/statement_families/concrete.jsonl').read_text().splitlines()]
    fixtures=[r['sql'] for r in real if r['grammar_family'] in ['SelectStmt','ExplainStmt'] and re.search(
             r'JSON_ARRAYAGG|WITHIN\s+GROUP|GROUPING\s+SETS|string_agg\s*\(distinct',r['sql'],re.I)]
    # A parenthesized comma-list can be followed by a row predicate.
    syntax_controls=["SELECT count(*) FROM t GROUP BY (a,b) IS NULL"]
    with connection(args) as pg, TemporaryDirectory() as tmp:
        lib=compile_oracle(args.local_bin.resolve(),Path(tmp))
        inputs=fixtures+syntax_controls+QUERIES+BAD
        version,raw=oracle(pg,lib,inputs)
        accepted=[]
        for sql in inputs:
            form=typed(exe,sql)
            assert (form is not None)==(raw[sql]=='00000'),(sql,form,raw[sql])
            if form is not None:
                assert typed(exe,form)==form,(sql,form)
                accepted.append(form)
        _,rr=oracle(pg,lib,accepted)
        assert all(rr[f]=='00000' for f in accepted)
        native(pg,'CREATE TABLE t(a int NOT NULL,b text COLLATE "C" NOT NULL); INSERT INTO t VALUES(1,\'aa\'),(2,\'bb\'),(3,\'aa\');')
        schema=Path(tmp)/'state.json'
        schema.write_text(json.dumps({'tables':[{'name':'t','columns':[
            {'name':'a','type':'int','nullable':False},{'name':'b','type':'text','nullable':False}],
            'columnCollations':[{'column':'b','collation':'C'}]}]}))
        valid=invalid=0
        for sql in QUERIES:
            source_rows=None
            for form in [sql,canonical(exe,sql)]:
                run=subprocess.run([*pg,'-XAtq','-v','ON_ERROR_STOP=1','-v','VERBOSITY=verbose'],
                    input='BEGIN;CREATE TEMP VIEW agg_view AS '+form.rstrip(';')+';'+CATALOG+
                        ';SELECT json_agg(to_jsonb(v) ORDER BY to_jsonb(v)::text) FROM agg_view v;ROLLBACK;',
                    capture_output=True,text=True)
                code=re.search(r'ERROR:\s+([A-Z0-9]{5}):',run.stderr)
                if sql in HYPOTHETICAL_COLLATIONS:
                    assert (code[1] if code else '00000')==HYPOTHETICAL_COLLATIONS[sql],(form,run.stderr)
                observations=[json.loads(s) for s in run.stdout.splitlines()]
                for tier,good,bad in [('contract','valid','invalid'),('checked','checked','rejected')]:
                    proc=invoke(exe,['--assurance',tier,'--schema',str(schema)],form)
                    doc=json.loads(proc.stdout)
                    status=bad if run.returncode else good
                    assert (doc['status'],proc.returncode)==(status,EXIT_CODES[status]),(form,doc,run.stderr)
                    if code:
                        assert doc['diagnostic']['code']=='postgresql.'+code[1],(sql,code[1],doc)
                    else:
                        cols=doc['outputColumns']
                        predicted=[[c['name'],DISPLAY.get(c['type'],c['type']),coll]
                                   for c,coll in zip(cols,doc['outputCollations'])]
                        assert predicted==observations[0],(sql,predicted,observations[0])
                        assert all(c['nullable'] or all(r[c['name']] is not None for r in observations[1]) for c in cols),(sql,doc,observations)
                        if 'GROUPING SETS ((a,b),()' in sql:
                            assert [c['nullable'] for c in cols]==[True,True,False]
                if not code:
                    if source_rows is None: source_rows=observations[1]
                    assert source_rows==observations[1],(sql,form,observations)
                valid+=not run.returncode
                invalid+=bool(run.returncode)
    print(f'Passed {len(fixtures)} upstream SELECT/EXPLAIN round trips, {len(syntax_controls)} authored syntax controls, '
          f'{len(BAD)} native grammar action rejections, '
          f'{valid} descriptor and row comparisons, and {invalid} SQLSTATE comparisons in both tiers on PostgreSQL {version}.')


if __name__=='__main__':
    main()
