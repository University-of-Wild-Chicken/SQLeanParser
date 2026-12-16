#!/usr/bin/env python3
"""Compare named PostgreSQL windows, including unused and copied definitions."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT
from check_create_schema_cli import native
from check_postgresql_cli import connection
from check_prepared_materialization_cli import canon, invoke

SELECTED = [
    ("SELECT WINDOW w AS ()", [[]]),
    ("SELECT 1 AS x WINDOW w AS (), inherited AS (w)", [[1]]),
    ("SELECT i FROM seq WINDOW unused AS (ORDER BY i)", [[1],[2],[4],[5]]),
    ("SELECT i, rank() OVER w AS rk FROM seq WINDOW w AS (ORDER BY p)", [[1,1],[2,1],[4,3],[5,3]]),
    ("SELECT i, row_number() OVER w2 AS n FROM seq WINDOW w AS (PARTITION BY p), w2 AS (w ORDER BY i DESC)",
     [[1,2],[2,1],[4,2],[5,1]]),
    ("SELECT i, sum(i) OVER (w ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) AS n FROM seq WINDOW w AS (ORDER BY i)",
     [[1,1],[2,3],[4,6],[5,9]]),
    ("SELECT i, count(*) OVER w AS n FROM seq WINDOW w AS (PARTITION BY p ORDER BY i ROWS CURRENT ROW)",
     [[1,1],[2,1],[4,1],[5,1]]),
    ("SELECT i, sum(i) OVER framed AS n FROM seq WINDOW base AS (ORDER BY i), framed AS (base ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW)",
     [[1,1],[2,3],[4,7],[5,12]]),
    ("SELECT i, first_value(i) OVER w AS a, last_value(i) OVER w AS b, lag(i) OVER w AS c, lead(i,1) OVER w AS d "
     "FROM seq WINDOW base AS (PARTITION BY p), w AS (base ORDER BY i ROWS BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING)",
     [[1,1,2,None,2],[2,1,2,1,None],[4,4,5,None,5],[5,4,5,4,None]]),
    ("SELECT i, last_value(i) OVER (ORDER BY i RANGE BETWEEN CURRENT ROW AND 2 FOLLOWING) AS b FROM seq",
     [[1,2],[2,4],[4,5],[5,5]]),
    ("SELECT i, first_value(i::numeric(5,2)) OVER w AS a, lead(i::numeric(5,2)) OVER w AS b, "
     "array_agg(i::numeric(5,2)) OVER w AS c FROM seq WINDOW w AS (ORDER BY i ROWS CURRENT ROW)",
     [[1,1,2,[1]],[2,2,4,[2]],[4,4,5,[4]],[5,5,None,[5]]]),
    ("SELECT i, bool_and(i > 1) OVER w AS a, bool_or(i > 4) OVER w AS b, every(i < 5) OVER w AS c "
     "FROM seq WINDOW w AS (PARTITION BY p)",
     [[1,False,False,True],[2,False,False,True],[4,True,True,False],[5,True,True,False]]),
    ("SELECT i, array_agg(i) OVER w AS a FROM seq WINDOW w AS (ORDER BY i ROWS BETWEEN 1 PRECEDING AND CURRENT ROW)",
     [[1,[1]],[2,[1,2]],[4,[2,4]],[5,[4,5]]]),
    ("SELECT i, var_pop(i::smallint) OVER w AS a, stddev_pop(i::bigint) OVER w AS b, "
     "variance(i::numeric) OVER w AS c, stddev(i) OVER w AS d, var_samp(i::real) OVER w AS e, "
     "stddev_samp(i::double precision) OVER w AS f FROM seq WINDOW w AS (ORDER BY i ROWS CURRENT ROW)",
     [[i,0,0,None,None,None,None] for i in (1,2,4,5)]),
]
REFUSED = [
    ("SELECT 1 WINDOW w AS (), w AS ()", "42P20"),
    ("SELECT 1 WINDOW w AS (later), later AS ()", "42704"),
    ("SELECT rank() OVER missing FROM seq", "42704"),
    ("SELECT rank() OVER (w PARTITION BY p) FROM seq WINDOW w AS ()", "42P20"),
    ("SELECT rank() OVER (w ORDER BY i) FROM seq WINDOW w AS (ORDER BY p)", "42P20"),
    ("SELECT rank() OVER (w) FROM seq WINDOW w AS (ORDER BY i ROWS CURRENT ROW)", "42P20"),
    ("SELECT last_value(i) OVER missing FROM seq", "42704"),
    ("SELECT var_pop(i) OVER (w ORDER BY i) FROM seq WINDOW w AS (ORDER BY p)", "42P20"),
    ("SELECT first_value(i) OVER (ORDER BY i ROWS BETWEEN p PRECEDING AND CURRENT ROW) FROM seq", "42P10"),
]
SYNTHETIC = {
    ("CreateAsStmt",42),("CreateMatViewStmt",32),("ExplainStmt",35),
    ("PrepareStmt",30),("SelectStmt",23),("SelectStmt",45),("ViewStmt",38),
}

def syntax(exe):
    fixture = ROOT/"fixtures/postgresql_grammar/synthetic.json"
    sources=[r["sql"] for r in json.loads(fixture.read_text()) if
             (r["grammar_family"],int(r["id"].split("-")[-1])) in SYNTHETIC]
    fixture = ROOT/"fixtures/statement_families/concrete.jsonl"
    sources.extend(r["sql"] for r in map(json.loads,fixture.read_text().splitlines()) if r["grammar_family"]=="SelectStmt" and
                   ("WINDOW wnd AS" in r["sql"] or "WINDOW w AS (order by four)" in r["sql"]))
    assert len(sources)==9,len(sources)
    for sql in sources:
        canonical=canon(exe,sql)
        assert canon(exe,canonical)==canonical,sql

def observe(pg, sql):
    raw=native(pg, "BEGIN; CREATE TEMP VIEW window_result AS "+sql+"; SELECT json_build_object("
       "'names', (SELECT coalesce(json_agg(attname ORDER BY attnum),'[]') FROM pg_attribute "
       "WHERE attrelid='window_result'::regclass AND attnum>0), 'types', (SELECT coalesce(json_agg("
       "format_type(atttypid,atttypmod) ORDER BY attnum),'[]') FROM pg_attribute "
       "WHERE attrelid='window_result'::regclass AND attnum>0), 'rows',"
       "(SELECT coalesce(json_agg(row_to_json(r)),'[]') FROM window_result r)); ROLLBACK")
    actual=json.loads(raw)
    return actual["names"],actual["types"],sorted([[row[key] for key in actual["names"]] for row in actual["rows"]])

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sqlean",type=Path,default=ROOT/".lake/build/bin/sqlean")
    ap.add_argument("--local-bin",required=True)
    args=ap.parse_args()
    exe=args.sqlean.resolve()
    syntax(exe)
    with connection(args) as pg, TemporaryDirectory() as tmp:
        native(pg,"CREATE TABLE seq(p integer NOT NULL,i integer NOT NULL); INSERT INTO seq VALUES (1,2),(2,5),(1,1),(2,4)")
        path=Path(tmp)/"tables.json"
        path.write_text(json.dumps({"tables":[{"name":"seq","columns":[{"name":n,"type":"INTEGER","nullable":False} for n in ["p","i"]]}]}))
        for sql,expected in SELECTED+REFUSED:
            canonical=canon(exe,sql)
            assert canon(exe,canonical)==canonical,sql
            for text in (sql,canonical):
                for tier in ("checked","contract"):
                    result=invoke(exe,["--assurance",tier,"--schema",str(path)],text)
                    doc=json.loads(result.stdout)
                    rejected=isinstance(expected,str)
                    status=("invalid" if rejected else "valid") if tier=="contract" else ("rejected" if rejected else "checked")
                    assert (doc["status"],result.returncode)==(status,EXIT_CODES[status]),(text,doc)
                    if rejected:
                        assert doc["diagnostic"]["code"]=="postgresql."+expected,(text,doc)
                if rejected:
                    native(pg,text,expected)
                else:
                    names, types, rows=observe(pg,text)
                    pg_types={"int32":"integer","int64":"bigint","int32[]":"integer[]","bool":"boolean"}
                    assert types==[pg_types.get(c["type"],c["type"]) for c in doc["outputColumns"]],(text,doc,types)
                    assert names==[col["name"] for col in doc["outputColumns"]] and rows==expected,(text,doc,names,rows)
    print(f"PASS: 9 original/synthetic named WINDOW breakpoints, {2*(len(SELECTED)+len(REFUSED))} native source/canonical comparisons")

if __name__=="__main__":
    main()
