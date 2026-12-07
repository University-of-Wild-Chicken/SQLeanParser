#!/usr/bin/env python3
"""Compare PostgreSQL 16 extended statistics definitions, attribute order and target changes."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-extended-statistics-v0.1"
ADMIN = "sqlean_test"
OBJ = {"kind": "table", "name": "items", "schema": "public"}
TABLE = {"name":"items", "schema":"public", "exposeUnqualified":True,
         "columns":[{"name":"a","type":"int"},{"name":"b","type":"int"},{"name":"s","type":"text"}]}
STATE = {"database":"postgres", "currentUser":ADMIN, "sessionUser":ADMIN, "roles":[ADMIN,"reader"],
         "namespaces":["public","app"], "searchPath":["public","app"], "usableSchemas":["public","app"],
         "objects":[{"id":OBJ,"owner":ADMIN,"columns":["a","b","s"]}], "acl":[]}

CATALOG = """SELECT coalesce(json_agg(json_build_object('schema',n.nspname,'name',e.stxname,
  'owner',pg_get_userbyid(e.stxowner),'table',json_build_object('schema','public','name','items','kind','table'),
  'keys',coalesce((SELECT json_agg(a.attname ORDER BY a.attnum) FROM pg_attribute a
      WHERE a.attrelid=e.stxrelid AND a.attnum=ANY(e.stxkeys)),'[]'),
  'kinds',e.stxkind,'expressions',coalesce(pg_get_statisticsobjdef_expressions(e.oid),ARRAY[]::text[]),
  'target',e.stxstattarget) ORDER BY n.nspname,e.stxname),'[]') FROM pg_statistic_ext e
  JOIN pg_namespace n ON n.oid=e.stxnamespace WHERE e.stxrelid='public.items'::regclass"""

CASES = [
    ("CREATE STATISTICS sample ON b,a FROM items", None),
    ("CREATE STATISTICS IF NOT EXISTS sample ON a,b FROM items", None),
    ("CREATE STATISTICS sample ON a,b FROM items","42710"),
    ("CREATE STATISTICS app.sample (dependencies,mcv,dependencies) ON (items.b),s FROM public.items",None),
    ("CREATE STATISTICS expr_only ON (a + b) FROM items",None),
    ("CREATE STATISTICS ON (a + 1),s FROM items",None),
    ("CREATE STATISTICS ON (a + 1),s FROM items",None),
    ("CREATE STATISTICS (ndistinct) ON (b),a FROM items",None),
    ("CREATE STATISTICS mixed (mcv) ON b,(s IS NULL),a FROM items",None),
    ("CREATE STATISTICS bad (ndistinct) ON (a + b) FROM items","0A000"),
    ("CREATE STATISTICS bad (unexpected) ON a,b FROM items","42601"),
    ("CREATE STATISTICS bad ON a,(items.a) FROM items","42701"),
    ("CREATE STATISTICS bad ON b FROM items","42P17"),
    ("CREATE STATISTICS bad ON (items.b) FROM items","42P17"),
    ("CREATE STATISTICS bad ON absent,b FROM items","42703"),
    ("CREATE STATISTICS bad ON a,b,s,a,b,s,a,b,s FROM items","54011"),
    ("ALTER STATISTICS sample SET STATISTICS +9",None),
    ("ALTER STATISTICS app.sample SET STATISTICS 10001",None),
    ("ALTER STATISTICS sample SET STATISTICS -1",None),
    ("ALTER STATISTICS app.sample SET STATISTICS 0",None),
    ("ALTER STATISTICS sample SET STATISTICS -2","22023"),
    ("ALTER STATISTICS IF EXISTS absent SET STATISTICS -2","22023"),
    ("ALTER STATISTICS absent SET STATISTICS 20","42704"),
    ("ALTER STATISTICS IF EXISTS app.absent SET STATISTICS 20",None),
]


def normalize(psql, definition):
    sql = ("BEGIN; CREATE STATISTICS native_expression_probe ON (" + definition + ") FROM public.items; "
           "SELECT (pg_get_statisticsobjdef_expressions(oid))[1] FROM pg_statistic_ext "
           "WHERE stxname='native_expression_probe'; ROLLBACK")
    return native(psql, sql)


def run(psql, path, render):
    native(psql, "CREATE SCHEMA app; CREATE ROLE reader; CREATE TABLE public.items(a int,b int,s text)")
    for actor, sql, code in [(ADMIN, sql, code) for sql, code in CASES] + [
            ("reader","CREATE STATISTICS access_stats ON a,b FROM items","42501"),
            ("reader","ALTER STATISTICS sample SET STATISTICS 7","42501")]:
        before = json.loads(native(psql,CATALOG))
        setup = {"creationSchema":"public", "createSchemas":["public","app"] if actor == ADMIN else [],
                 "entries":before}
        path.write_text(json.dumps({"tables":[TABLE],"privilegeState":dict(STATE,currentUser=actor),
                                    "statisticsState":setup}))
        command = canonical(sql) if render else sql
        p = invoke(["--assurance","contract","--schema",str(path)],stdin=command)
        r = json.loads(p.stdout)
        status = "invalid" if code else "valid"
        assert (r["status"],r["profile"],p.returncode) == (status,PROFILE,EXIT_CODES[status]), (sql,r)
        if code and r["diagnostic"]["code"].startswith("postgresql."):
            assert r["diagnostic"]["code"] == "postgresql."+code,(sql,r)
        native(psql,"SET ROLE " + actor + "; SET search_path=public,app; " + command,code)
        after = json.loads(native(psql,CATALOG))
        if code:
            assert before == after,sql
        else:
            expected = sorted(r["outputStatisticsState"]["entries"],key=lambda e:(e["schema"],e["name"]))
            for e in expected:
                e["expressions"] = [normalize(psql,t) for t in e["expressions"]]
            assert expected == after,(sql,expected,after)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    sources = [r["sql"] for r in map(json.loads,(ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines())
               if r["grammar_family"] in {"CreateStatsStmt","AlterStatsStmt"}]
    accepted = 0
    for sql in sources:
        p = invoke(["--postgres"],stdin=sql)
        if p.returncode:
            assert "parse error" in p.stderr,(sql,p)
        else:
            assert canonical(p.stdout) == p.stdout.strip(),sql
            accepted += 1
    assert len(sources) == 53 and accepted >= 50, (len(sources),accepted)
    for render in [False,True]:
        with connection(args) as psql, TemporaryDirectory() as directory:
            run(psql,Path(directory)/"schema.json",render)
    print(f"PASS: {accepted}/{len(sources)} original statistics sources round-trip, {2*(len(CASES)+2)} native catalog and SQLSTATE comparisons")


if __name__ == "__main__":
    main()
