#!/usr/bin/env python3
"""Compare PostgreSQL row policy namespaces, roles, command restrictions and stored predicates."""
import argparse
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-row-policy-v0.1"
OBJ={"schema":"public","name":"items","kind":"table"}
STATE={"database":"postgres","currentUser":"sqlean_test","sessionUser":"sqlean_test","roles":["sqlean_test","reader"],
       "namespaces":["public","pg_catalog"],"searchPath":["pg_catalog","public"],"usableSchemas":["pg_catalog","public"],
       "objects":[{"id":OBJ,"owner":"sqlean_test","columns":["k","v"]}],"acl":[]}
TABLE={"name":"items","schema":"public","exposeUnqualified":True,"columns":[{"name":"k","type":"int"},{"name":"v","type":"text"}]}
CASES=[
 ("CREATE POLICY visible ON items FOR SELECT TO reader USING (k > 1)","valid",None),
 ("ALTER POLICY visible ON items USING (items.k >= 3 AND v IS NOT NULL)","valid",None),
 ("CREATE POLICY writer ON public.items AS RESTRICTIVE FOR INSERT WITH CHECK (k > 0)","valid",None),
 ("ALTER POLICY writer ON items TO CURRENT_ROLE WITH CHECK (k <> 0)","valid",None),
 ("CREATE POLICY modify ON items FOR UPDATE USING (k > 2) WITH CHECK (k < 10)","valid",None),
 ("ALTER POLICY modify ON items TO PUBLIC, missing_after_public","valid",None),
 ("ALTER POLICY modify ON items TO reader,reader","valid",None),
 ("ALTER POLICY visible ON items","valid",None),
 ("CREATE POLICY remove ON items FOR DELETE USING (true)","valid",None),
 ("CREATE POLICY all_rows ON items","valid",None),
 ("CREATE POLICY subquery_ok ON items USING (k > (SELECT 1))","valid",None),
 ("CREATE POLICY exists_ok ON items USING (EXISTS (SELECT 1 WHERE true))","valid",None),
 ("CREATE POLICY visible ON items","invalid","42710"),
 ("ALTER POLICY absent ON items","invalid","42704"),
 ("CREATE POLICY bad ON items FOR SELECT WITH CHECK (true)","invalid","42601"),
 ("CREATE POLICY bad ON items FOR DELETE WITH CHECK (true)","invalid","42601"),
 ("CREATE POLICY bad ON items FOR INSERT USING (true)","invalid","42601"),
 ("ALTER POLICY writer ON items USING (true)","invalid","42601"),
 ("ALTER POLICY visible ON items TO missing_before_public, PUBLIC","invalid","42704"),
 ("CREATE POLICY bad ON items USING (missing > 0)","invalid","42703"),
 ("CREATE POLICY bad ON items USING (k)","invalid","42804"),
]
META="""SELECT coalesce(json_agg(json_build_object('name',polname,'table',json_build_object('kind','table','name','items','schema','public'),
  'command',CASE polcmd WHEN '*' THEN 'all' WHEN 'r' THEN 'select' WHEN 'a' THEN 'insert' WHEN 'w' THEN 'update' ELSE 'delete' END,
  'permissive',polpermissive,'roles',(SELECT json_agg(CASE WHEN id<>0 THEN pg_get_userbyid(id) END ORDER BY i)
    FROM unnest(polroles) WITH ORDINALITY AS r(id,i)), 'using',pg_get_expr(polqual,polrelid),
  'check',pg_get_expr(polwithcheck,polrelid)) ORDER BY polname),'[]') FROM pg_policy WHERE polrelid='public.items'::regclass"""


def normalized(psql,expr):
    if expr is None: return None
    return native(psql, "BEGIN; CREATE POLICY normalization_probe ON public.items USING ("+expr+
        "); SELECT pg_get_expr(polqual,polrelid) FROM pg_policy WHERE polname='normalization_probe'; ROLLBACK")


# These are the two definitions in the source exercise, including every table column.
TYPE_SQL = "CREATE TYPE priv_testtype1 AS (a int, b text);"
TABLE_SQL = "CREATE TABLE test9a (a int, b int);"
COMPOSITES = """SELECT coalesce(json_agg(json_build_object(
  'schema', n.nspname, 'name', t.typname, 'visible', pg_type_is_visible(t.oid),
  'schemaUsage', has_schema_privilege(n.oid,'USAGE'), 'fields',
  (SELECT json_agg(json_build_object('name', a.attname, 'kind', at.typname) ORDER BY a.attnum)
     FROM pg_attribute a JOIN pg_type at ON at.oid=a.atttypid
     WHERE a.attrelid=t.typrelid AND a.attnum>0 AND NOT a.attisdropped
       AND at.typnamespace='pg_catalog'::regnamespace AND a.atttypmod=-1
       AND (at.typname='int4' AND a.attcollation=0 OR at.typname='text'
            AND a.attcollation='"default"'::regcollation))) ORDER BY n.nspname),'[]')
  FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace JOIN pg_class c ON t.typrelid=c.oid
  WHERE t.typname='priv_testtype1' AND c.relkind='c'"""


def exercise_composites(args, rows):
    source = next(r for r in rows if r["grammar_family"] == "CreatePolicyStmt" and
                  r["sql"].startswith("CREATE POLICY priv_testpolicy1a "))
    policy = source["sql"]
    assert policy == source["raw_sql"] and source["transformations"] == []
    upstream = (ROOT / "fixtures/statement_families/sources/postgres" / source["source_file"]).read_text()
    assert all(sql in upstream for sql in [TYPE_SQL, TABLE_SQL, policy])
    table = dict(TABLE, name="test9a", columns=[{"name": n, "type": "int"} for n in ("a", "b")])
    target = dict(OBJ, name="test9a")
    state = dict(STATE, roles=["sqlean_test"], objects=[{"id": target, "owner": "sqlean_test", "columns": ["a", "b"]}])
    base = {"tables": [table], "privilegeState": state, "policyState": []}
    # A missing type registry, an inaccessible or shadowed type, and any unopened
    # record syntax stay outside this certificate even when PostgreSQL accepts them.
    cases = [
        (policy, "valid", None),
        ("CREATE POLICY ints ON test9a USING (a < ('(7,x)'::public.priv_testtype1).a)", "valid", None),
        ("CREATE POLICY txt ON test9a USING (('(,)'::priv_testtype1).b IS NULL)", "valid", None),
        ("CREATE POLICY ints ON test9a USING (('(1,x)'::priv_testtype1).a = ('(01,)'::priv_testtype1).a)", "valid", None),
        ("CREATE POLICY bounds ON test9a USING (('(-2147483648,x)'::priv_testtype1).a < 0)", "valid", None),
        ("CREATE POLICY malformed ON test9a USING (('(broken,ok)'::priv_testtype1).b IS NULL)", "unsupported", "22P02"),
        ("CREATE POLICY arity ON test9a USING (('(1)'::priv_testtype1).a > 0)", "unsupported", "22P02"),
        ("CREATE POLICY bounds ON test9a USING (('(2147483648,x)'::priv_testtype1).a > 0)", "unsupported", "22003"),
        ("CREATE POLICY absent ON test9a USING (('(1,x)'::priv_testtype1).missing IS NULL)", "unsupported", "42703"),
        ("""CREATE POLICY quoted ON test9a USING (('(1,"a,b")'::priv_testtype1).b IS NULL)""", "unsupported", None),
    ]
    with connection(args) as psql, TemporaryDirectory() as temp:
        path = Path(temp) / "schema.json"
        native(psql, TYPE_SQL + TABLE_SQL)
        for prefix, commands in [("", cases), ("SET search_path=shadow,public; ", [
            (policy, "unsupported", "42883"),
            (policy.replace("::priv_testtype1", "::public.priv_testtype1"), "valid", None)])]:
            if prefix:
                native(psql, "CREATE SCHEMA shadow; CREATE TYPE shadow.priv_testtype1 AS (a text,b int)")
            metadata = json.loads(native(psql, prefix + COMPOSITES))
            assert all(len(entry["fields"]) == 2 for entry in metadata), metadata
            assert sum(entry["visible"] for entry in metadata) == 1, metadata
            path.write_text(json.dumps(dict(base, compositeTypes=metadata)))
            for sql, status, code in commands:
                for query in [sql, canonical(sql)]:
                    result = invoke(["--assurance", "contract", "--schema", str(path)], stdin=query)
                    report = json.loads(result.stdout)
                    assert (result.returncode, report["profile"], report["status"]) == (EXIT_CODES[status], PROFILE, status), (query, report)
                    actual = native(psql, prefix + "BEGIN; " + query.rstrip(";") +
                                    "; SELECT pg_get_expr(polqual,polrelid) FROM pg_policy WHERE polrelid='public.test9a'::regclass; ROLLBACK", code)
                    if status == "valid":
                        [entry] = report["outputPolicyState"]
                        stored = native(psql, prefix + "BEGIN; CREATE POLICY predicted ON public.test9a USING (" + entry["using"] +
                                        "); SELECT pg_get_expr(polqual,polrelid) FROM pg_policy WHERE polname='predicted'; ROLLBACK")
                        assert stored == actual and actual, (query, stored, actual)
        path.write_text(json.dumps(base))
        result = invoke(["--assurance", "contract", "--schema", str(path)], stdin=policy)
        assert json.loads(result.stdout)["status"] == "unsupported", policy
    return 2 * (len(cases) + 2) + 1


def original_remainders(args, rows):
    cases = [r for r in rows if r["grammar_family"] in {"CreatePolicyStmt", "AlterPolicyStmt"}
             and re.search(r"\w+\s+%\s+\d", r["sql"])]
    assert len(cases) == 14
    with connection(args) as psql, TemporaryDirectory() as temp:
        path = Path(temp) / "schema.json"
        installed = set()
        for case in cases:
            sql = case["sql"]
            assert sql == case["raw_sql"] and not case["transformations"]
            relation = re.search(r"\bON (\w+)\b", sql).group(1)
            upstream = (ROOT / "fixtures/statement_families/sources/postgres" / case["source_file"]).read_text()
            prior = upstream[:upstream.index(sql)]
            if relation not in installed:
                [*_, ddl] = re.findall(r"CREATE TABLE " + relation + r"\s*\([^;]+?\);", prior)
                native(psql, ddl)
                installed.add(relation)
            before_sql = None
            if sql.startswith("ALTER"):
                native(psql, "CREATE TABLE s1 (a int, b text);")
                before_sql = re.findall(r"CREATE POLICY p2 ON s2 USING [^;]+;", prior)[-1]
            duplicate = case["line"] == 1283 and relation == "y1"
            if duplicate:
                before_sql = re.findall(r"CREATE POLICY p1 ON y1 FOR ALL [^;]+;", prior)[-1]
            if before_sql:
                native(psql, before_sql)
            metadata_sql = META.replace("'items'", "'" + relation + "'").replace("'public.items'", "'public." + relation + "'")
            cols = json.loads(native(psql, "SELECT json_agg(json_build_object('name',attname,'type',format_type(atttypid,atttypmod),"
                        "'nullable',NOT attnotnull) ORDER BY attnum) FROM pg_attribute WHERE attnum>0 AND NOT attisdropped AND attrelid='"
                        + relation + "'::regclass"))
            target = dict(OBJ, name=relation)
            state = dict(STATE, roles=["sqlean_test"], objects=[{"id": target, "owner": "sqlean_test", "columns": [c["name"] for c in cols]}])
            before = json.loads(native(psql, metadata_sql))
            path.write_text(json.dumps({"tables": [dict(TABLE, name=relation, columns=cols)], "privilegeState": state, "policyState": before}))
            for text in (sql, canonical(sql)):
                result = invoke(["--assurance", "contract", "--schema", str(path)], stdin=text)
                report = json.loads(result.stdout)
                status = "invalid" if duplicate else "valid"
                assert (result.returncode, report["status"]) == (EXIT_CODES[status], status), (case["id"], report)
                actual = native(psql, "BEGIN; " + text.rstrip(";") + "; " + metadata_sql + "; ROLLBACK", "42710" if duplicate else None)
                if not duplicate:
                    [row] = json.loads(actual)
                    [pred] = report["outputPolicyState"]
                    for field in ("table", "command", "name", "permissive", "roles", "check"):
                        assert row[field] == pred[field], (case["id"], row, pred)
                    expr = native(psql, "BEGIN; CREATE POLICY verify_remainder ON " + relation + " USING (" + pred["using"] +
                                  "); SELECT pg_get_expr(polqual,polrelid) FROM pg_policy WHERE polname='verify_remainder'; ROLLBACK")
                    assert expr == row["using"], (case["id"], expr, row)
            if before_sql:
                policy = before_sql.split()[2]
                native(psql, "DROP POLICY " + policy + " ON " + relation)
    return len(cases)


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--local-bin",required=True);args=ap.parse_args()
    rows=[json.loads(s) for s in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    sources=[r["sql"] for r in rows if r["grammar_family"] in {"CreatePolicyStmt","AlterPolicyStmt"}]
    assert (len(sources),len(set(sources))) == (64,64)
    accepted=0
    for sql in sources:
        p=invoke(["--postgres"],stdin=sql)
        if p.returncode:
            raise AssertionError((sql, p.stderr))
        rendered=p.stdout.strip()
        assert canonical(rendered)==rendered,sql
        accepted+=1
    for render in (False,True):
        with connection(args) as psql, TemporaryDirectory() as d:
            native(psql,"CREATE ROLE reader; CREATE TABLE public.items(k int,v text); ALTER TABLE public.items ENABLE ROW LEVEL SECURITY; GRANT SELECT ON items TO reader; INSERT INTO items VALUES(1,'one'),(2,'two'),(3,'three')")
            path=Path(d)/"schema.json"
            for i,(sql,status,code) in enumerate(CASES):
                before=json.loads(native(psql,META))
                path.write_text(json.dumps({"tables":[TABLE],"privilegeState":STATE,"policyState":before}))
                text=canonical(sql) if render else sql
                p=invoke(["--assurance","contract","--schema",str(path)],stdin=text)
                report=json.loads(p.stdout)
                assert (p.returncode,report["status"],report["profile"])==(EXIT_CODES[status],status,PROFILE),(sql,status,report)
                native(psql,text,code)
                if status=="valid":
                    predicted=sorted(report["outputPolicyState"],key=lambda r:r["name"])
                    for r in predicted:
                        for key in ["using","check"]: r[key]=normalized(psql,r[key])
                    actual=json.loads(native(psql,META))
                    assert actual==predicted,(sql,predicted,actual)
                else: assert before==json.loads(native(psql,META)),sql
                if i in (0,1):
                    assert native(psql,"SET ROLE reader; SELECT array_agg(k ORDER BY k) FROM items")==("{2,3}" if i==0 else "{3}")
    assert accepted == 64
    composites = exercise_composites(args, rows)
    remainders = original_remainders(args, rows)
    print(f"PASS: {accepted}/{len(sources)} upstream policy sources round-trip, {2*len(CASES)} native catalog and SQLSTATE comparisons, {composites} composite predicate controls, {remainders} original remainder policies in both spellings")


if __name__=="__main__": main()
