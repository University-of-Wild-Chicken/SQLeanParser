#!/usr/bin/env python3
"""Compare generate_series FROM descriptors, PL binding and cursor results against stock PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


TIES = [
    "SELECT * FROM generate_series(1::smallint,2::smallint)",
    "SELECT * FROM generate_series(NULL::smallint,2::smallint,1::smallint)",
    "SELECT * FROM pg_catalog.generate_series(2::smallint,3::smallint) AS g(x)",
]
CANDIDATES = """
SELECT p.pronargs,p.proargtypes::text,p.prorettype,t.typispreferred
FROM pg_proc p JOIN pg_type t ON t.oid=p.prorettype
JOIN pg_cast c ON c.castsource='smallint'::regtype AND c.casttarget=t.oid AND c.castcontext='i'
WHERE p.pronamespace='pg_catalog'::regnamespace AND p.proname='generate_series'
ORDER BY p.pronargs,p.prorettype
"""


def tied_series(pg, folder):
    # The two- and three-argument numeric overloads tie under the complete registry.
    candidates = native(pg, CANDIDATES).splitlines()
    assert candidates == [f"{n}|{' '.join([oid] * n)}|{oid}|f"
                          for n in (2,3) for oid in ("20","23","1700")], candidates
    def write(path, definitions):
        path.write_text(json.dumps({"tables":[], "routineRegistry":{
            "searchPath":["public"], "definitions":definitions}}))
        return path
    clear = write(folder/"stock.json", [])
    competing = write(folder/"competing.json", [
        "CREATE FUNCTION public.generate_series(smallint,smallint) RETURNS integer LANGUAGE SQL AS 'SELECT 1'"
    ])
    for query in TIES:
        for sql in (query, canonical(query)):
            native(pg, sql, "42725")
            answer = report(clear, sql, "invalid", "postgresql.42725")
            assert answer["profile"] == "sqlean-pg16-supplied-series-v0.1" and answer["externalConditions"]
            assert answer["refutation"] == "supplied-series-overload"
            checked = invoke(["--assurance","checked","--schema",str(clear)], stdin=sql)
            data = json.loads(checked.stdout)
            assert checked.returncode == EXIT_CODES["rejected"] and data["status"] == "rejected", data
            assert data["diagnostic"] == answer["diagnostic"] and data["profile"] == answer["profile"], data
            if query == TIES[0]:
                report(competing, sql, "unsupported", "generate_series_overload")
    for sql in ("SELECT * FROM generate_series(1::smallint,3)",
                "SELECT * FROM generate_series(2::smallint,3::bigint,1::smallint)"):
        for form in (sql, canonical(sql)):
            answer = report(clear, form)
            assert answer["outputColumns"][0]["type"] == ("bigint" if "bigint" in sql else "int32"), answer


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    src = {i: sql for i, _, sql in statements(SOURCE.read_text())}
    with connection(args) as pg, tempfile.TemporaryDirectory() as tmp:
        schema = Path(tmp) / "schema.json"
        schema.write_text('{"tables":[]}')
        version = int(native(pg, "SHOW server_version_num"))
        assert version == 160015
        tied_series(pg, Path(tmp))
        signatures = native(pg, "SELECT oid,pronargs,prorettype::regtype,proisstrict FROM pg_proc WHERE "
                                "oid BETWEEN 1066 AND 1069 AND proname='generate_series' ORDER BY oid")
        assert signatures.splitlines() == ["1066|3|integer|t", "1067|2|integer|t", "1068|3|bigint|t", "1069|2|bigint|t"]
        rows = [
            ("SELECT * FROM generate_series(1::numeric(3,1),2::numeric,0.5)", [("generate_series","numeric")], "1.0\n1.5\n2.0"),
            ("SELECT * FROM generate_series(timestamp '2026-01-01',timestamp '2026-01-02',interval '1 day')",
             [("generate_series","timestamp")],"2026-01-01 00:00:00\n2026-01-02 00:00:00"),
            ("SELECT * FROM generate_series(timestamptz '2026-01-01 UTC',timestamptz '2026-01-02 UTC',interval '1 day','UTC')",
             [("generate_series","timestamp with time zone")],"2026-01-01 00:00:00+00\n2026-01-02 00:00:00+00"),
            ("SELECT * FROM generate_series(2,4)", [("generate_series", "int32")], "2\n3\n4"),
            ("SELECT g.g FROM generate_series(2,2) AS g", [("g","int32")], "2"),
            ("SELECT * FROM LATERAL pg_catalog.generate_series(5::bigint,1,-2) WITH ORDINALITY AS g(v,n)",
             [("v","bigint"),("n","bigint")], "5|1\n3|2\n1|3"),
            ("SELECT * FROM generate_series(1,1) WITH ORDINALITY g", [("g","int32"),("ordinality","bigint")], "1|1"),
            ("SELECT v FROM generate_series(NULL::integer,10) AS g(v)", [("v","int32")], ""),
            ("SELECT v FROM generate_series(8,2) AS g(v)", [("v","int32")], ""),
            ("SELECT a.x+b.y AS s FROM generate_series(1,2) a(x) CROSS JOIN generate_series(3,3) b(y) ORDER BY s",
             [("s","int32")], "4\n5"),
            ("SELECT b.v FROM (VALUES (2)) a(n) CROSS JOIN LATERAL generate_series(1,a.n) b(v)",
             [("v","int32")], "1\n2"),
            ("WITH s AS (SELECT * FROM generate_series(1,2) g) SELECT * FROM s", [("g","int32")], "1\n2"),
            ("SELECT g FROM generate_series(1,1) g FOR UPDATE", [("g","int32")], "1"),
        ]
        for sql, descriptor, expected in rows:
            for spelling in (sql, canonical(sql)):
                doc = report(schema, spelling)
                assert [(c["name"],c["type"]) for c in doc["outputColumns"]] == descriptor and all(
                    not c["nullable"] for c in doc["outputColumns"]) and doc["outputCollations"] == [None]*len(descriptor), doc
                assert native(pg,"SET TIME ZONE 'UTC';"+spelling) == expected, spelling
                if "FOR UPDATE" not in sql:
                    native_desc = native(pg, "BEGIN;CREATE TEMP VIEW descriptor AS " + spelling + ";"
                                         "SELECT attname,atttypid::regtype,attcollation FROM pg_attribute "
                                         "WHERE attrelid='descriptor'::regclass AND attnum>0 ORDER BY attnum;ROLLBACK")
                    assert native_desc.splitlines() == [f"{n}|{ {'int32':'integer','timestamp':'timestamp without time zone','timestamptz':'timestamp with time zone'}.get(t,t)}|0" for n,t in descriptor], (sql,native_desc)

        for sql, expected in [
            ("SELECT generate_series(1,3)", "1\n2\n3"),
            ("SELECT generate_series(2::bigint,3),generate_series(4,4)", "2|4\n3|"),
        ]:
            for form in (sql,canonical(sql)):
                answer = report(schema,form)
                assert all(c["nullable"] for c in answer["outputColumns"])
                assert native(pg,form) == expected
        set_void = "CREATE FUNCTION f(a int) RETURNS SETOF void LANGUAGE SQL AS 'SELECT generate_series(1,a)' STABLE"
        for form in (set_void,canonical(set_void)):
            report(schema,form)
            # A final SELECT of non-void values is discarded for a SETOF void function.
            assert native(pg,"BEGIN;"+form+";SELECT count(*) FROM f(3);ROLLBACK") == "0"

        unnest = "SELECT * FROM unnest(ARRAY[2,3]) AS g(x)"
        for form in (unnest,canonical(unnest)):
            answer = report(schema,form)
            assert [(c["name"],c["type"],c["nullable"]) for c in answer["outputColumns"]] == [
                ("x","int32",True)], answer
            assert native(pg,form) == "2\n3"

        for sql,status,reason,state in [
            ("SELECT * FROM generate_series(1,2) g(a,b)", "invalid", "postgresql.42P10", "42P10"),
            ("SELECT * FROM generate_series(1,2) g FOR SHARE OF g", "invalid", "postgresql.0A000", "0A000"),
            ("SELECT * FROM generate_series(1::smallint,2::smallint)", "unsupported", "generate_series_overload", "42725"),

            ("SELECT * FROM generate_series(1,1,0)", "valid", None, "22023"),
        ]:
            for spelling in (sql,canonical(sql)):
                report(schema,spelling,status,reason)
                native(pg,spelling,state)

        typed = "SELECT * FROM pg_catalog.generate_series($1,$2) WITH ORDINALITY AS g(v,n)"
        d = invoke(["--assurance","contract","--param-types","int,bigint"],stdin=typed)
        assert d.returncode == EXIT_CODES["valid"] and json.loads(d.stdout)["outputColumns"][0]["type"]=="bigint", d.stdout
        for source, params in [(rows[0][0], []), (typed, ["--param-types", "int,bigint"])]:
            checked = invoke(["--assurance", "checked", *params], stdin=source)
            assert checked.returncode == 0 and json.loads(checked.stdout)["status"] == "checked", checked.stdout
        assert native(pg,"PREPARE gs(int,bigint) AS "+typed+";EXECUTE gs(1,2)")=="1|1\n2|2"

        for i, call, expected in [
            (525, None, ""), (527, None, ""),
            (553,"SELECT array_agg(x) FROM sc_test() x","{3,6,9}"),
            (555,"SELECT array_agg(x) FROM sc_test() x","{10}"),
            (561,"SELECT count(*) FROM ret_query1()", "13"),
            (569,"SELECT exc_using(2)", ""),
        ]:
            for spelling in (src[i],canonical(src[i])):
                report(schema, spelling)
                actual = native(pg,"BEGIN;"+spelling+";"+((call+";") if call else "")+"ROLLBACK")
                assert actual == expected,(i,actual,expected)
        lexical = function("n integer","SETOF integer","DECLARE c CURSOR(lo int,hi int) FOR SELECT g.v FROM "
                           "generate_series(c.lo,hi) g(v); BEGIN FOR r IN c(1,n) LOOP RETURN NEXT r.v; END LOOP; END")
        for spelling in (lexical,canonical(lexical)):
            report(schema,spelling)
            assert native(pg,"BEGIN;"+spelling+";SELECT array_agg(i) FROM f(3) i;ROLLBACK") == "{1,2,3}"
        clash = function("v integer","SETOF integer","BEGIN RETURN QUERY SELECT v FROM generate_series(1,v) g(v); END")
        for spelling in (clash,canonical(clash)):
            report(schema,spelling,"invalid","postgresql.42702")
            native(pg,"BEGIN;"+spelling+";SELECT * FROM f(2)","42702")
        notices = (["5 from c","6 from c","7 from c","9 from c","10 from c"]
                   + [f"{i} from c2" for i in range(41,44)] + ["after loop, c2 = c2"]
                   + [f"{i} from special_name" for i in range(41,44)] + ["after loop, c2 = special_name"]
                   + ["41","42","43","after loop, c2 = <NULL>"])
        for spelling in (src[572],canonical(src[572])):
            report(schema,spelling)
            proc = subprocess.run([*pg,"-XAtq","-v","ON_ERROR_STOP=1"],
                                  input="BEGIN;"+spelling+";SELECT forc01();ROLLBACK",text=True,capture_output=True,timeout=20)
            assert proc.returncode == 0 and [s.removeprefix("NOTICE:  ") for s in proc.stderr.splitlines()] == notices, proc.stderr
        retarget = function("","integer","DECLARE c CURSOR FOR SELECT 3; v int; BEGIN "
                            "c := 'external'; FETCH c INTO v; RETURN v; END")
        for spelling in (retarget,canonical(retarget)):
            report(schema,spelling,"unsupported","plpgsql_bound_portal_alias")
            assert native(pg,"BEGIN;"+spelling+";DECLARE external CURSOR FOR SELECT 40;SELECT f();ROLLBACK") == "40"
        print(f"Passed {len(rows)} range-function descriptors and row results, mixed parameters, "
              f"three ambiguity pairs with explicit registries, seven diagnostic controls, seven upstream PL definitions, bound names, and lexical cursor/ambiguity pairs on PostgreSQL {version}.")


if __name__ == "__main__":
    main()
