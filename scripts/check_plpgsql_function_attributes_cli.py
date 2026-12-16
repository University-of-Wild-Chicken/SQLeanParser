#!/usr/bin/env python3
"""Compare typed CREATE FUNCTION option semantics with PostgreSQL 16 pg_proc and invocation."""
import argparse
import json
from pathlib import Path
import tempfile

from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def catalog_read(signature):
    return ("SELECT provolatile,proisstrict FROM pg_proc WHERE oid="
            f"'{signature}'::regprocedure")


def check_pair(pg, path, original, signature, volatility, strict, call, result):
    for ddl in (original, canonical(original)):
        doc = report(path, ddl)
        assert (doc["functionVolatility"], doc["strictOnNullInput"]) == (volatility, strict), doc
        observed = native(pg, "BEGIN;" + ddl + ";" + catalog_read(signature) + ";" + call + ";ROLLBACK")
        assert observed.splitlines() == [f"{volatility[0]}|{'t' if strict else 'f'}", result], (ddl, observed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    src = {i: source for i, _, source in statements(SOURCE.read_text())}
    with connection(args) as pg, tempfile.TemporaryDirectory() as work:
        assert int(native(pg, "SHOW server_version_num")) // 10000 == 16
        schema = Path(work) / "catalog.json"
        schema.write_text(json.dumps({"tables": [{"schema":"public","name":"users","exposeUnqualified":True,
            "columns":[{"name":"id","type":"int","nullable":False},{"name":"login","type":"text","nullable":True}]}]}))
        native(pg, "CREATE TABLE users(id int NOT NULL,login text); INSERT INTO users VALUES(9,'a')")
        cases = [
            (370, "sp_id_user(text)", "stable", False, "SELECT sp_id_user('a'),sp_id_user(NULL)", "9|0"),
            (680, "pleast(numeric)", "immutable", True, "SELECT pleast(3.25),pleast(NULL::numeric) IS NULL", "3.25|t"),
            (684, "tftest(int)", "immutable", True,
             "SELECT array_agg(b ORDER BY b),(SELECT count(*) FROM tftest(NULL)) FROM tftest(2)", "{3,4,5,6,7}|0"),
            (686, "tftest(int)", "immutable", True,
             "SELECT array_agg(b ORDER BY b),(SELECT count(*) FROM tftest(NULL)) FROM tftest(2)", "{3,21}|0"),
            (822, "returns_rw_array(int)", "stable", False, "SELECT returns_rw_array(3),returns_rw_array(NULL)", "{3,3}|{NULL,NULL}"),
            (823, "consumes_rw_array(int[])", "stable", False,
             "SELECT consumes_rw_array(ARRAY[8]),consumes_rw_array(NULL) IS NULL", "8|t"),
            (860, "plpgsql_domain_check(int)", "immutable", False,
             "SELECT plpgsql_domain_check(1),plpgsql_domain_check(0),plpgsql_domain_check(NULL) IS NULL", "t|f|t"),
            (864, "plpgsql_arr_domain_check(int[])", "immutable", False,
             "SELECT plpgsql_arr_domain_check(ARRAY[2]),plpgsql_arr_domain_check(NULL) IS NULL", "t|t")]
        for i, sig, volatility, strict, call, result in cases:
            check_pair(pg, schema, src[i], sig, volatility, strict, call, result)
        for ddl, sig, volatility, strict, call, result in [
            ("CREATE FUNCTION f(int) RETURNS int IMMUTABLE RETURNS NULL ON NULL INPUT LANGUAGE 'sql' RETURN 23",
             "f(int)", "immutable", True, "SELECT f(NULL) IS NULL,f(4)", "t|23"),
            ("CREATE FUNCTION f(int) RETURNS int AS $$SELECT 23$$ STABLE LANGUAGE sql CALLED ON NULL INPUT",
             "f(int)", "stable", False, "SELECT f(NULL)", "23"),
            ("CREATE FUNCTION f(OUT x int) RETURNS NULL ON NULL INPUT AS $$BEGIN x:=9; END$$ LANGUAGE 'plpgsql'",
             "f()", "volatile", True, "SELECT f()", "9"),
            ("CREATE FUNCTION f(int) RETURNS int STRICT VOLATILE LANGUAGE sql BEGIN ATOMIC RETURN 7; END",
             "f(int)", "volatile", True, "SELECT f(NULL) IS NULL,f(9)", "t|7")]:
            check_pair(pg, schema, ddl, sig, volatility, strict, call, result)

        for ddl, code in [
            ("CREATE FUNCTION f() RETURNS int STABLE VOLATILE RETURN 1", "42601"),
            ("CREATE FUNCTION f() RETURNS int STRICT RETURNS NULL ON NULL INPUT RETURN 1", "42601"),
            ("CREATE FUNCTION f() RETURNS int STRICT CALLED ON NULL INPUT RETURN 1", "42601"),
            ("CREATE PROCEDURE f() LANGUAGE sql STRICT BEGIN ATOMIC END", "42P13"),
            ("CREATE PROCEDURE f() LANGUAGE sql IMMUTABLE BEGIN ATOMIC END", "42P13")]:
            for spelling in (ddl, canonical(ddl)):
                report(schema, spelling, "invalid", "postgresql."+code)
                native(pg, spelling, code)

        for query, result in [
            ("WITH c AS (SELECT id FROM users) SELECT id FROM c", "9"),
            ("SELECT c.id FROM (SELECT id FROM users) c", "9"),
            ("SELECT (SELECT id FROM users)", "9"),
            ("SELECT id FROM users UNION SELECT 9", "9"),
            ("SELECT 1 FOR UPDATE", "1"),
        ]:
            sql = "CREATE FUNCTION readonly_body() RETURNS int STABLE LANGUAGE sql AS $$" + query + "$$"
            for form in (sql, canonical(sql)):
                report(schema, form)
                assert native(pg, "BEGIN;" + form + ";SELECT readonly_body();ROLLBACK") == result
        for query in ["SELECT (SELECT id FROM users FOR SHARE)",
                      "WITH c AS (SELECT id FROM users FOR UPDATE) SELECT id FROM c"]:
            sql = "CREATE FUNCTION locked_body() RETURNS int STABLE LANGUAGE sql AS $$" + query + "$$"
            for form in (sql, canonical(sql)):
                report(schema, form, "invalid", "postgresql.0A000")
                native(pg, "BEGIN;" + form + ";SELECT locked_body()", "0A000")
        for tail in ["AS $$BEGIN INSERT INTO users VALUES(1,'x'); RETURN 4; END$$ LANGUAGE plpgsql",
                     "LANGUAGE sql AS $$INSERT INTO users VALUES(1,'x'); SELECT 4$$",
                     "LANGUAGE sql BEGIN ATOMIC INSERT INTO users VALUES(1,'x'); RETURN 4; END",
                     "LANGUAGE sql AS $$SELECT id FROM users FOR UPDATE$$"]:
            ddl = "CREATE FUNCTION nonvol(int) RETURNS int STABLE STRICT " + tail
            for spelling in (ddl, canonical(ddl)):
                conditional = report(schema, spelling, "unsupported", "nonvolatile_function_body")
                assert conditional["strictCallOutcomes"] == {"anyNull":"returns-null", "allPresent":"postgresql.0A000"}, conditional
                assert native(pg, "BEGIN;"+spelling+";SELECT nonvol(NULL) IS NULL;ROLLBACK") == "t"
                native(pg, "BEGIN;"+spelling+";SELECT nonvol(3)", "0A000")

        declared = "CREATE FUNCTION public.f(int) RETURNS int IMMUTABLE STRICT RETURN 3"
        replaced = "CREATE OR REPLACE FUNCTION public.f(int) RETURNS int RETURN 4"
        schema.write_text(json.dumps({"tables": [], "routineRegistry": {"searchPath":["public"],"definitions":[declared]},
            "routineCreation": {"currentSchema":"public", "namespaces":["public"], "writableSchemas":["public"], "mayReplaceAll":True}}))
        doc = report(schema, replaced)
        assert doc["routineReplaced"] and len(doc["outputRoutineRegistry"]["definitions"]) == 1, doc
        result = doc["outputRoutineRegistry"]["definitions"][0]
        sql = ("BEGIN;" + declared + "; CREATE TEMP TABLE saved AS SELECT 'public.f(int)'::regprocedure::oid AS id;"
               + result + ";" + catalog_read("public.f(int)") +
               ";SELECT id='public.f(int)'::regprocedure::oid,f(NULL) FROM saved;ROLLBACK")
        assert native(pg,sql) == "v|f\nt|4"
    print("Function options passed on eight upstream bodies, four option spellings, five definition errors, four deferred errors and replacement")


if __name__ == "__main__":
    main()
