#!/usr/bin/env python3
"""Bind the PL/pgSQL collation helper to supplied SELECT commands.

The SQL and its path are parameters. Only the pinned helper definitions
and fixed commands below are used in the private PG16.15 transaction.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_collation_boundaries_cli import SETUP
from check_initial_definitions_cli import fingerprint, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


INPUTS = [
    ("SELECT 3 AS a", "pg_catalog"),
    ("SELECT 3 AS i, 'abc'::text COLLATE \"C\" AS val", "pg_catalog, public"),
    ("SELECT true AS done, 'abc'::text COLLATE \"POSIX\" AS s", "public, pg_catalog"),
    ("SELECT 'x'::text AS t, 12345678901::bigint AS n", "pg_catalog"),
]
FAILURES = [("SELECT 1 AS a, 2 AS a", "00000", "42701"),
            ("SELECT 1 AS a FROM missing", "42P01", None),
            ("SELECT 0 AS a, 3 AS b, 1 AS a", "00000", "42701"),
            ("SELECT badcol FROM public.missing", "42P01", None)]
PAIRS = "1117a35d1a1e7fb0fccc4aafd664d81cae80cfc1bd54a3fee1a6bc6fa719e28c"


def review(binary):
    original = "CREATE FUNCTION " + SETUP.split("CREATE FUNCTION ", 1)[1].strip().removesuffix(";")
    renamed = (original.replace("collation_boundary", "other_plan").replace("columns", "cols_temp")
               .replace("'cols_temp'", "'columns'").replace("state TEXT", "trapped TEXT")
               .replace(" state=RETURNED", " trapped=RETURNED").replace("THEN state ELSE", "THEN trapped ELSE"))
    pairs = [("routine", q, typed(binary, q)[1]) for q in (original, renamed)]
    require(fingerprint(pairs) == PAIRS, "helper source or rendering drift")
    return pairs


def environment(path, sql, search):
    path.write_text(json.dumps({"tables": [], "plpgsqlInitialCatalog": True,
                                "plpgsqlCommandText": sql, "plpgsqlCommandSecondArgument": search}))


def from_vector(binary, path, text, tier):
    env = json.loads(path.read_text())
    args = [env.pop("plpgsqlCommandText"), env.pop("plpgsqlCommandSecondArgument")]
    path.write_text(json.dumps({**env, "routineInvocationArguments": args}))
    return assurance(binary, text, tier, path)


def normalized(data):
    require(data["prepare"] == data["view"] == "00000", data)
    fields = []
    for i, item in enumerate(data["columns"], 1):
        coll = item["collation"]
        if coll:
            require(coll["schema"] == "pg_catalog" and coll["encoding"] is None, coll)
        fields.append(dict(attnum=i, name=item["name"], type=item["type"], collation=coll and coll["name"]))
    return fields


def native(conn, prefix, text):
    require(prefix in ("collation_boundary", "other_plan"), prefix)
    call = "SELECT pg_temp." + prefix + "_analysis(%s,%s)"
    observed = []
    with conn.transaction(force_rollback=True):
        conn.execute(text)
        for sql, search in INPUTS:
            data, = conn.execute(call, (sql, search)).fetchone()
            observed.append(normalized(data))
        for sql, prep, view in FAILURES:
            result, = conn.execute(call, (sql, "pg_catalog")).fetchone()
            require(result == {"prepare": prep, "view": view, "columns": None}, result)
        require(conn.execute("""
            SELECT NOT EXISTS (SELECT FROM pg_prepared_statements WHERE name = %s)
                AND to_regclass(%s) IS NULL
        """, (prefix, "pg_temp." + prefix + "_view")).fetchone() == (True,), "leaked helper resources")
    return observed


def check(binary, path, text, prefix, rows):
    outer, _ = typed(binary, text)
    body = outer["bodyAssurance"]
    contract = body["staticContract"]
    invocation = body["invocationAssurance"]
    require(outer["status"] == body["status"] == "valid"
            and body["routineEntry"]["rule"] == "dynamic-view-inspection"
            and body["priorDiagnostic"]["code"] == "function_signature"
            and invocation["status"] == "unsupported" and invocation["staticContract"] == contract
            and invocation["diagnostic"]["code"] == "plpgsql_dynamic_sql" and contract["kind"] == "dynamic"
            and contract["stage"] == "temporary-view-description" and contract["conditions"]
            and contract["obligations"] and contract["preparedName"] == prefix, body)
    for (sql, search), expected in zip(INPUTS, rows, strict=True):
        for tier, status in (("contract", "valid"), ("checked", "checked")):
            environment(path, sql, search)
            r = assurance(binary, text, tier, path)
            require(from_vector(binary, path, text, tier) == r, (sql, tier, r))
            require(r["status"] == status and r["dynamicCommandBinding"] == "collation-inspection"
                    and r["externalConditions"] and r["preparedName"] == prefix
                    and r["temporaryViewName"] == prefix + "_view" and r["viewAttributes"] == expected,
                    (sql, expected, r))
    for sql, prep, view in FAILURES:
        for tier, status in (("contract", "valid"), ("checked", "checked")):
            environment(path, sql, "pg_catalog")
            r = assurance(binary, text, tier, path)
            require(from_vector(binary, path, text, tier) == r, (sql, tier, r))
            require(r["status"] == status and r["dynamicCommandBinding"] == "collation-inspection"
                    and r["externalConditions"] and r["preparedName"] == prefix
                    and r["temporaryViewName"] == prefix + "_view" and "viewAttributes" not in r
                    and r["caughtCommand"] == {"prepare": prep, "view": view, "columns": None}, (sql, r))
    for sql, search in [
            ("SELECT 3 AS a", "other_schema"), ("SELECT 1; SELECT 2", "pg_catalog")]:
        environment(path, sql, search)
        r = assurance(binary, text, "contract", path)
        require(r["status"] == "unsupported" and "dynamicCommandBinding" not in r, r)
    return contract


def main():
    import psycopg
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    args = p.parse_args()
    pairs = review(args.binary)
    with TemporaryDirectory() as tmp, connection(args) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
        require(conn.info.server_version == 160015, conn.info.server_version)
        path = Path(tmp) / "input.json"
        for prefix, (_, q, r) in zip(("collation_boundary", "other_plan"), pairs, strict=True):
            results = [native(conn, prefix, t) for t in (q, r)]
            require(results[0] == results[1], prefix)
            a, b = [check(args.binary, path, t, prefix, results[0]) for t in (q, r)]
            require(a == b, (a, b))
        original = pairs[0][1]
        for left, right in [("ORDER BY a.attnum", "ORDER BY a.attname"),
                            ("a.attnum>0", "a.attnum>1"), ("LEFT JOIN", "INNER JOIN"),
                            ("RETURNED_SQLSTATE", "MESSAGE_TEXT"),
                            ("CREATE TEMP VIEW ", "CREATE VIEW "),
                            ("'search_path',path,true", "'search_path',path,false"),
                            ("DEALLOCATE collation_boundary;", "DEALLOCATE missing;")]:
            require(left in original, left)
            mutated = original.replace(left, right, 1)
            result, _ = typed(args.binary, mutated)
            require("staticContract" not in result["bodyAssurance"], (left, result))
    print("2 helper pairs, 32 native command observations and 7 structural exclusions passed")


if __name__ == "__main__":
    main()
