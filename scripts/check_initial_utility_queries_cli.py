#!/usr/bin/env python3
"""Replay PostgreSQL 16.15 query and utility grammar cases in a private cluster."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_expressions_cli import typed
from check_definition_prerequisites_cli import direct
from check_initial_relation_audit_cli import check_tiers, public
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


# Fixed reviewed pairs. Never feed generated SQL, programs or absolute paths
# to the server. PostgreSQL copyto.c rejects relative paths before opening.
CASES = [
    ('00000', 'COPY ( SELECT ) TO STDIN',
     'COPY (SELECT ) TO STDIN;'),
    ('0A000', 'COPY ( MERGE INTO witness_1 USING witness_1 ON DEFAULT WHEN MATCHED THEN DELETE ) TO STDIN',
     'COPY (MERGE INTO "witness_1" USING "witness_1" ON DEFAULT WHEN MATCHED THEN DELETE) TO STDIN;'),
    ('42602', "COPY ( SELECT ) TO 'value_1'",
     "COPY (SELECT ) TO 'value_1';"),
    ('00000', 'COPY ( SELECT ) TO STDIN WITH',
     'COPY (SELECT ) TO STDIN;'),
    ('42601', 'COPY ( SELECT ) TO STDIN ( witness_1 )',
     'COPY (SELECT ) TO STDIN WITH ("witness_1");'),
    ('3F000', 'CREATE TABLE witness_1 OF witness_1 . witness_1',
     'CREATE TABLE "witness_1" OF "witness_1"."witness_1";'),
    ('3F000', 'CREATE TABLE IF NOT EXISTS witness_1 OF witness_1 . witness_1',
     'CREATE TABLE IF NOT EXISTS "witness_1" OF "witness_1"."witness_1";'),
    ('42601', 'CREATE TABLE witness_1 ( CHECK ( DEFAULT ) )',
     'CREATE TABLE "witness_1" (CHECK (DEFAULT));'),
    ('42601', 'CREATE TABLE witness_1 ( CONSTRAINT witness_1 CHECK ( DEFAULT ) )',
     'CREATE TABLE "witness_1" (CONSTRAINT "witness_1" CHECK (DEFAULT));'),
    ('00000', 'EXPLAIN CREATE TABLE witness_1 AS SELECT',
     'EXPLAIN CREATE TABLE "witness_1" AS SELECT  WITH DATA;'),
    ('00000', 'EXPLAIN CREATE MATERIALIZED VIEW witness_1 AS SELECT',
     'EXPLAIN CREATE MATERIALIZED VIEW "witness_1" AS SELECT  WITH DATA;'),
    ('00000', 'EXPLAIN ANALYZE CREATE TABLE witness_1 AS SELECT',
     'EXPLAIN (ANALYZE) CREATE TABLE "witness_1" AS SELECT  WITH DATA;'),
    ('00000', 'EXPLAIN ANALYZE CREATE MATERIALIZED VIEW witness_1 AS SELECT',
     'EXPLAIN (ANALYZE) CREATE MATERIALIZED VIEW "witness_1" AS SELECT  WITH DATA;'),
    ('00000', 'EXPLAIN VERBOSE CREATE TABLE witness_1 AS SELECT',
     'EXPLAIN (VERBOSE) CREATE TABLE "witness_1" AS SELECT  WITH DATA;'),
    ('00000', 'EXPLAIN VERBOSE CREATE MATERIALIZED VIEW witness_1 AS SELECT',
     'EXPLAIN (VERBOSE) CREATE MATERIALIZED VIEW "witness_1" AS SELECT  WITH DATA;'),
    ('00000', 'EXPLAIN CREATE TABLE IF NOT EXISTS witness_1 AS SELECT',
     'EXPLAIN CREATE TABLE IF NOT EXISTS "witness_1" AS SELECT  WITH DATA;'),
    ('00000', 'EXPLAIN CREATE MATERIALIZED VIEW IF NOT EXISTS witness_1 AS SELECT',
     'EXPLAIN CREATE MATERIALIZED VIEW IF NOT EXISTS "witness_1" AS SELECT  WITH DATA;'),
    ('42601', 'SELECT GROUP BY DEFAULT',
     'SELECT  GROUP BY DEFAULT;'),
    ('42601', 'SELECT HAVING DEFAULT',
     'SELECT  HAVING DEFAULT;'),
    ('42601', 'SELECT DISTINCT * GROUP BY DEFAULT',
     'SELECT DISTINCT * GROUP BY DEFAULT;'),
    ('42601', 'SELECT DISTINCT * HAVING DEFAULT',
     'SELECT DISTINCT * HAVING DEFAULT;'),
    ('00000', 'EXPLAIN ( FORMAT JSON ) CREATE TABLE witness_1 AS SELECT',
     'EXPLAIN (FORMAT JSON) CREATE TABLE "witness_1" AS SELECT  WITH DATA;'),
    ('00000', 'EXPLAIN ( FORMAT JSON ) CREATE MATERIALIZED VIEW witness_1 AS SELECT',
     'EXPLAIN (FORMAT JSON) CREATE MATERIALIZED VIEW "witness_1" AS SELECT  WITH DATA;'),
    ('00000', 'COPY (SELECT 7 AS n) TO STDIN',
     'COPY (SELECT 7 AS "n") TO STDIN;'),
    ('42602', "COPY (SELECT 1 AS n) TO 'unused_relative'",
     'COPY (SELECT 1 AS "n") TO \'unused_relative\';'),
    ('42601', 'COPY (SELECT 1) TO STDIN (not_an_option)',
     'COPY (SELECT 1) TO STDIN WITH ("not_an_option");'),
    ('00000', 'EXPLAIN ANALYZE CREATE TABLE public.sample AS SELECT 7 AS n',
     'EXPLAIN (ANALYZE) CREATE TABLE "public"."sample" AS SELECT 7 AS "n" WITH DATA;'),
    ('00000', 'EXPLAIN (ANALYZE,FORMAT JSON) CREATE MATERIALIZED VIEW public.sample AS SELECT 7 AS n',
     'EXPLAIN (ANALYZE, FORMAT JSON) CREATE MATERIALIZED VIEW "public"."sample" AS SELECT 7 AS "n" WITH DATA;'),
    ('42601', 'SELECT 1 GROUP BY DEFAULT',
     'SELECT 1 GROUP BY DEFAULT;'),
    ('42601', 'SELECT 2 HAVING DEFAULT',
     'SELECT 2 HAVING DEFAULT;'),
    ('3F000', 'CREATE TABLE public.sample OF absent.ty',
     'CREATE TABLE "public"."sample" OF "absent"."ty";'),
    ('42601', 'CREATE TABLE public.sample (CONSTRAINT wrong CHECK (DEFAULT))',
     'CREATE TABLE "public"."sample" (CONSTRAINT "wrong" CHECK (DEFAULT));'),
]

# CLI-only controls for omitted state, earlier failures and external endpoints.
CLI_ONLY = [
    ("COPY (SELECT) TO '/no/absolute/path'", "00000"),
    ("COPY (SELECT) TO PROGRAM 'unknown'", "00000"),
    ("COPY (SELECT 1 / 0) TO 'relative'", "postgresql.22012"),
    ("COPY (SELECT) TO 'relative' (not_an_option)", "postgresql.42601"),
    ("EXPLAIN CREATE TABLE sample AS SELECT FROM pg_class", "00000"),
]


def native(conn, query, state):
    import psycopg
    try:
        with conn.transaction(force_rollback=True):
            conn.execute("SET LOCAL statement_timeout = '3s'")
            if query.startswith("COPY"):
                require("PROGRAM" not in query and "/" not in query, query)
                with conn.cursor().copy(query) as stream:
                    data = b"".join(stream)
                require(data == (b"7\n" if "SELECT 7" in query else b"\n"), (query, data))
            else:
                cur = conn.execute(query)
                require(query.startswith("EXPLAIN"), ("unexpected acceptance", query))
                descriptor = [(col.name, col.type_code) for col in cur.description]
                require(descriptor == [("QUERY PLAN", 114 if "FORMAT JSON" in query else 25)], descriptor)
                key = "sample" if "sample" in query else "witness_1"
                rows = conn.execute("""SELECT relkind, relnatts FROM pg_class
                    WHERE relnamespace = 'public'::regnamespace AND relname = %s""", (key,)).fetchall()
                if "ANALYZE" in query:
                    kind = "m" if "MATERIALIZED VIEW" in query else "r"
                    require(rows == [(kind, int("SELECT 7" in query))], (query, rows))
                    data = conn.execute("SELECT * FROM public." + key).fetchall()
                    require(data == ([(7,)] if "SELECT 7" in query else [()]), (query, data))
                else:
                    require(not rows, ("plain EXPLAIN created an object", query, rows))
    except psycopg.Error as error:
        require(error.sqlstate == state, (query, state, error))
        if "DISTINCT *" in query:
            require("SELECT * with no tables" in error.diag.message_primary, query)
        if "DEFAULT" in query and state == "42601" and "DISTINCT *" not in query:
            require("DEFAULT is not allowed" in error.diag.message_primary, query)
        return
    require(state == "00000", ("unexpected acceptance", query))


def controls(binary, conn, explicit):
    explicit.write_text('{"tables":[]}')
    raw = explicit.with_name("raw-empty.json")
    raw.write_text('{"tables":[],"rawModeVariables":[]}')
    require(len(CASES) == 32, "incomplete paired utility controls")
    for state, source, canonical in CASES:
        explained = source.startswith("EXPLAIN")
        copied = source.startswith("COPY")
        profile = "explain" if explained else "initial-transfer" if copied else "initial-catalog"
        expected = {"status": "valid" if state == "00000" else "invalid",
                    "profile": f"sqlean-pg16-{profile}-v0.1"}
        if state != "00000":
            expected["code"] = "postgresql." + state
        columns = [["QUERY PLAN", "json" if "FORMAT JSON" in source else "text"]] if explained else []
        for query in (source, canonical):
            native(conn, query, state)
            contract, rendered = typed(binary, query)
            require(rendered == canonical, (query, rendered))
            check_tiers(public(binary, query, canonical, True), expected, {"columns": columns}, True, query)
            scoped, _ = typed(binary, query, explicit)
            if copied and state == "00000":
                copy_columns = [{"name": "n", "type": "int32", "nullable": False}] if "SELECT 7" in source else []
                require(scoped["status"] == "valid" and scoped["catalogUnchanged"]
                        and scoped["copyColumns"] == copy_columns, (query, scoped))
            elif copied:
                reason = {"0A000": "subject", "42601": "options", "42602": "destination"}[state]
                require(scoped["status"] == "invalid" and scoped["diagnostic"]["code"] == "copy.impossible"
                        and scoped["staticContract"]["resolution"] == reason, (query, scoped))
            elif explained:
                from check_schema_materialization_cli import check_decision
                check_decision(scoped, state)
                require(scoped["catalogUnchanged"] == contract["catalogUnchanged"] and
                        scoped["outputColumns"] == contract["outputColumns"] and
                        scoped["destinationCreation"]["state"] == contract.get("outputMaterializationState"),
                        (query, scoped))
            elif source.startswith("CREATE TABLE") and " OF " in source:
                require(state == "3F000" and scoped["status"] == "invalid" and
                        scoped["diagnostic"]["code"] == "postgresql.3F000" and
                        scoped["tableDeclarationAction"]["rule"] == "storage-refusal" and
                        typed(binary, query, raw)[0] == scoped, (query, scoped))
            elif source.startswith("CREATE TABLE") and "CHECK" in source and "DEFAULT" in source:
                plan = scoped["staticContract"]
                require(state == "42601" and scoped["status"] == plan["status"] == "invalid"
                        and scoped["diagnostic"]["code"] == "ddl.check_default"
                        and scoped["profile"] == "sqlean-pg16-table-ddl-v0.1"
                        and scoped["refutation"] == "table-declaration"
                        and plan["kind"] == "table-prerequisites"
                        and plan["resolution"] == "declaration-refutation"
                        and "outputCatalog" not in scoped, (query, scoped))
            elif source.startswith("SELECT ") and source.endswith(("GROUP BY DEFAULT", "HAVING DEFAULT")):
                reason = "unbound-star" if "*" in source else "misplaced-default"
                require(scoped["status"] == "invalid" and scoped["diagnostic"]["code"] == "postgresql.42601"
                        and scoped["refutation"] == "query-clause"
                        and scoped["staticContract"]["resolution"] == reason
                        and typed(binary, query, raw)[0] == scoped, (query, scoped))
                if query == source:
                    direct(binary, explicit, [(0, source, canonical)], [scoped])
            else:
                require(scoped["status"] == "unsupported", ("explicit schema was ignored", query, scoped))
            if explained:
                run = "ANALYZE" in query
                require(contract["catalogUnchanged"] != run, query)
                require(("outputMaterializationState" in contract) == run, query)
                if run:
                    store, = contract["outputMaterializationState"]["stores"]
                    require(store["rows"] == ([["7"]] if "SELECT 7" in query else [[]]), store)
                    require(len(store["columns"]) == int("SELECT 7" in query), store)
                    require(store["populated"] and
                            (store["definition"] is not None) == ("MATERIALIZED VIEW" in query), store)
            elif copied and state == "00000":
                require(len(contract["copyColumns"]) == int("SELECT 7" in query), contract)
            elif not copied:
                msg = contract["diagnostic"]["message"]
                require(("SELECT * with no tables" in msg) == ("DISTINCT *" in query), (query, msg))
    for query, code in CLI_ONLY:
        result, canonical = typed(binary, query)
        for form in (query, canonical):
            result, _ = typed(binary, form)
            if code == "00000":
                require(result["status"] == "valid" and result["catalogUnchanged"], (form, result))
            else:
                status = "invalid" if code.startswith("postgresql.") else "unsupported"
                require(result["status"] == status and result["diagnostic"]["code"] == code, (form, result))


    for query, code in [("SELECT unknown_expr GROUP BY DEFAULT", "postgresql.42703"),
                        ("SELECT unknown_expr HAVING DEFAULT", "postgresql.42703"),
                        ("EXPLAIN CREATE TABLE sample AS SELECT badexpr", "postgresql.42703"),
                        ("EXPLAIN CREATE TABLE nonexistent.sample AS SELECT", "postgresql.3F000"),
                        ("CREATE TABLE sample (CHECK (badexpr), CHECK(DEFAULT))", "postgresql.42703"),
                        ("CREATE TABLE sample OF public.missing", "postgresql.42704"),
                        ("EXPLAIN CREATE TABLE sample AS SELECT 1/0", "postgresql.22012")]:
        result, canonical = typed(binary, query)
        for form in (query, canonical):
            result, _ = typed(binary, form)
            require(result["status"] == "invalid" and result["diagnostic"]["code"] == code, (form, result))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-utility-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                             autocommit=True) as conn:
            require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
            controls(args.binary, conn, Path(tmp) / "explicit.json")
    print(f"PASS {len(CASES)} paired utility queries and {len(CLI_ONLY)} CLI-only controls")


if __name__ == "__main__":
    main()
