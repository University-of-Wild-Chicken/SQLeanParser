#!/usr/bin/env python3
"""Compare closed, source-free function lookup to PG16 Parse and Describe."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ASSURANCE, BASIC_SCHEMA, EXE, EXIT_CODES, PROFILES, invoke
from check_create_schema_cli import native
from check_initial_scalar_calls_cli import compare, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from initial_catalog_calls import CALLS

PROFILE = "sqlean-pg16-supplied-scalar-calls-v0.1"
CASES = {sql: state for cases in CALLS.values() for sql, state in cases}
NAMES = dict(currentSchema="public", namespaces=["pg_catalog", "public"],
             writableSchemas=["public"], mayReplaceAll=True)
DEFS = [
    "CREATE FUNCTION public.application_function(integer) RETURNS integer LANGUAGE sql AS 'SELECT $1'",
    "CREATE FUNCTION public.unknown_function() RETURNS integer LANGUAGE sql AS 'SELECT 1'",
    "CREATE FUNCTION public.unknown_fn() RETURNS text LANGUAGE sql AS $$SELECT 'abc'::text$$",
    "CREATE FUNCTION public.custom_fn(x integer) RETURNS bigint LANGUAGE sql AS 'SELECT $1::bigint'",
    "CREATE FUNCTION public.pick(x bigint) RETURNS text LANGUAGE sql AS 'SELECT $1::text'",
    "CREATE FUNCTION public.pick(x integer) RETURNS integer LANGUAGE sql AS 'SELECT $1'",
    "CREATE FUNCTION public.pick_text(integer) RETURNS integer LANGUAGE sql AS 'SELECT $1'",
    "CREATE FUNCTION public.pick_text(text) RETURNS text LANGUAGE sql AS 'SELECT $1'",
    "CREATE FUNCTION public.wide(bigint) RETURNS bigint LANGUAGE sql AS 'SELECT $1'",
    "CREATE FUNCTION public.wide(double precision) RETURNS double precision LANGUAGE sql AS 'SELECT $1'",
    "CREATE FUNCTION public.combine(a integer,b text) RETURNS text LANGUAGE sql AS 'SELECT $2'",
    "CREATE PROCEDURE public.proc(integer) LANGUAGE sql AS 'SELECT 1'",
]
OK = [
    "application_function(1)", "application_function(1::smallint)", "application_function('7')",
    "public.application_function(2)", "application_function(NULL)", "unknown_function()",
    "unknown_function() || ARRAY[1]", "unknown_fn() ISNULL", "left(unknown_fn(),1)",
    "unknown_fn() ILIKE 'x'", "SUBSTRING(unknown_fn() FROM 2)", "custom_fn(x => 1)",
    "custom_fn(x := 1) AS v", "public.custom_fn(x => 2)", "pick(1)", "pick(1::bigint)",
    "pick(x => 1)", "pick(x := 1::bigint)", "pick_text('foo')", "pick_text(NULL)",
    "pick_text(TRUE::text)", "wide(2)", "combine(b => 'a',a => 2)", "combine(1,b := 'x')",
]
BAD = {
    "application_function(true)": "42883", "application_function('bad')": "22P02",
    "application_function('2147483648')": "22003", "application_function()": "42883",
    "application_function(1,2)": "42883", "custom_fn(y => 1)": "42883",
    "combine(a => 1)": "42883", "combine(1,a => 1)": "42883", "pick(NULL)": "42725",
    "pick('7')": "42725", "proc(1)": "42809", "public.proc(1)": "42809",
    "absent_proc(1)": "42883",
}
REGISTERED = {"SELECT " + expr: None for expr in OK} | {"SELECT " + expr: state for expr, state in BAD.items()}


def bodies():
    for expr, ty, state in [
        ("custom_fn(x => 1)", "bigint", None), ("custom_fn(x := 1)", "text", None),
        ("custom_fn(y => 1)", "integer", "42883"), ("pick(NULL)", "integer", "42725"),
        ("pick('1')", "integer", "42725"), ("wide(2)", "float8", None),
        ("pick_text('v')", "text", None), ("pick_text('v')", "integer", "42P13"),
        ("absent_proc(1)", "integer", "42883"), ("unknown_fn() ISNULL", "boolean", None),
        ("left(unknown_fn(),1)", "text", None), ("unknown_function() || ARRAY[1]", "int[]", None),
        ("application_function('bad')", "integer", "22P02"),
        ("application_function('2147483648')", "integer", "22003"),
        ("combine(b => 'q',a => 2)", "text", None), ("unknown_fn() ILIKE 'x'", "boolean", None),
    ]:
        for body in (f"AS $$SELECT {expr}$$", f"BEGIN ATOMIC SELECT {expr}; END", f"RETURN {expr}"):
            yield f"CREATE FUNCTION outer_call() RETURNS {ty} LANGUAGE SQL {body}", state


def catalog(definitions, schemas=None):
    schema = dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=definitions))
    if schemas is not None:
        schema["routineCreation"] = schemas
    return schema


def suite(conn, cache, path, data, cases):
    path.write_text(json.dumps(data))
    counts = Counter()
    queries = list(cases)
    first = list(typed(EXE, queries, path))
    canonical = [r["canonical"] for r in first]
    for sql, source, normalized in zip(queries, first, typed(EXE, canonical, path), strict=True):
        error = cases[sql]
        for spelling, row in [(sql, source), (source["canonical"], normalized)]:
            model = row["static"]
            require(model["profile"] == PROFILE and model.get("externalConditions"), (spelling, model))
            native = compare(conn, cache, spelling, model)
            require(native == ("error", error) if error else native[0] == "ok", (spelling, native, error))
            for tier, status in (("contract", "invalid" if error else "valid"),
                                 ("checked", "rejected" if error else "checked")):
                p = invoke(["--assurance", tier, "--schema", str(path)], stdin=spelling)
                out = json.loads(p.stdout)
                require((p.returncode, out["status"], out["profile"]) == (EXIT_CODES[status], status, PROFILE),
                        (spelling, tier, out))
                for k in ("outputColumns", "outputCollations", "diagnostic", "externalConditions"):
                    require(out.get(k) == model.get(k), (spelling, k, out, model))
        require(source["static"] == normalized["static"], (sql, source, normalized))
        counts[error or "ok"] += 1
    return counts


def routine_pairs(pg, path):
    queries = dict(bodies())
    source = list(typed(EXE, list(queries), path))
    counts = Counter()
    for q, row, normalized in zip(queries, source, typed(EXE, [r["canonical"] for r in source], path), strict=True):
        state = queries[q]
        for spelling, result in [(q, row), (row["canonical"], normalized)]:
            native(pg, "BEGIN; " + spelling.rstrip(";") + "; ROLLBACK", state)
            model = result["static"]
            require(model.get("stage") == "sql-body" and model["status"] == ("invalid" if state else "valid"),
                    (spelling, model))
            for tier, outcome in (("contract", "invalid" if state else "valid"),
                                  ("checked", "rejected" if state else "checked")):
                run = invoke(["--assurance", tier, "--schema", str(path)], stdin=spelling)
                out = json.loads(run.stdout)
                require((run.returncode, out["status"]) == (EXIT_CODES[outcome], outcome), (q, tier, out))
                require(out.get("externalConditions") and out.get("stage") == "sql-body", (q, out))
                if state:
                    require(out["diagnostic"] == model["diagnostic"] and
                            out["diagnostic"]["code"] == "postgresql." + state, (q, out))
                else:
                    require(out["outputColumns"] == model["outputColumns"] == [], (q, out))
        counts[state or "ok"] += 1
    require(sum(counts.values()) == 48, "changed body family")
    return counts


def stock_controls(conn, cache, path):
    """An empty table list selects the stock profile. A partial application schema leaves lookup open."""
    path.write_text(json.dumps({"tables": []}))
    queries = list(CASES)
    rows = list(typed(EXE, queries, path))
    printed = [r["canonical"] for r in rows]
    counts = Counter()
    for sql, row, normalized, app, app_normalized in zip(
            queries, rows, typed(EXE, printed, path), typed(EXE, queries, BASIC_SCHEMA),
            typed(EXE, printed, BASIC_SCHEMA), strict=True):
        state = CASES[sql]
        model = row["static"]
        prior = app["static"]
        require(model == normalized["static"] and prior == app_normalized["static"]
                and prior["status"] == "unsupported" and prior["profile"] == PROFILES["contract"]
                and model["status"] == "invalid" and model["assurance"] == "declarative"
                and model["diagnostic"]["code"] == "postgresql." + state and model["evidence"] == "none"
                and model["externalConditions"] and model["staticContract"]["kind"] == "select-application"
                and model["staticContract"]["status"] == "conditional", (sql, model, prior))
        if sql == "SELECT app.make_interval(days => 1)":
            require(model["profile"] == "sqlean-pg16-stock-query-analysis-v0.1"
                    and model["queryAnalysis"] == dict(rule="expression-input", fields=[], sqlstate=state)
                    and model["priorDiagnostic"] == prior["diagnostic"], (sql, model))
        elif sql in ('SELECT "MAKE_INTERVAL"(days => 1)', "SELECT custom_fn(x => 1)"):
            require(model["profile"] == "sqlean-pg16-supplied-describe-v0.1" and model["describeLookup"]
                    == dict(rule="absent-routine", stage="parse-describe", priorDiagnostic=prior["diagnostic"]),
                    (sql, model))
        else:
            rule = model["expressionResolution"]
            require(model["profile"] == PROFILES["contract"] and rule["sqlstate"] == state
                    and rule["rule"] == ("schema" if state == "3F000" else "routine-or-type")
                    and rule["priorDiagnostic"] == prior["diagnostic"], (sql, model))
        for spelling in (sql, row["canonical"]):
            require(compare(conn, cache, spelling, model) == ("error", state), (spelling, state))
            for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                run = invoke(["--assurance", tier, "--schema", str(path)], stdin=spelling)
                require(run.returncode == EXIT_CODES[status] and not run.stderr
                        and json.loads(run.stdout) == dict(model, status=status, assurance=ASSURANCE[tier]),
                        (spelling, tier, run))
        counts[state] += 1
    require(counts == {"42883": 23, "3F000": 5}, counts)
    return counts


def controls(path):
    missing = [q for q in CASES if CASES[q] == "3F000"]
    guards = [
        (catalog([]), missing),
        (catalog([], dict(NAMES, namespaces=["pg_catalog", "public", "private", "app"])), missing),
        (catalog([], dict(NAMES, namespaces=["public", "public"])), missing),
        (dict(catalog([]), routineRegistry=dict(searchPath=["alt", "public"], definitions=[])), list(CASES)),
    ]
    n = 0
    for schema, queries in guards:
        path.write_text(json.dumps(schema))
        source = list(typed(EXE, queries, path))
        for query, a, b in zip(queries, source, typed(EXE, [r["canonical"] for r in source], path), strict=True):
            require(a["static"]["status"] == b["static"]["status"] == "unsupported", (query, a, b))
            n += 1
    return n


def main():
    import psycopg
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    require(len(CASES) == 28 and len(REGISTERED) == 37, "changed corpus")
    with connection(args) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
        require(conn.info.server_version == 160015, "requires PostgreSQL 16.15")
        path = Path(tmp) / "schema.json"
        cache = {}
        stock = stock_controls(conn, cache, path)
        counts = suite(conn, cache, path, catalog([], NAMES), CASES)
        counts += suite(conn, cache, path, catalog([]), {q: s for q, s in CASES.items() if s != "3F000"})
        with conn.transaction():
            for ddl in DEFS:
                conn.execute(ddl)
        counts += suite(conn, cache, path, catalog(DEFS), REGISTERED)
        results = routine_pairs(pg, path)
        guards = controls(path) + sum(stock.values())
    print(sum(counts.values()), "supplied scalar pairs", dict(counts), dict(results), "body pairs",
          dict(stock), "stock pairs", guards, "open controls")


if __name__ == "__main__":
    main()
