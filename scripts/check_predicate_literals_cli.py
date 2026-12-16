#!/usr/bin/env python3
"""PG16 contextual input at Parse, SQL registration and PL/pgSQL first use."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_create_schema_cli import native
from check_initial_scalar_calls_cli import compare, typed
from check_join_contract_cli import FIXTURES, table_statements
from check_plpgsql_query_cli import function
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

SCHEMA = FIXTURES / "schema.json"
INPUT = "22P02"
RANGE = "22003"


def queries():
    for raw in ["TRUE", "t", "tr", "tRu", " false ", "f", "fa", "FAl", "fals", "n", "NO", "1",
                "Y", "Ye", "yes", "0", "ON", "of", "off", "\tYES\n", "o", "yes!", "2", "", " ", "onf"]:
        state = INPUT if raw in {"o", "yes!", "2", "", " ", "onf"} else None
        yield f"SELECT 1 AS k WHERE '{raw}'", state
        yield f"SELECT u.id FROM users u LEFT JOIN orders o ON '{raw}'", state
    for bound, state in [
        ("0", None), ("-1", None), (" +2 ", None), ("0x_7f", None), ("0o_7", None),
        ("-0b1_0", None), ("-9223372036854775808", None), ("9_223_372_036_854_775_807", None),
        ("9223372036854775808", RANGE), ("-9223372036854775809", RANGE),
        ("9223372036854775808z", INPUT), ("0x8000000000000000", RANGE), ("0x", INPUT),
        ("1__2", INPUT), ("", INPUT), ("1.0", INPUT), ("- 1", INPUT), ("+", INPUT)
    ]:
        for keyword in ["LIMIT", "OFFSET"]:
            yield f"SELECT id FROM users ORDER BY id {keyword} '{bound}'", state
    for raw, state in [("t", None), ("off", None), ("o", INPUT)]:
        for template in [
            "SELECT NOT '@' AS flag", "SELECT '@' AND NULL AS flag", "SELECT 'y' OR '@' AS flag",
            "SELECT TRUE WHERE '@' AND NOT 'no'", "SELECT COUNT(*) AS n FROM users WHERE '@'",
            "SELECT COUNT(*) AS n FROM users HAVING '@'", "SELECT COUNT(*) FILTER (WHERE '@') AS n FROM users",
            "UPDATE users SET age=1 WHERE '@' RETURNING age", "DELETE FROM users WHERE '@' RETURNING id",
        ]:
            yield template.replace("@", raw), state
    yield from [
        ("SELECT 1 AS k WHERE 'bad' AND missing_column", INPUT),
        ("SELECT 1 AS k WHERE 3 AND 'bad'", "42804"),
        ("SELECT 1 AS k WHERE 'bad' AND 3", INPUT),
        ("SELECT 1 AS k WHERE 'bad' OR FALSE", INPUT),
        ("SELECT 1 AS k WHERE 't'::text", "42804"),
        ("SELECT 1 AS k LIMIT '1'::text", "42804"),
        ("SELECT u.id FROM users u JOIN orders u ON 'bad'", "42712"),
        ("SELECT u.id FROM users u JOIN absent o ON 'bad'", "42P01"),
        ("SELECT missing FROM users WHERE 'bad'", "42703"),
        ("SELECT 1 AS k LIMIT 'n' OFFSET '9223372036854775808'", RANGE),
        ("SELECT 1 AS k OFFSET '9223372036854775808' LIMIT 'n'", RANGE),
        ("SELECT 1 AS k LIMIT '9223372036854775808' OFFSET 'n'", INPUT),
        ("SELECT 1 AS k LIMIT '0x10' OFFSET '0o_7'", None),
    ]


def routines():
    for query, state in [
        ("SELECT 1 WHERE 'yes'", None), ("SELECT 1 WHERE 'not-a-bool'", INPUT),
        ("SELECT 1 WHERE NOT 'off'", None), ("SELECT 1 WHERE 'bad' AND true", INPUT),
        ("SELECT 1 LIMIT '1_0'", None), ("SELECT 1 OFFSET '1e1'", INPUT),
        ("SELECT 1 LIMIT '9223372036854775808'", RANGE),
        ("SELECT u.id FROM users u JOIN orders o ON 't'", None),
        ("SELECT u.id FROM users u JOIN orders o ON 'o'", INPUT)
    ]:
        for body in [f"AS $$ {query} $$", f"BEGIN ATOMIC {query}; END"]:
            yield f"CREATE FUNCTION f() RETURNS integer LANGUAGE sql {body}", state
    for raw, state in [("yes", None), ("of", None), ("invalid", INPUT)]:
        yield function("", "SETOF integer", f"BEGIN RETURN QUERY SELECT 1 WHERE '{raw}'; END"), state
        yield function("", "integer", f"BEGIN PERFORM 1 WHERE '{raw}'; RETURN 1; END"), state
        yield function("", "integer", f"DECLARE x integer; BEGIN SELECT 1 INTO x WHERE '{raw}'; RETURN x; END"), state


def pairs(cases):
    source = list(typed(EXE, list(cases), SCHEMA))
    normalized = typed(EXE, [r["canonical"] for r in source], SCHEMA)
    for sql, row, alias in zip(cases, source, normalized, strict=True):
        require(row["ast"] == alias["ast"] and row["canonical"] == alias["canonical"], (sql, alias))
        yield sql, row["static"], cases[sql]
        yield row["canonical"], alias["static"], cases[sql]


def check(sql, result, state, stage=None):
    model = result["bodyAssurance"] if stage == "plpgsql-body" else result
    require(model["status"] == ("invalid" if state else "valid"), (sql, model))
    if stage == "plpgsql-body":
        require(model.get("stage") == stage, (sql, model))
    if stage == "sql-body":
        require(model["profile"] == "sqlean-pg16-routine-body-v0.1", (sql, model))
    if state in {INPUT, RANGE}:
        require(model["diagnostic"]["code"] == "postgresql." + state, (sql, model))
    for tier, outcome in (("contract", "invalid" if state else "valid"),
                          ("checked", "rejected" if state else "checked")):
        proc = invoke(["--assurance", tier, "--schema", str(SCHEMA)], stdin=sql)
        out = json.loads(proc.stdout)
        require((proc.returncode, out["status"]) == (EXIT_CODES[outcome], outcome), (sql, tier, out))
        if tier == "contract":
            for field in ("stage", "diagnostic", "outputColumns", "outputCollations"):
                require(out.get(field) == model.get(field), (sql, field, out, model))


def main():
    import psycopg
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    inputs, bodies = dict(queries()), dict(routines())
    require((len(inputs), len(bodies)) == (128, 27), "changed contextual input corpus")
    counts = Counter()
    with connection(parser.parse_args()) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
        require(conn.info.server_version == 160015, "requires PostgreSQL 16.15")
        native(pg, " ".join(table_statements()))
        cache = {}
        for spelling, model, state in pairs(inputs):
            observation = compare(conn, cache, spelling, model)
            require(observation == ("error", state) if state else observation[0] == "ok",
                    (spelling, state, observation))
            check(spelling, model, state)
            counts["query", state or "accepted"] += 1
        for spelling, model, state in pairs(bodies):
            language = "plpgsql" if "plpgsql" in spelling.lower() else "sql"
            ddl = "BEGIN; " + spelling.rstrip(";") + "; "
            if language == "plpgsql":
                native(pg, ddl + "ROLLBACK")
                ddl += "SELECT * FROM f(); "
            native(pg, ddl + "ROLLBACK", state)
            check(spelling, model, state, language + "-body")
            counts[language, state or "accepted"] += 1
    print("PG16 contextual input on source and canonical forms", dict(counts))


if __name__ == "__main__":
    main()
