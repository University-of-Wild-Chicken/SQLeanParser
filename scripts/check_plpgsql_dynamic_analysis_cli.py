#!/usr/bin/env python3
"""Check protected EXECUTE and FOR cursor error ordering against PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_dynamic_obligations_cli import pairs
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance
from plpgsql_dynamic_context import command_caller

PIN = "1a8a1c2c77546849086fa06555b719accdda0546e91d7ae43de8e5d872ad99d9"

# The expected SQLSTATE is the error reaching the block, before its arm runs.
INPUTS = [
    ("SELECT '3_'::integer", "22P02"),
    ("SELECT '0b102'::int4", "22P02"),
    ("SELECT '-32769'::smallint", "22003"),
    ("SELECT '2147483648'::int", "22003"),
    ("SELECT '9223372036854775808'::bigint", "22003"),
    ("SELECT 'o'::boolean", "22P02"),
    ("SELECT 'broken'::uuid", "22P02"),
    ("SELECT 'wat'::jsonb", "22P02"),
    ("SELECT '{'::json", "22P02"),
    ("SELECT 'x'::int WHERE false", "22P02"),
    ("SELECT 9 WHERE 'x'::bool", "22P02"),
    ("SELECT 1/0 AS prior, 'x'::integer", "22P02"),
    ("SELECT 'x'::int, 1/0", "22P02"),
    ("SELECT 'x'::int, $1", "22P02"),
    ("SELECT $1, 'x'::int", "42P02"),
    ("SELECT 'x'::int, '32768'::smallint", "22P02"),
    ("SELECT '32768'::int2, 'x'::int", "22003"),
    ("SELECT missing, 'x'::int", "42703"),
    ("SELECT 'x'::int, missing", "22P02"),
    ("SELECT 'y'::boolean; SELECT 'x'::int", "22P02"),
    ("SELECT 1 + 2; SELECT 'x'::int", "22P02"),
    ("SELECT 'x'::int; SELECT 1/0", "22P02"),
    ("SELECT 1; SELECT 'x'::int; SELECT $1", "22P02"),
    ("VALUES (7),(2); SELECT '32768'::smallint", "22003"),
]
CURSOR = [
    (None, "22004"), ("", "42P11"), (" ; ; ", "42P11"),
    ("SELECT (", "42601"), ("SELECT 1/0; SELECT (", "42601"),
    ("SELECT $1; SELECT (", "42601"), ("SELECT 'x'::int; SELECT (", "42601"),
    ("SELECT 1; SELECT 2", "42P11"), ("SELECT 1; SELECT 1/0", "42P11"),
    ("SELECT 2147483647+1; SELECT 1/0", "42P11"),
    ("SELECT 1/0; SELECT 'x'::int", "22P02"),
    ("SELECT 1/0; SELECT $1", "42P02"),
    ("SELECT 1; VALUES ($2)", "42P02"), ("SELECT $1", "42P02"),
    ("SELECT missing", "42703"), ("VALUES (1),(2); SELECT missing", "42703"),
    ("SELECT missing; SELECT 'x'::int", "42703"),
    ("SELECT 1; SELECT $2; SELECT missing", "42P02"),
]
ARMS = {
    "bounce": "WHEN invalid_text_representation THEN RAISE; WHEN OTHERS THEN RETURN SQLSTATE;",
    "mapped": "WHEN data_exception THEN RETURN 'data';",
    "precedence": "WHEN SQLSTATE '22003' THEN RETURN 'large'; WHEN data_exception THEN RAISE; "
                  "WHEN OTHERS THEN RETURN SQLSTATE;",
    "replace_error": "WHEN OTHERS THEN RAISE EXCEPTION 'replacement';",
}


def render(binary, sql):
    left = typed(binary, sql)
    right = typed(binary, left["canonical"])
    require(left["ast"] == right["ast"] and left["canonical"] == right["canonical"], sql)
    return sql, left["canonical"]


def programs(binary):
    # The paired replay pins all 36 original and two supplementary helper
    # declarations. Count duplicate canonical declarations once.
    seen = set()
    for name, rule, pair, _ in pairs(binary):
        if rule in {"prepare", "view"} or pair[1] in seen:
            continue
        seen.add(pair[1])
        if rule == "jsonb-capture":
            yield name, pair, "cursor", INPUTS + CURSOR
        else:
            kind = "catalog" if name == "inspect_foreign" else "discard"
            yield name, pair, kind, INPUTS[:5] + INPUTS[11:12] + INPUTS[14:15] + INPUTS[22:23]
    require(len(seen) == 21, "changed distinct helper set")
    for name, arms in ARMS.items():
        sql = (f"CREATE FUNCTION pg_temp.{name}(q text) RETURNS text LANGUAGE plpgsql AS $$ "
               f"BEGIN EXECUTE q; RETURN 'ok'; EXCEPTION {arms} END $$")
        yield name, render(binary, sql), "arms", INPUTS


def observe(db, name, sql, command):
    import psycopg
    with db.transaction(force_rollback=True):
        schema = "pg_temp"
        if "enum_test" in sql:
            schema = "enum_test"
            db.execute("CREATE SCHEMA enum_test")
        db.execute(sql, prepare=False)
        try:
            value, = db.execute(f"SELECT {schema}.{name}(%s)", (command,), prepare=False).fetchone()
        except psycopg.Error as exc:
            require(exc.sqlstate and "PL/pgSQL function" in exc.diag.context, (name, exc))
            return {"sqlstate": exc.sqlstate}
        return {"returned": value}


def handler(name, code):
    if name in ("command", "try_foreign_ddl", "inspect_foreign"):
        return 1
    if name == "mapped":
        return 0 if code.startswith("22") else None
    if name == "bounce":
        return 0 if code == "22P02" else 1
    if name == "precedence":
        return 0 if code == "22003" else (1 if code.startswith("22") else 2)
    return 0


def compare(args, path, forms, mode, command, expected):
    facts = (dict(plpgsqlCommandText=command) if mode == "argument" else
             dict(routineInvocationArguments=[command], routineInvocationNulls=[command is None]))
    path.write_text(json.dumps(dict(tables=[], **facts)))
    valid = "returned" in expected
    for sql in forms:
        for tier, good, bad, evidence in (("contract", "valid", "invalid", "declarative-derivation"),
                                         ("checked", "checked", "rejected", "checker-acceptance")):
            doc = assurance(args.binary, sql, tier, path)
            if args.baseline:
                require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "plpgsql_dynamic_sql"
                        and "dynamicAnalysis" not in doc, (sql, facts, doc))
                continue
            require(doc.pop("creationAssurance")["status"] == "unsupported" and doc["stage"] == "plpgsql-body"
                    and doc["status"] == (good if valid else bad) and doc["externalConditions"]
                    and doc["evidence"] == (evidence if valid else "none")
                    and doc.get("dynamicCommandBinding") == mode and doc.get("dynamicAnalysis") == expected,
                    (sql, facts, expected, doc))
            if not valid:
                require(doc["diagnostic"]["code"] == "postgresql." + expected["sqlstate"], doc)
            if tier == "contract":
                require(typed(args.binary, sql, path)["static"]["bodyAssurance"] == doc, (sql, facts, doc))


def guards(args, path, pair):
    raw = "SELECT 'x'::int"
    inputs = dict(routineInvocationArguments=[raw])
    controls = [
        {}, dict(plpgsqlCommandText=None), dict(plpgsqlCommandText=3), dict(routineInvocationArguments=[True]),
        dict(routineInvocationArguments=[None, raw]), dict(routineInvocationArguments=[]),
        dict(routineInvocationArguments=[" " * 4097]), dict(routineInvocationArguments=[raw + chr(0)]),
        dict(inputs, routineInvocationNulls=[True]), dict(inputs, plpgsqlCommandText="SELECT 2"),
        dict(inputs, plpgsqlInitialCatalog=False), dict(inputs, routineInvocationNulls=[]),
        dict(routineInvocationArguments=["SELECT 'x'::integer FROM unknown_relation"]),
        dict(routineInvocationArguments=["SELECT absent_type('x'), 'x'::int"]),
        dict(routineInvocationArguments=["SELECT 'x'::missing_type"]),
    ]
    for facts in controls:
        path.write_text(json.dumps(dict(tables=[], **facts)))
        for sql in pair:
            doc = assurance(args.binary, sql, "contract", path)
            if not facts and not args.baseline:
                # The displayed examples discharge a frame, leaving the
                # actual EXECUTE argument and its error order unresolved.
                require("dynamicAnalysis" not in doc and doc["creationAssurance"]["status"] == "valid"
                        and doc["commandContext"]["rule"] == "jsonb-capture"
                        and doc["commandContext"]["bindings"] == [
                            dict(tables=[], plpgsqlCommandText=f"SELECT {n} AS a") for n in (3, 7)], doc)
                doc = command_caller(doc)
            require(doc["status"] == "unsupported" and "dynamicAnalysis" not in doc, (sql, facts, doc))
    return len(controls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=EXE, type=Path)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    seen, rows, counts = set(), [], Counter()
    sources = list(programs(args.binary))
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "snapshot.json"
        for name, pair, kind, samples in sources:
            for index, (command, code) in enumerate(samples):
                key = pair[1], command
                require(key not in seen, key)
                seen.add(key)
                left, right = [observe(db, name, sql, command) for sql in pair]
                require(left == right, (name, pair, command, left, right))
                if kind == "cursor":
                    require(left == {"returned": {"sqlstate": code, "rows": None}}, (name, command, left))
                elif kind == "catalog":
                    require(left == {"returned": [code]}, (name, command, left))
                elif kind == "discard":
                    require(left == {"returned": code}, (name, command, left))
                expected = dict(commandState=code, handler=handler(name, code), **left)
                mode = "argument" if index % 2 and command is not None else "invocation"
                compare(args, path, pair, mode, command, expected)
                counts[kind, "valid" if "returned" in left else "invalid"] += 1
                rows.append([pair, command, mode, expected])
        guard_count = guards(args, path, next(pair for _, pair, kind, _ in sources if kind == "cursor"))
    result = digest(encoded(rows))
    print("PL/pgSQL dynamic analysis", len(sources), len(rows), dict(sorted(counts.items())),
          "guards", guard_count, result)
    require(result == PIN and len(sources) == 25 and len(rows) == 332 and guard_count == 15, "coverage drift")


if __name__ == "__main__":
    main()
