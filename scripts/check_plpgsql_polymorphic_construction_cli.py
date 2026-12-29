#!/usr/bin/env python3
"""Compare PL/pgSQL constructor proofs with PostgreSQL 16.15 over resolved type families."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from audit_application_contracts import observe
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_polymorphic_entry_cli import EXPECTED, INPUTS, PINS
from check_plpgsql_polymorphic_return_cli import EMPTY, check, definition, original
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require

REVIEWED = "707a42ce2e235eebb93eb2b4603a3e44f3416f244e9011f76b2944b8b51e2051"
OUTCOMES = "0c16fa2cf816a40a7ac67555bc401a63e1d369aa326980691e9e309fddfb0672"
RANGES = [
    "NULL::int4range", "'empty'::int4range", "'(,)'::int4range", "'(4,10]'::int4range",
    "'[3,)'::int8range", "'(,2.5]'::numrange", "'(1.1,9.9)'::numrange", "'[2024-02-28,2024-02-29]'::daterange",
    "NULL::vector_span", "vector_span('1'::int2vector,'2'::int2vector)", "NULL::domain_span",
    "domain_span(ARRAY[1]::vector_domain,ARRAY[2]::vector_domain)",
    "NULL::nn_span", "nn_span(2,4)",
]
ELEMENTS = [
    "NULL::int", "NULL::text", "NULL::color", "'green'::color", "TRUE", "1::smallint", "2.50::numeric",
    "NULL::pair", "ROW(1,'A')::pair", "ROW(NULL,NULL)::pair", "2::nn", "NULL::vector_domain",
    "ARRAY[4,5]::vector_domain", "'1 2'::oidvector", "'7 9'::int2vector",
]
SETUP = [
    "CREATE TYPE pair AS (x integer, y text)",
    "CREATE TYPE color AS ENUM ('red','green','50%','')",
    "CREATE DOMAIN nn AS int NOT NULL",
    "CREATE DOMAIN vector_domain AS integer[]",
    "CREATE TYPE vector_span AS RANGE (subtype = int2vector)",
    "CREATE TYPE domain_span AS RANGE (subtype = vector_domain)",
    "CREATE TYPE nn_span AS RANGE (subtype = nn)",
]


def originals():
    # The expressions are evaluated independently of the function calls.
    yield 229, "echo_me", [(a, [f"{a}::text || 'omg'"]) for a in (
        "'green'::color", "NULL::color", "'50%'::color", "''::color")] + [("1", "42883")]
    yield 868, "mr_polymorphic", [(a, [f"multirange({a})"]) for a in RANGES] + [("1", "42883")]
    yield 1612, "f1", [(a, [f"ARRAY[lower({a}),upper({a})]"]) for a in RANGES]
    yield 1621, "f1", [(f"{a},{a}", [f"ARRAY[{a},{a}]"]) for a in ELEMENTS] + [
        ("1::integer,2::bigint", ["ARRAY[1::bigint,2::bigint]"]),
        ("3.5,NULL::int", ["ARRAY[3.5,NULL::numeric]"]),
        ("ARRAY[1],ARRAY[2]", "42704"), ("1,TRUE", "42883")]
    yield 1630, "f1", [
        ("'[1,5]'::int4range,3,5", ["ARRAY[1,6,3,5]"]),
        ("'empty'::int8range,1::bigint,NULL::int", ["ARRAY[NULL,NULL,1,NULL]::bigint[]"]),
        ("NULL::numrange,1.5,1", ["ARRAY[NULL,NULL,1.5,1]"]),
        ("'(,)'::int4range,3,5", ["ARRAY[NULL,NULL,3,5]"]),
        ("NULL::vector_span,'1'::int2vector,'2'::int2vector",
         ["ARRAY[NULL::int2vector,NULL::int2vector,'1'::int2vector,'2'::int2vector]"]),
        ("NULL::int4range,3.5,1", "42883")]
    yield 1746, "duplic", [(a, [a, f"ARRAY[{a},{a}]"]) for a in ELEMENTS] + [("ARRAY[1]", "42704")]
    yield 1758, "duplic", [(a, [f"lower({a})", f"ARRAY[lower({a}),upper({a})]"]) for a in RANGES]


def fact(inputs, outputs, operations, strict=False):
    if len(outputs) == 1:
        fields = dict(result=outputs[0], operation=operations[0])
    else:
        fields = dict(outputs=outputs, operations=operations)
    return dict(inputs=inputs, strict=strict, stage="function-invocation", scope="all-resolved-calls", **fields)


def cases():
    for line, name, calls in originals():
        _, outputs, operations = EXPECTED[line]
        yield line, original(line), name, fact(INPUTS[line], outputs, operations), calls
    yield 0, definition("v anyenum", "text", "v::text || '!'"), "project", fact(
        ["anyenum"], ["text"], [["enumSuffix", 1, "!"]]), [
            ("'green'::color", ["'green!'::text"]), ("NULL::color", ["NULL::text"])]
    yield 0, definition("v anyrange", "anyarray", "ARRAY[upper(v),lower(v),upper(v)]", True), "project", fact(
        ["anyrange"], ["anyarray"], [["array", ["upper", 1], ["lower", 1], ["upper", 1]]], True), [
            ("NULL::int4range", ["NULL::integer[]"]), ("'empty'::int4range", ["ARRAY[NULL,NULL,NULL]::integer[]"]),
            ("'[1,5]'::int4range", ["ARRAY[6,1,6]"])]
    yield 0, definition("anyelement", "anyarray", "ARRAY[$1]"), "project", fact(
        ["anyelement"], ["anyarray"], [["array", ["input", 1]]]), [(a, [f"ARRAY[{a}]"]) for a in ELEMENTS]
    yield 0, definition("v anynonarray", "anyarray", "array_fill(v,ARRAY[3])"), "project", fact(
        ["anynonarray"], ["anyarray"], [["array", ["input", 1], ["input", 1], ["input", 1]]]), [
            (a, [f"ARRAY[{a},{a},{a}]"]) for a in ("NULL::text", "8", "ROW(1,'x')::pair", "'red'::color")]
    out = ("CREATE FUNCTION project(a anycompatible, b anycompatible, OUT v anycompatible, "
           "OUT xs anycompatiblearray) LANGUAGE plpgsql AS $$ BEGIN v := b; xs := ARRAY[a,v,a]; END $$")
    yield 0, out, "project", fact(
        ["anycompatible", "anycompatible"], ["anycompatible", "anycompatiblearray"],
        [["input", 2], ["array", ["input", 1], ["input", 2], ["input", 1]]]), [
            ("1,2::bigint", ["2::bigint", "ARRAY[1,2,1]::bigint[]"]),
            ("'a'::text,NULL::text", ["NULL::text", "ARRAY['a',NULL,'a']"])]


def compare(db, sql, name, calls):
    rows = []
    with db.transaction(force_rollback=True):
        db.execute(sql)
        for args, expected in calls:
            call = f"{name}({args})"
            if isinstance(expected, str):
                # These calls must fail at Parse, before entering the function.
                with db.transaction(force_rollback=True):
                    native = observe(db, f"SELECT * FROM {call}", {})
                require(native == {"status": "prepare_error", "sqlstate": expected}, (call, native))
                rows.append(expected)
                continue
            aliases = ",".join(f"c{i}" for i in range(len(expected)))
            fields = ",".join(f"pg_typeof(c{i})::text,c{i}::text" for i in range(len(expected)))
            actual = db.execute(f"SELECT {fields} FROM {call} t({aliases})").fetchall()
            expressions = ",".join(expected)
            direct = db.execute(f"SELECT {fields} FROM (SELECT {expressions}) t({aliases})").fetchall()
            require(actual == direct and len(actual) == 1, (call, actual, direct))
            rows.append(actual[0])
    return rows


# In scalar position the record can be described without resolving the
# OUT columns. Anonymous record arrays also fail at PL/pgSQL compilation.
COMPILATION = {
    1746: [("duplic", "ARRAY[1]", "record", "42704"), ("duplic", "ROW(1)", "record", "0A000")],
    1621: [("f1", "ROW(1),ROW(1)", "record[]", "0A000")],
}


def deferred_descriptor(db, sql, probes):
    with db.transaction(force_rollback=True):
        db.execute(sql)
        for name, args, typ, state in probes:
            call = f"SELECT {name}({args})"
            native = observe(db, call, {})
            require(native == {"status": "described", "parameters": [], "columns": [[name, typ]]}, native)
            try:
                with db.transaction(force_rollback=True):
                    db.execute(call)
            except psycopg.Error as exc:
                where = f'compilation of PL/pgSQL function "{name}"'
                require(exc.sqlstate == state and where in (exc.diag.context or ""), (call, exc.sqlstate, exc.diag.context))
            else:
                raise AssertionError(("unsupported descriptor compiled", call))


def validator_boundary(db, form):
    # pl_comp.c in PostgreSQL 16.15 uses integer for a validator's
    # anycompatiblemultirange result. A matching int4range argument can
    # reuse the cached validator in the same backend. Neither call can
    # justify one unconditional body verdict.
    for validate in (True, False):
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL check_function_bodies = " + ("on" if validate else "off"))
            db.execute(form)
            try:
                with db.transaction(force_rollback=True):
                    row = db.execute("SELECT project('empty'::int4range)::text").fetchone()
            except psycopg.Error as exc:
                require(validate and exc.sqlstate == "22P02" and "casting return value" in (exc.diag.context or ""),
                        (validate, exc.sqlstate, exc.diag.context))
            else:
                require(not validate and row == ("{}",), (validate, row))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    inputs, results = [], []
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        for line, source, name, proof, calls in cases():
            row, = typed(args.binary, path, [source], EMPTY)
            forms = [source, row["canonical"]]
            if line:
                require(digest(forms[1].removesuffix(";").encode()) == PINS[line][2], (line, forms))
            check(args, path, forms, proof)
            inputs.append((line, forms, name, proof, calls))
        for count, expr in ((1, "ARRAY[x[1]]"), (3, "array_fill(x[1], ARRAY[3])")):
            source = definition("x anyarray", "anyarray", expr)
            row, = typed(args.binary, path, [source], EMPTY)
            projection = dict(stage="function-invocation", scope="ordinary-array-bindings", strict=False,
                              inputs=["anyarray"], result="anyarray",
                              operation=["array", *([["index", 1, 1]] * count)])
            check(args, path, [source, row["canonical"]], projection)
        for source in (
            definition("x anyrange", "anyarray", "ARRAY[public.lower(x)]"),
            definition("x anyenum", "text", "x::text || missing"),
            definition("x anyelement", "anyarray", "ARRAY[x + 1]"),
            definition("x anyelement, y anycompatible", "anyarray", "ARRAY[x,y]"),
            original(1746).replace("j := i;", "j := k;"),
            original(1758).replace("j := lower(i)", "j := i"),
        ):
            row, = typed(args.binary, path, [source], EMPTY)
            check(args, path, [source, row["canonical"]], None)
        multi = definition("r anycompatiblerange", "anycompatiblemultirange", "pg_catalog.multirange(r)")
        row, = typed(args.binary, path, [multi], EMPTY)
        boundary = [multi, row["canonical"]]
        check(args, path, boundary, None)
    pin = digest(encoded((SETUP, COMPILATION, inputs, boundary)))
    require(pin == REVIEWED, ("changed PL/pgSQL constructor probes", pin))
    with local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        for stmt in SETUP:
            db.execute(stmt)
        for form in boundary:
            validator_boundary(db, form)
        for line, forms, name, _, calls in inputs:
            if line in COMPILATION:
                for form in forms:
                    deferred_descriptor(db, form, COMPILATION[line])
            left, right = (compare(db, form, name, calls) for form in forms)
            require(left == right, (forms, left, right))
            results.extend((left, right))
    outcomes = digest(encoded(results))
    print("PL/pgSQL constructors", len(inputs), "definitions", sum(map(len, results)), "calls including",
          sum(isinstance(v, str) for group in results for v in group), "resolution errors plus 6 compilation and 4 validator controls", pin, outcomes)
    require(outcomes == OUTCOMES, "changed PL/pgSQL constructor outcomes")


if __name__ == "__main__":
    main()
