#!/usr/bin/env python3
"""Compare parametric PL/pgSQL RETURN judgments with resolved PostgreSQL 16.15 calls."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_body_corpus import statements
from check_plpgsql_polymorphic_entry_cli import PINS
from check_plpgsql_source_bodies import SOURCES
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

EMPTY = {"tables": []}
ARRAYS = [
    "NULL::integer[]", "ARRAY[]::integer[]", "ARRAY[NULL::int]", "ARRAY['x'::text]",
    "'[-2:1]={4,3,2,1}'::integer[]", "'[2:3]={1,2}'::integer[]",
    "ARRAY[ROW(12,'x')::pair]", "ARRAY[NULL::pair]", "ARRAY['red'::color]",
    "ARRAY[9]::nn[]", "ARRAY[]::nn[]", "'0 1'::oidvector", "'3 4'::int2vector",
    *("array_fill(42, ARRAY[" + ",".join(["1"] * rank) + "])" for rank in range(1, 7)),
]
RANGES = ["NULL::int4range", "'empty'::int4range", "'[1,9)'::int4range", "'(,7)'::int4range"]
SCALARS = ["NULL::int", "NULL::pair", "17", "'red'::color", "ROW(NULL,NULL)::pair",
           "ARRAY[NULL::integer]", "'empty'::int8range"]
PIN = "d9b7a7df9d148ab9f19d65660b9ba39996ca22d0e9ca5180f60ea1234eae98c3"
OBSERVED = "ff3d2ebca48d0646a9bcb62e18bd8373d3320a749adae1cfbb7733ab8b2c9005"


def original(line):
    source, proof, _ = PINS[line]
    sql, = [s for _, i, s in statements((SOURCES / source).read_text()) if i == line]
    require(digest(sql.encode()) == proof, (line, sql))
    return sql


def definition(arguments, result, expr, strict=False):
    attr = "STRICT " if strict else ""
    return (f"CREATE FUNCTION project({arguments}) RETURNS {result} {attr}LANGUAGE plpgsql "
            f"AS $$ BEGIN RETURN {expr}; END; $$")


def cases():
    yield 1584, original(1584), "f1", ["anyarray"], "anyelement", ["index", 1, 1], False, [
        (a, f"({a})[1]") for a in ARRAYS]
    yield 1595, original(1595), "f1", ["anyarray"], "anyarray", ["input", 1], False, [(a, a) for a in ARRAYS]
    yield 1647, original(1647), "f1", ["anycompatiblerange", "anycompatiblearray"], "anycompatiblerange", [
        "input", 1], False, [(a + ", ARRAY[1]", a) for a in RANGES] + [
            ("'[1,2)'::numrange, ARRAY[9]", "'[1,2)'::numrange"), ("'[1,2)'::int4range, ARRAY[1.5]", "42883")]
    # SQL NULL and an all-NULL composite are distinct at strict dispatch.
    yield 1202, original(1202), "leakproof", ["anyelement"], "boolean", ["boolean", True], True, [
        (a, "NULL::boolean" if a.startswith("NULL::") else "true") for a in SCALARS]
    yield 0, definition("anyarray", "anyelement", "$1[0]"), "project", ["anyarray"], "anyelement", [
        "index", 1, 0], False, [(a, f"({a})[0]") for a in ARRAYS]
    yield 0, definition("x anyarray, y anyarray", "anyarray", "y", True), "project", [
        "anyarray", "anyarray"], "anyarray", ["input", 2], True, [
            ("NULL::integer[], ARRAY[1]", "NULL::integer[]"),
            ("ARRAY[NULL::int], ARRAY[[1,2],[3,4]]", "ARRAY[[1,2],[3,4]]"),
            ("ARRAY[2], NULL::integer[]", "NULL::integer[]")]
    yield 0, definition("anycompatible, anycompatible", "anycompatible", "$1"), "project", [
        "anycompatible", "anycompatible"], "anycompatible", ["input", 1], False, [
            ("1,2::bigint", "1::bigint"), ("NULL::int,2.5", "NULL::numeric"),
            ("4::smallint,3::integer", "4::integer")]
    yield 0, definition("x anyrange", "anyrange", "x"), "project", ["anyrange"], "anyrange", [
        "input", 1], False, [(a, a) for a in RANGES]
    yield 0, definition("anymultirange", "anymultirange", "$1"), "project", [
        "anymultirange"], "anymultirange", ["input", 1], False, [
            (a, a) for a in ("NULL::int4multirange", "'{}'::int4multirange", "'{[1,3),[4,6)}'::int4multirange")]
    yield 0, definition("anyelement", "boolean", "false"), "project", ["anyelement"], "boolean", [
        "boolean", False], False, [(a, "false") for a in SCALARS]


def check(args, path, forms, fact):
    from check_plpgsql_creation_actions_cli import check_registration
    left, right = typed(args.binary, path, forms, EMPTY)
    require(left["ast"] == right["ast"] and left["static"] == right["static"] and
            left["canonical"] == right["canonical"] == forms[1], forms)
    for form in forms:
        for tier, status, evidence in (("contract", "valid", "declarative-derivation"),
                                       ("checked", "checked", "checker-acceptance")):
            result = assurance(args.binary, form, tier, path)
            creation = result.pop("creationAssurance")
            if args.baseline:
                require(creation["stage"] == "plpgsql-creation" and creation["status"] == "unsupported", creation)
            else:
                check_registration(args.binary, EMPTY, form, creation)
            require(result["stage"] == "plpgsql-body", (form, result, creation))
            if tier == "contract":
                require(dict(creation, bodyAssurance=result) == left["static"], (form, result))
            if args.baseline or fact is None:
                if "bodyContext" in result:
                    from plpgsql_body_context import symbolic_body
                    require(result["bodyContext"]["kind"] == "plpgsql-polymorphic", result)
                    result = symbolic_body(result)
                require(result["status"] == "unsupported" and "polymorphicReturn" not in result and
                        result["diagnostic"]["code"] == "routine_polymorphic_invocation", (form, result))
            else:
                require(result["status"] == status and result["evidence"] == evidence and
                        result.get("diagnostic") is None and "staticContract" not in result and
                        "routineOutputColumns" not in result and result["externalConditions"] and
                        result["polymorphicReturn"] == fact, (form, result))


def observe(db, sql, name, calls):
    def value(expr):
        return db.execute(f"SELECT pg_typeof(v)::text, v::text FROM (SELECT {expr} AS v) q").fetchone()

    results = []
    with db.transaction(force_rollback=True):
        db.execute(sql)
        for arguments, direct in calls:
            try:
                with db.transaction(force_rollback=True):
                    actual = value(f"{name}({arguments})")
            except psycopg.Error as exc:
                actual = exc.sqlstate
            expected = direct if direct == "42883" else value(direct)
            require(actual == expected, (sql, arguments, actual, expected))
            results.append(actual)
    return results


def check_notice(db, form):
    messages = []

    def receive(diag):
        messages.append((diag.sqlstate, diag.message_primary))

    with db.transaction(force_rollback=True):
        db.execute(form)
        db.add_notice_handler(receive)
        try:
            for argument, message in (("2", "2"), ("NULL::int", "<NULL>")):
                messages.clear()
                require(db.execute(f"SELECT project({argument})").fetchone() == (True,), form)
                require(messages == [("00000", message)], (form, messages))
        finally:
            db.remove_notice_handler(receive)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    inputs, observed = [], []
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        for line, source, name, inputs_, result, operation, strict, calls in cases():
            original_row, = typed(args.binary, path, [source], EMPTY)
            forms = [source, original_row["canonical"]]
            if line:
                require(digest(forms[1].removesuffix(";").encode()) == PINS[line][2], (line, forms))
            fact = dict(stage="function-invocation", scope="all-resolved-calls", inputs=inputs_,
                        result=result, operation=operation, strict=strict)
            check(args, path, forms, fact)
            inputs.append((line, forms, name, fact, calls))
        for source in (
            definition("x anyelement", "anyelement", "x + 1"),
            definition("x anyarray", "anyelement", "x[missing]"),
            definition("x anyarray", "anyelement", "x[1][1]"),
            definition("x anyarray", "anyarray", "x[1]"),
            definition("x anyarray, y anycompatiblearray", "anycompatiblearray", "x"),
            definition("x anyelement", "boolean", "true").replace("RETURN ", "RAISE NOTICE '% %', x, x; RETURN "),
        ):
            row, = typed(args.binary, path, [source], EMPTY)
            check(args, path, [source, row["canonical"]], None)
        notice = definition("x anyelement", "boolean", "true").replace("RETURN ", "RAISE NOTICE '%', x; RETURN ")
        row, = typed(args.binary, path, [notice], EMPTY)
        notice_forms = [notice, row["canonical"]]
        check(args, path, notice_forms, dict(stage="function-invocation", scope="all-resolved-calls",
              inputs=["anyelement"], result="boolean", operation=["notice", "", 1, "", True], strict=False))
    given = digest(encoded(inputs))
    require(given == PIN, ("changed PL/pgSQL RETURN probes", given))
    with local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        db.execute("CREATE TYPE pair AS (a int, b text)")
        db.execute("CREATE TYPE color AS ENUM ('red','green')")
        db.execute("CREATE DOMAIN nn AS int NOT NULL")
        for form in notice_forms:
            check_notice(db, form)
        for _, forms, name, _, calls in inputs:
            left, right = (observe(db, form, name, calls) for form in forms)
            require(left == right, (forms, left, right))
            observed.extend((left, right))
    outcomes = digest(encoded(observed))
    print("PL/pgSQL direct return", len(inputs), "definitions", sum(map(len, observed)),
          "calls including resolution controls", given, outcomes)
    require(outcomes == OBSERVED, "changed PL/pgSQL RETURN outcomes")


if __name__ == "__main__":
    main()
