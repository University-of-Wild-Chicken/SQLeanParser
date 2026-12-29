#!/usr/bin/env python3
"""Check PostgreSQL 16.15 operator profiles and separately exercise concrete callers."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_containers_cli import check_invocation, verify_body, wire

# Zero-based declaration occurrences in the pinned SQL body comparison.
X, Y, Z = ["input", 1], ["input", 2], ["input", 3]
A, B = ["index", 1, 1], ["index", 2, 1]
L, H, ML, MH = [[tag, 1] for tag in ("lower", "upper", "multiLower", "multiUpper")]
OPERATORS = {
    **{k: [["leastMin", X, 2]] for k in (11, 62, 63)},
    61: [["least", X, Y]], 142: [["assign", X, 1]], 160: [["distinct", False, X, Y]],
    185: [["sum", A, ["multiLower", 2]]], 188: [["sum", ML, MH]], 189: [["sum", MH, B]],
    190: [["sum", A, ["multiLower", 2]]], 191: [["sum", L, ["multiLower", 2]]],
    207: [["offset", X, 1]], 208: [["offsets", X, 1, X, 2]], 233: [["sum", X, Y, Z]],
    239: [["min", 1]], 269: [["greatest", X, Y]],
    273: [["sum", L, ["upper", 2]]], 276: [["sum", ML, ["multiUpper", 2]]],
    358: [["sum", A, ["lower", 2]]], 361: [["sum", L, H]], 362: [["sum", H, B]],
    363: [["sum", A, ["lower", 2]]],
}
NUMBERS = ["int2", "int4", "int8", "numeric", "float4", "float8"]
RANGES = {"int4": "int4", "int8": "int8", "numeric": "num"}
ORDERED = NUMBERS + ["text", "date"]
OFFSETS = ["int4", "int8", "numeric", "float8", "date"]


def expected_types(operation, inputs):
    tag = operation[0]
    if tag == "sum":
        return list(RANGES) if any("range" in t for t in inputs) else NUMBERS
    if tag in ("offset", "offsets"):
        return OFFSETS
    if tag in ("min", "leastMin", "greatestMin"):
        return ORDERED
    if tag == "assign":
        return NUMBERS + ["text"]
    require(tag in ("least", "greatest", "distinct"), tag)
    return ORDERED + ["bool"]


def check_operators(doc, tier, tokens, strict=None):
    pending = check_invocation(doc, tier)
    proof = pending["staticContract"]
    op, = tokens
    inputs = [arg["type"] for arg in proof["inputs"]]
    require(proof["rule"] == "guarded" and proof["derivation"]["operation"] == op, (proof, op))
    if strict is None:
        strict = proof["specialization"]["routine"] in ("sum3", "myleast")
    require(doc["polymorphicOperators"] == dict(
        scope="stock-operator-bindings", strict=strict, procedure=proof["routineKind"] == "procedure",
        setReturning=proof["setReturning"], compatible=proof["derivation"]["compatible"],
        operation=op, elementTypes=expected_types(op, inputs), inputs=inputs, outputs=proof["resultTypes"]),
        (doc, tokens))
    return pending


def examples(k):
    """Pair each native call with independently specified literals and OIDs."""
    if k in (11, 61, 62, 63, 160, 239, 269):
        for ty in ORDERED + (["bool"] if k in (61, 160, 269) else []):
            a, b = {"date": ("'2020-01-01'", "'2020-02-03'"), "bool": ("false", "true"),
                    "text": ("'AA'", "'BB'")}.get(ty, ("2", "9"))
            x, y = f"{a}::{ty}", f"{b}::{ty}"
            if k == 61:
                yield f"SELECT public.least_accum({y},{x})", f"SELECT {x}"
            elif k == 269:
                yield f"SELECT public.anyctest({x},{y})", f"SELECT {y}"
            elif k == 160:
                yield f"SELECT public.sql_is_distinct_from({y},{x})", "SELECT true"
            elif k == 239:
                yield f"SELECT public.myleast({y},NULL::{ty},{x})", f"SELECT {x}"
            else:
                name = "cleast_accum" if k == 63 else "least_accum"
                yield f"SELECT public.{name}({y},VARIADIC ARRAY[{y},NULL,{x}])", f"SELECT {x}"
        if k in (11, 62, 63):
            name = "cleast_accum" if k == 63 else "least_accum"
            for array in ("ARRAY[[1,2],[3,4]]", "ARRAY[NULL::int]", "'{}'::int[]", "NULL::int[]"):
                yield f"SELECT public.{name}(12,VARIADIC {array})", "SELECT 12"
            yield f"SELECT public.{name}(NULL::int,VARIADIC '[0:2]={{6,3,5}}'::int[])", "SELECT 3"
        if k == 239:
            for array in ("ARRAY[[1,2],[3,4]]", "'{}'::int[]", "NULL::int[]", "ARRAY[NULL::int]"):
                yield f"SELECT public.myleast(VARIADIC {array})", "SELECT NULL::int"
            yield "SELECT public.myleast(VARIADIC '[-2:0]={3,2,1}'::int[])", "SELECT 1"
        if k == 61:
            yield "SELECT public.least_accum(NULL::int2,7::int8)", "SELECT 7::int8"
        if k == 269:
            yield "SELECT public.anyctest(7::int8,NULL::numeric)", "SELECT 7::numeric"
        if k == 160:
            for x, y, expected in (("NULL", "NULL", "false"), ("1", "NULL", "true"), ("2", "2", "false")):
                yield f"SELECT public.sql_is_distinct_from({x}::int,{y}::int)", f"SELECT {expected}"
    elif k == 142:
        for ty in NUMBERS + ["text"]:
            yield f"CALL public.ptest6c('3'::{ty}, NULL::{ty})", f"SELECT '3'::{ty},'1'::{ty}"
    elif k in (207, 208):
        for ty in OFFSETS:
            x, y, z = ("'2020-02-28'", "'2020-02-29'", "'2020-03-01'") if ty == "date" else (2, 3, 4)
            value = f"{y}::{ty}" if k == 207 else f"ARRAY[{y}::{ty},{z}::{ty}]"
            yield f"SELECT public.polyf({x}::{ty})", f"SELECT {value}"
        value = "NULL::int" if k == 207 else "ARRAY[NULL,NULL]::int[]"
        yield "SELECT public.polyf(NULL::int)", f"SELECT {value}"
    elif k == 233:
        for ty in NUMBERS:
            yield f"SELECT public.sum3(6::{ty},3::{ty},(-1)::{ty})", f"SELECT 8::{ty}"
        yield "SELECT public.sum3(2147483647,1,NULL::int)", "SELECT NULL::int"
    else:
        for ty, stem in RANGES.items():
            a = f"ARRAY[6::{ty},9::{ty}]"
            r = f"'[2,8)'::{stem}range"
            m = f"'{{[2,5),[7,12)}}'::{stem}multirange"
            name, args, answer = {
                185: ("anyarray_anymultirange_func", f"{a},{m}", 8),
                188: ("range_add_bounds", m, 14),
                189: ("multirangetypes_sql", f"{m},{a}", 18),
                190: ("anycompatiblearray_anycompatiblemultirange_func", f"{a},{m}", 8),
                191: ("anycompatiblerange_anycompatiblemultirange_func", f"{r},{m}", 4),
                273: ("anyctest", f"{r},{r}", 10), 276: ("anyctest", f"{m},{m}", 14),
                358: ("anyarray_anyrange_func", f"{a},{r}", 8),
                361: ("range_add_bounds", r, 10), 362: ("rangetypes_sql", f"{r},{a}", 14),
                363: ("anycompatiblearray_anycompatiblerange_func", f"{a},{r}", 8),
            }[k]
            yield f"SELECT public.{name}({args})", f"SELECT {answer}::{ty}"
        if k in (188, 361):
            values = ("'{}'::int4multirange", "'{(,3)}'::int4multirange") if k == 188 else (
                "'empty'::int4range", "'[1,)'::int4range")
            for value in values:
                yield f"SELECT public.range_add_bounds({value})", "SELECT NULL::int"
        if k == 358:
            for arr, expected in (("ARRAY[[1,2],[3,4]]", "NULL::int"), ("'[0:1]={3,4}'::int[]", "6")):
                yield f"SELECT public.anyarray_anyrange_func({arr},'[2,6)'::int4range)", f"SELECT {expected}"


FAILURES = {
    11: [("SELECT public.least_accum(true,false)", "42883")],
    142: [("CALL public.ptest6c(true,false)", "42P13")],
    160: [("SELECT public.sql_is_distinct_from('1'::json,'2'::json)", "42883")],
    188: [("SELECT public.range_add_bounds('{[2147483640,2147483646)}'::int4multirange)", "22003")],
    207: [("SELECT public.polyf(2147483647)", "22003"), ("SELECT public.polyf('a'::text)", "42883")],
    208: [("SELECT public.polyf(2147483646)", "22003")],
    233: [("SELECT public.sum3(32767::int2,1::int2,(-1)::int2)", "22003"),
          ("SELECT public.sum3(0,1,2147483647)", "22003"),
          ("SELECT public.sum3(9223372036854775807,1::int8,(-1)::int8)", "22003")],
    239: [("SELECT public.myleast(true,false)", "42883")],
    361: [("SELECT public.range_add_bounds('[2020-01-01,2020-03-01)'::daterange)", "42883")],
}


def native(db, sql, k):
    import psycopg
    calls = list(examples(k))
    with db.transaction(force_rollback=True):
        db.execute(sql)
        for query, expected in calls:
            left, right = wire(db, query), wire(db, expected)
            require(left == right, (sql, query, expected, left, right))
        for query, code in FAILURES.get(k, []):
            try:
                with db.transaction(force_rollback=True):
                    db.execute(query)
            except psycopg.Error as error:
                require(error.sqlstate == code, (query, code, error))
            else:
                raise AssertionError(query)
    return len(calls)


def generator_names(args, path, db):
    """PostgreSQL clips names before deciding whether a generator shadows a parameter."""
    import psycopg
    from check_domain_production_pairs_cli import typed
    from check_sql_polymorphic_families_cli import assurance

    short = "x" * 63
    long = short + "z"
    wide = "x" * 62 + "é"
    cases = [
        (short, "g", "i", True),
        ("a", short, short, True),
        (short, "g", long, False),
        (short, long, "i", False),
        (long, "g", short, False),
        ("x" * 62, "g", wide, False),
    ]
    for param, alias, col, distinct in cases:
        sql = (f"CREATE FUNCTION shadow_test({param} anyelement, y anyarray) RETURNS anyelement "
               f"LANGUAGE sql AS 'SELECT least({param}, min($2[{col}])) "
               f"FROM generate_subscripts($2,1) {alias}({col})'")
        item, = typed(args.binary, path, [sql], {"tables": []})
        rendered = item["canonical"]
        again, = typed(args.binary, path, [rendered], {"tables": []})
        require(all(item[k] == again[k] for k in ("ast", "static", "canonical")), sql)
        for form in (sql, rendered):
            for tier in ("contract", "checked"):
                doc = assurance(args.binary, form, tier, path)
                if distinct and not args.baseline:
                    check_operators(doc, tier, [["leastMin", X, 2]], strict=False)
                else:
                    require(doc["status"] == "unsupported" and "polymorphicOperators" not in doc, (sql, doc))
            with db.transaction(force_rollback=True):
                db.execute(form)
                try:
                    row = db.execute("SELECT shadow_test(2, ARRAY[5,4])").fetchone()
                except psycopg.Error as error:
                    require(not distinct and error.sqlstate == "42803", (form, error))
                else:
                    require(distinct and row == (2,), (form, row))


def record_generator(binary, path, db, source, item):
    """A caller-supplied record descriptor is separate from the operator profile."""
    from check_domain_production_pairs_cli import typed
    from check_initial_control_bodies_cli import proof, registered, tiers
    from check_sql_polymorphic_families_cli import command, literal, observe, vectors

    for sql in (source, item["canonical"]):
        abstract, = typed(binary, path, [sql], dict(tables=[], rawModeVariables=["x"]))
        prior = abstract["static"]
        require(prior["status"] == "unsupported" and "bodyAssurance" not in prior
                and "polymorphicOperators" not in prior
                and prior["diagnostic"]["code"] == "routine_polymorphic_invocation", prior)
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=True)
            proc = registered(db)
        calls = vectors(proc, False)
        require(proc["args"] == [2277] and proc["result"] == 2249 and proc["setResult"]
                and len(calls) == 7, proc)
        for call in calls:
            arg = literal(call["types"][0])
            # Dimension two supplies two indices. A single subscript on the
            # resulting matrix produces a NULL scalar at each index.
            query = command(proc, call).replace(arg, f"ARRAY[{arg},{arg}]")
            obs = observe(db, sql, query)
            fields = [[c["name"], c["type"]] for c in call["expectedRecord"]]
            require(obs == dict(sqlstate="00000", fields=fields, rows=[["1", None], ["2", None]]),
                    (query, obs))
        analysis = dict(broadVectors=calls, broadDecisions=dict(
            count=7, validCount=7, accepted=calls, refutations=[]))
        for ctx in (None, {"tables": []}):
            doc, = typed(binary, path, [sql], ctx)
            require(doc["ast"] == item["ast"] and doc["canonical"] == item["canonical"], sql)
            result = doc["static"]
            proof(result, "sql-creation", "sqlean-pg16-language-routines-v0.1")
            require(result["outputRoutine"] == proc and "polymorphicOperators" not in result, result)
            body = result["bodyAssurance"]
            proof(body, "sql-body", "sqlean-pg16-routine-body-v0.1")
            require(("Analyze the stored SQL with exactly the listed stock argument types. "
                     "For anonymous record the caller supplies the displayed descriptor. "
                     "A scalar recordField denotes a single column x of that type. "
                     "The final SELECT supplies the result.") in body["externalConditions"], body)
            require(body["priorDiagnostic"] == prior["diagnostic"] and "polymorphicOperators" not in body
                    and body["controlBody"] == dict(rule="stock-bindings", analysis=analysis), body)
            if ctx is None:
                require(all(body["polymorphicFamily"][k] == v for k, v in analysis.items()), body)
            else:
                require(result["priorDiagnostic"] == prior["diagnostic"] and "polymorphicFamily" not in body,
                        result)
                if sql == source:
                    require(result == item["static"], item)
            tiers(binary, path if ctx else None, sql, result)


def controls(args, path, db):
    from check_domain_production_pairs_cli import typed

    def body(signature, expr):
        return f"CREATE FUNCTION example{signature} LANGUAGE sql AS 'SELECT {expr}'"

    scalar = "(anyelement) RETURNS anyelement"
    array = "(anyarray) RETURNS anyelement"
    # Previously negative tests for the projection and array subsets.
    double = body(scalar, "$1+$1")
    positives = [
        (double, ["sum", X, X]),
        (body(array, "$1[1]+1"), ["offset", A, 1]),
        (body(scalar, "$1+2147483647"), ["offset", X, 2147483647]),
        (body("(anyelement) RETURNS boolean", "$1 IS NOT DISTINCT FROM $1"), ["distinct", True, X, X]),
        (body("(anyelement,anyarray) RETURNS anyelement",
              "greatest($1,min($2[i])) FROM generate_subscripts($2,1) g(i)"), ["greatestMin", X, 2]),
    ]
    for sql, op in positives:
        item, = typed(args.binary, path, [sql], {"tables": []})
        if args.baseline:
            require(item["static"]["status"] == "unsupported", item)
        else:
            check_operators(item["static"], "contract", [op], strict=False)
    record = body("(anyarray) RETURNS SETOF record", "i,$1[i] FROM generate_subscripts($1,2) g(i)")
    negatives = [
        body(scalar, "$1+$2"), body(scalar, "$1+2147483648"), body(scalar, "$1+1 FROM missing"),
        body(scalar, "$1 + $1 + $1 + $1"), body(scalar, "$1 - $1"),
        body("(anyelement,anycompatible) RETURNS anyelement", "$1+$2"),
        body("(anyelement) RETURNS boolean", "$1+$1"),
        body(array, "min($1[i]) FROM generate_subscripts($1,2) g(i)"),
        body("(anyarray,anyarray) RETURNS anyelement", "min($1[i]) FROM generate_subscripts($2,1) g(i)"),
        body(array, "min($1[i]) FROM generate_subscripts($1,1) g(i) WHERE i>0"),
        body(array, "$1[1]+$1[2]+$1[3]+$1[4]"),
        record,
    ]
    from sql_family_context import missing_relation
    for source, item in zip(negatives, typed(args.binary, path, negatives, {"tables": []}), strict=True):
        doc = item["static"]
        require("polymorphicOperators" not in doc, item)
        if not args.baseline and source == record:
            record_generator(args.binary, path, db, source, item)
            continue
        if not args.baseline and source == body(scalar, "$1+1 FROM missing"):
            doc = missing_relation(doc, "missing")
        require(doc["status"] == "unsupported", item)
    for ctx in (dict(tables=[dict(name="t", columns=[dict(name="x", type="int")])]),
                dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[]))):
        item, = typed(args.binary, path, [double], ctx)
        require(item["static"]["status"] == "unsupported" and "polymorphicOperators" not in item["static"], item)
    item, = typed(args.binary, path, [double], dict(tables=[], routineInvocationTypes=["integer"]))
    require(item["static"]["status"] == "valid" and "polymorphicOperators" not in item["static"] and
            "invocationAssurance" not in item["static"], item)


def main():
    from check_initial_database_transitions_cli import local_cluster
    from check_sql_signature_obligations_cli import pinned

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--local-bin", type=Path, required=True)
    ap.add_argument("--baseline", action="store_true")
    args = ap.parse_args()
    source = dict(zip(*pinned(), strict=True))
    reference = json.loads((ROOT / "docs/corpus/typed-coverage-v0.37/sql-source-bodies.json").read_text())
    calls = 0
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        controls(args, path, db)
        generator_names(args, path, db)
        for k, tokens in OPERATORS.items():
            calls += verify_body(args, path, db, k, source[k], tokens, reference["definitions"][k],
                                 check=check_operators, field="polymorphicOperators",
                                 strict=k in (233, 239), replay=native)
    require(len(OPERATORS) == 22 and calls == 149 and sum(map(len, FAILURES.values())) == 12, calls)
    print("SQL polymorphic operators", "baseline unsupported" if args.baseline else "valid bodies",
          "22 source declarations, 149 successful calls and 12 errors per spelling, 26 controls")


if __name__ == "__main__":
    main()
