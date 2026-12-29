#!/usr/bin/env python3
"""Native checks for SQL array edits, text conversions and caller-described scans."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_containers_cli import check_invocation, verify_body, wire

# Declaration occurrences in the independent SQL body replay, zero based.
X, Y = ["input", 1], ["input", 2]
APPEND = ["append", Y, 1]
PREPEND = ["prepend", X, 2]
FRAMES = {
    118: [["concat", APPEND, APPEND]],
    220: [PREPEND, ["array", ["input", 3], ["input", 4]]],
    229: [APPEND], 237: [APPEND],
    240: [["array_to_string", 2, 1]], 241: [PREPEND],
    250: [["prefixText", "Hello, ", 1]], 271: [["concat", ["array", X], Y]],
    340: [["indexed", 1]], 341: [["indexed", 1]],
    424: [["quote", 1, "", "*", 2]], 425: [["quote", 1, "", "+", 2]],
    426: [["quote", 1, None, "-", 2]], 427: [["quote", 1, None, "*", 2]],
    428: [["quote", 1, None, "+", 2]], 429: [["quote", 1, None, "-", 2]],
}
STRICT = {240, 241, 340, 427, 428, 429}


def check_frames(doc, tier, tokens, strict=None):
    indexed = tokens[0][0] == "indexed"
    pending = check_invocation(doc, tier, caller_record=indexed)
    proof = pending["staticContract"]
    require(("caller-record-descriptor" in proof["obligations"]) == indexed, proof)
    if indexed:
        scope = "indexed-record"
        require(proof["rule"] == "guarded" and proof["setReturning"] and
                [proof["derivation"]["operation"]] == tokens, proof)
    else:
        scope = ("stock-text-conversions" if tokens[0][0] in ("quote", "array_to_string", "prefixText")
                 else "ordinary-vectors")
        require(proof["rule"] == "container" and proof["derivation"]["operations"] == tokens, proof)
    # Neighboring checks receive only tokens. The two versions of
    # array_to_set have identical tokens and opposite strictness.
    if strict is None:
        strict = doc["polymorphicFrames"]["strict"]
        require(isinstance(strict, bool) and strict in {k in STRICT for k, ops in FRAMES.items() if tokens == ops}, doc)
    require(proof["routineKind"] == "function" and doc["polymorphicFrames"] == dict(
        scope=scope, strict=strict, inputs=[a["type"] for a in proof["inputs"]],
        setReturning=proof["setReturning"], outputs=proof["resultTypes"], callerRecord=indexed,
        operations=tokens), (doc, tokens))
    return pending


def check_pinned(k):
    def check(doc, tier, tokens, strict):
        pending = check_frames(doc, tier, tokens, strict)
        proof = pending["staticContract"]
        supplied = set(proof["obligations"])
        expected = {"registered-declaration", "resolved-input-types"}
        if k != 271:
            expected.add("simple-family-oid")
        if k in (220, 271):
            expected.add("common-type-coercions")
        if k in (240, 241):
            expected.add("packed-variadic")
        if k == 250:
            expected.add("default-or-supplied")
        expected.add("caller-record-descriptor" if k in (340, 341) else "stock-container-operations")
        require(supplied == expected and proof["setReturning"] == (k in (118, 340, 341)), (k, proof))
        return pending

    return check


def literal(value):
    if value is None:
        return "NULL::text"
    return "$expected$" + value + "$expected$::text"


def quoted(value):
    if value is None:
        return "NULL"
    return ("E" if "\\" in value else "") + "'" + value.replace("\\", "\\\\").replace("'", "''") + "'"


def examples(k):
    """Compare result OIDs and encoded cells, including array bounds and NULLs."""
    if k in (118, 229, 237):
        name = {118: "double_append", 229: "tfp", 237: "first_el_transfn"}[k]
        for args, single, twice in [
            ("ARRAY[1,2],3", "ARRAY[1,2,3]", "ARRAY[1,2,3,1,2,3]"),
            ("NULL::int[],NULL::int", "ARRAY[NULL::int]", "ARRAY[NULL,NULL]::int[]"),
            ("'{}'::bigint[],2::bigint", "ARRAY[2::bigint]", "ARRAY[2,2]::bigint[]"),
            ("'[-2:-1]={4,NULL}'::int[],9", "'[-2:0]={4,NULL,9}'::int[]", "'[-2:3]={4,NULL,9,4,NULL,9}'::int[]"),
            ("ARRAY[TRUE],NULL::boolean", "ARRAY[TRUE,NULL]", "ARRAY[TRUE,NULL,TRUE,NULL]"),
            ("ARRAY['x'], 'a'::text", "ARRAY['x','a']", "ARRAY['x','a','x','a']"),
        ]:
            yield f"SELECT * FROM public.{name}({args})", "SELECT " + (twice if k == 118 else single)
    elif k == 220:
        for args, result in [
            ("4,'[0:1]={3,5}'::int[],4::int2,9::int8", "'[0:2]={4,3,5}'::int[],ARRAY[4,9]::int8[]"),
            ("NULL::int,NULL::int[],3,6", "ARRAY[NULL::int],ARRAY[3,6]"),
            ("'z'::text,ARRAY['a',NULL],true,false", "ARRAY['z','a',NULL],ARRAY[TRUE,FALSE]"),
            ("true,'{}'::bool[],NULL::text,'x'::text", "ARRAY[true],ARRAY[NULL,'x']"),
        ]:
            yield f"SELECT * FROM public.polyf({args})", "SELECT " + result
    elif k == 240:
        for args, result in [
            ("'-',1,2,NULL::int,3", "1-2-3"),
            ("',',VARIADIC array[true,NULL,false]", "t,f"),
            ("NULL::text, VARIADIC ARRAY[1,2]", None),
            ("',',VARIADIC NULL::int[]", None),
            ("':',VARIADIC ARRAY[NULL,NULL]::int[]", ""),
            ("':',VARIADIC '{}'::int[]", ""),
            ("';',VARIADIC ARRAY[[7,8],[4,5]]", "7;8;4;5"),
            ("'/',VARIADIC '[0:1][-3:-2]={{1,2},{NULL,4}}'::int[]", "1/2/4"),
            ("'!',VARIADIC ARRAY['é',NULL,'','漢']", "é!!漢"),
        ]:
            yield f"SELECT public.concat({args})", "SELECT " + literal(result)
    elif k == 241:
        for args, result in [
            ("3,4,5", "ARRAY[3,4,5]"),
            ("5,VARIADIC '[0:1]={2,1}'::int[]", "'[0:2]={5,2,1}'::int[]"),
            ("true,VARIADIC '{}'::boolean[]", "ARRAY[TRUE]"),
            ("NULL::text,'a'::text", "NULL::text[]"),
            ("'x'::text,VARIADIC NULL::text[]", "NULL::text[]"),
            ("'x'::text,VARIADIC ARRAY[NULL::text]", "ARRAY['x',NULL]"),
            ("NULL::int,VARIADIC ARRAY[[1,2]]", "NULL::int[]"),
        ]:
            yield f"SELECT public.formarray({args})", "SELECT " + result
    elif k == 250:
        for arg, val in [("", "World"), ("true", "true"), ("false", "false"), ("'café'::text", "café"),
                         ("42", "42"), ("NULL::text", None), ("NULL::int", None), ("1.20::numeric", "1.20")]:
            yield f"SELECT public.dfunc({arg})", "SELECT " + literal(None if val is None else "Hello, " + val)
    elif k == 271:
        for args, result in [
            ("5, ARRAY[2::smallint]", "ARRAY[5,2]"),
            ("1::smallint,'[0:1]={3,5}'::int8[]", "ARRAY[1,3,5]::int8[]"),
            ("NULL::text,NULL::text[]", "ARRAY[NULL::text]"),
            ("true,'{}'::boolean[]", "ARRAY[true]"),
            ("2.5::numeric,ARRAY[3,NULL]", "ARRAY[2.5,3,NULL]::numeric[]"),
            # Outside the vector proof. A one-cell row can concatenate
            # with a matrix whose inner dimension also has width one.
            ("4,ARRAY[[1],[2]]", "ARRAY[[4],[1],[2]]"),
        ]:
            yield f"SELECT public.anyctest({args})", "SELECT " + result
    elif k in (340, 341):
        for arg, typ, result in [
            ("NULL::integer[]", "integer", "SELECT 1,2 WHERE false"),
            ("'{}'::integer[]", "integer", "SELECT 1,2 WHERE false"),
            ("'[-2:0]={8,NULL,4}'::int[]", "integer", "VALUES (-2,8),(-1,NULL),(0,4)"),
            ("ARRAY[true,false]", "boolean", "VALUES (1,true),(2,false)"),
            ("ARRAY['é',NULL,'漢']", "text", "VALUES (1,'é'),(2,NULL),(3,'漢')"),
            ("ARRAY[[1,2],[3,4]]", "integer", "VALUES (1,NULL::int),(2,NULL::int)"),
            ("'[0:1][2:3]={{1,2},{3,4}}'::int[]", "integer", "VALUES (0,NULL::int),(1,NULL::int)"),
            ("ARRAY[[[1,2]],[[4,5]]]", "integer", "VALUES (1,NULL::int),(2,NULL::int)"),
            # PostgreSQL can coerce a descriptor outside the exact proof.
            ("ARRAY[7]", "text", "VALUES (1,'7'::text)"),
        ]:
            yield f"SELECT * FROM public.array_to_set({arg}) AS t(i int, v {typ}) ORDER BY i", result
    else:
        require(424 <= k <= 429, k)
        name = ("logging_" + ("sfunc", "msfunc", "minvfunc")[(k-424) % 3] +
                ("_strict" if k >= 427 else "_nonstrict"))
        sep = "*+-"[(k-424) % 3]
        for prefix in (None, "s"):
            for arg, text in [("NULL::int", None), ("false", "false"), ("2.00::numeric", "2.00"),
                              ("$v$a\\b'c$v$::text", "a\\b'c"), ("''::text", ""), ("'漢'::text", "漢")]:
                start = "" if prefix is None and k in (424, 425) else prefix
                expected = (None if start is None or (text is None and k >= 427)
                            else start + sep + quoted(text))
                yield f"SELECT public.{name}({literal(prefix)},{arg})", "SELECT " + literal(expected)


FAILURES = {
    118: [("SELECT * FROM public.double_append(ARRAY[[1,2]],3)", "22000")],
    220: [("SELECT * FROM public.polyf(1,ARRAY[[2,3]],3,4)", "22000")],
    229: [("SELECT public.tfp(ARRAY[[1,2]],5)", "22000")],
    237: [("SELECT public.first_el_transfn(ARRAY[[1,2]],5)", "22000")],
    241: [("SELECT public.formarray(5,VARIADIC ARRAY[[1,2]])", "22000")],
    271: [("SELECT public.anyctest(4,ARRAY[[1,2]])", "2202E"),
          ("SELECT public.anyctest(4,ARRAY[[[1],[2]]])", "2202E")],
    **{k: [("SELECT * FROM public.array_to_set(ARRAY[7])", "42601"),
           ("SELECT * FROM public.array_to_set(ARRAY[1]) AS d(i integer)", "42P13")]
       for k in (340, 341)},
}


def native(db, sql, k):
    import psycopg
    calls = list(examples(k))
    with db.transaction(force_rollback=True):
        db.execute(sql)
        for query, expected in calls:
            actual, wanted = wire(db, query), wire(db, expected)
            require(actual == wanted, (sql, query, expected, actual, wanted))
        for query, code in FAILURES.get(k, ()):
            try:
                with db.transaction(force_rollback=True):
                    db.execute(query)
            except psycopg.Error as error:
                require(error.sqlstate == code, (query, code, error))
            else:
                raise AssertionError(query)
    return len(calls)


def stock_bindings(binary, path, db, source, item, operation):
    """A finite set of stock calls is separate from a symbolic frame proof."""
    from check_domain_production_pairs_cli import typed
    from check_initial_control_bodies_cli import proof, registered, tiers
    from check_sql_polymorphic_families_cli import command, literal as sample, observe, vectors

    for sql in (source, item["canonical"]):
        # An open environment still needs an actual caller.
        abstract, = typed(binary, path, [sql], dict(tables=[], rawModeVariables=["x"]))
        prior = abstract["static"]
        require(prior["status"] == "unsupported" and prior["evidence"] == "none"
                and prior["diagnostic"]["code"] == "routine_polymorphic_invocation"
                and "bodyAssurance" not in prior and "polymorphicFrames" not in prior, prior)
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=True)
            proc = registered(db)
        record = operation != "null-replacement"
        require(proc["args"] == ([2277] if record else [2277, 25]) and proc["setResult"] == record
                and proc["result"] == (2249 if record else 25), proc)
        calls = vectors(proc, False)
        require(len(calls) == 7, proc)
        for call in calls:
            elem = sample(call["types"][0].removesuffix("[]"))
            value = wire(db, "SELECT " + elem)[1][0][0].decode()
            if record:
                query = command(proc, call)
                fields = [[c["name"], c["type"]] for c in call["expectedRecord"]]
                if operation == "dimension-two":
                    # A single subscript on a matrix produces a NULL scalar.
                    arg = sample(call["types"][0])
                    query = query.replace(arg, f"ARRAY[{arg},{arg}]")
                    rows = [["1", None], ["2", None]]
                else:
                    rows = [["2", value]]
            else:
                query = f"SELECT public.example(ARRAY[{elem},NULL,{elem}], '|'::text)"
                fields, rows = [["example", "text"]], [[value + "|?|" + value]]
            observed = observe(db, sql, query)
            require(observed == dict(sqlstate="00000", fields=fields, rows=rows), (query, observed, rows))

        analysis = dict(broadVectors=calls, broadDecisions=dict(
            count=len(calls), validCount=len(calls), accepted=calls, refutations=[]))
        for schema in (None, {"tables": []}):
            row, = typed(binary, path, [sql], schema)
            require(row["ast"] == item["ast"] and row["canonical"] == item["canonical"], sql)
            result = row["static"]
            proof(result, "sql-creation", "sqlean-pg16-language-routines-v0.1")
            require(result["outputRoutine"] == proc and "polymorphicFrames" not in result, result)
            body = result["bodyAssurance"]
            proof(body, "sql-body", "sqlean-pg16-routine-body-v0.1")
            require(body["priorDiagnostic"] == prior["diagnostic"] and "polymorphicFrames" not in body
                    and body["controlBody"] == dict(rule="stock-bindings", analysis=analysis), body)
            if schema is None:
                require(all(body["polymorphicFamily"][k] == v for k, v in analysis.items()), body)
            else:
                require(result["priorDiagnostic"] == prior["diagnostic"] and "polymorphicFamily" not in body,
                        result)
                if sql == source:
                    require(result == item["static"], item)
            tiers(binary, path if schema else None, sql, result)


def controls(args, path, db):
    from check_domain_production_pairs_cli import typed
    from check_sql_polymorphic_families_cli import assurance

    def body(types, expression):
        return f"CREATE FUNCTION example{types} LANGUAGE sql AS $$SELECT {expression}$$"

    vector = "(anyarray,anyelement) RETURNS anyarray"
    scan = "(anyarray) RETURNS SETOF record"
    # Formerly deferred append and indexed-record controls. Require
    # the exact operation and preserve the guarded invocation proof.
    append = body(vector, "$1 || $2")
    accepted = [
        (append, [APPEND]),
        (body(scan, "i,$1[i] FROM generate_subscripts($1,1) g(i)"), [["indexed", 1]]),
        (body(vector, "pg_catalog.array_append($1,$2)"), [APPEND]),
        (body("(anyarray,text) RETURNS text", "pg_catalog.array_to_string($1,$2)"), [["array_to_string", 1, 2]]),
        (body("(anyelement) RETURNS text", "'v=' || $1::text"), [["prefixText", "v=", 1]]),
        (body("(text,anyelement) RETURNS text", "$1 || '.' || quote_nullable($2)"), [["quote", 1, None, ".", 2]]),
    ]
    for source, tokens in accepted:
        row, = typed(args.binary, path, [source], {"tables": []})
        for sql in (source, row["canonical"]):
            for tier in ("checked", "contract"):
                doc = assurance(args.binary, sql, tier, path)
                if args.baseline:
                    require(doc["status"] == "unsupported", (sql, doc))
                else:
                    check_frames(doc, tier, tokens, strict=False)
    stock = {
        body("(anyarray,text) RETURNS text", "array_to_string($1,$2,'?')"): "null-replacement",
        body(scan, "i,$1[i] FROM generate_subscripts($1,2) g(i)"): "dimension-two",
        body(scan, "i,$1[i] FROM generate_subscripts($1,1) g(i) WHERE i=2"): "filtered",
    }
    outside_frames = [
        body(vector, "$1 || $3"), body(vector, "$1 || $2 FROM missing"),
        body(vector, "other.array_append($1,$2)"),
        body("(anyarray,anycompatible) RETURNS anyarray", "array_append($1,$2)"),
        *stock,
        body("(anyarray,text) RETURNS text", "array_to_string($1,$1)"),
        body("(text,anyelement) RETURNS text", "$1 || '.' || other.quote_nullable($2)"),
        body("(anyarray,anyarray) RETURNS SETOF record", "i,$1[i] FROM generate_subscripts($2,1) g(i)"),
    ]
    from sql_family_context import missing_relation
    items = typed(args.binary, path, outside_frames, {"tables": []})
    for source, row in zip(outside_frames, items, strict=True):
        doc = row["static"]
        require("polymorphicFrames" not in doc, row)
        if not args.baseline and source in stock:
            stock_bindings(args.binary, path, db, source, row, stock[source])
            continue
        if not args.baseline and source == body(vector, "$1 || $2 FROM missing"):
            doc = missing_relation(doc, "missing")
        require(doc["status"] == "unsupported", row)
    for snapshot in (dict(tables=[dict(name="t", columns=[dict(name="a", type="int")])]),
                     dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[]))):
        item, = typed(args.binary, path, [append], snapshot)
        require(item["static"]["status"] == "unsupported" and "polymorphicFrames" not in item["static"], item)

    # Supplying concrete arguments uses the existing resolution path,
    # including the missing descriptor for an anonymous record result.
    for sql, args_types, expected in [(append, ["integer[]", "integer"], "valid"),
                                      (accepted[1][0], ["integer[]"], "unsupported")]:
        item, = typed(args.binary, path, [sql], dict(tables=[], routineInvocationTypes=args_types))
        result = item["static"]
        require(result["status"] == expected and "polymorphicFrames" not in result and
                "invocationAssurance" not in result, (sql, result))


def main():
    from check_initial_database_transitions_cli import local_cluster
    from check_sql_signature_obligations_cli import pinned

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    source = dict(zip(*pinned(), strict=True))
    reference = json.loads((ROOT / "docs/corpus/typed-coverage-v0.37/sql-source-bodies.json").read_text())
    calls = 0
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        controls(args, path, db)
        for k, tokens in FRAMES.items():
            calls += verify_body(args, path, db, k, source[k], tokens, reference["definitions"][k],
                                 check=check_pinned(k), field="polymorphicFrames", strict=k in STRICT, replay=native)
    require(len(FRAMES) == 16 and calls == 142 and sum(map(len, FAILURES.values())) == 11, calls)
    print("SQL polymorphic frames", "baseline unsupported" if args.baseline else "valid bodies",
          "16 source declarations, 142 successful calls and 11 errors per spelling, 20 controls")


if __name__ == "__main__":
    main()
