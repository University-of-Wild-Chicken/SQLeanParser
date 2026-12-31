#!/usr/bin/env python3
"""Check PostgreSQL SQL bodies with scalar arrays, subscripts, scans and linked ranges."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_postgresql_grammar_cli import require


# Independent symbolic program tokens in the 434 source declarations (zero based).
LO, HI, ML, MH = [[tag, 1] for tag in ("lower", "upper", "multiLower", "multiUpper")]
T, X, Y, Z = ["text", "foo"], ["input", 1], ["input", 2], ["input", 3]
EMBED, MERGE = ["multirange", 1], ["range_merge", 1]
BOUNDS = ["array", LO, HI]
CONTAINERS = {
    6: [["scan", 1]], 45: [["scan", 1]], 46: [["matrix", 1]],
    141: ["input:1", "array:1"], 194: [["array", MH], T], 195: [MERGE, T], 196: [EMBED, T], 197: [MH, X],
    209: [["index", 1, 1]], 212: [BOUNDS], 213: ["array:1,2"], 214: [["array", LO, HI, Y, Z]],
    215: [["array", ML, MH, Y, Z]], 221: [EMBED], 222: [ML], 223: [EMBED], 224: [MERGE], 225: [MERGE],
    226: [ML], 238: [["index", 1, 1]], 270: ["array:1,2"], 278: ["array:1,2"], 279: ["array:3,4"],
    **{k: ["input:1", "array:1,1"] for k in (326, 327, 328)},
    331: [LO, BOUNDS, X], 366: [BOUNDS, ["array", HI, LO]], 367: [["array", HI], T],
    368: [HI, X], 369: [LO, HI],
}


def check_invocation(doc, tier, *, caller_record=False):
    """Check the body and return the independent, still unresolved caller report."""
    status, level, evidence, precision = (
        ("valid", "declarative", "declarative-derivation", "exact") if tier == "contract" else
        ("checked", "executable", "checker-acceptance", "family"))
    require(doc["status"] == status and doc["assurance"] == level and doc["evidence"] == evidence and
            doc["profile"] == "sqlean-pg16-routine-body-v0.1" and doc["stage"] == "sql-body" and
            doc["typePrecision"] == precision and "catalogUnchanged" not in doc and doc["externalConditions"] and
            doc["outputColumns"] == doc["outputCollations"] == [] and
            not any(k in doc for k in ("creationAssurance", "outputRoutine", "routineOutputColumns",
                                      "diagnostic", "staticContract", "polymorphicFamily")), doc)
    pending = doc["invocationAssurance"]
    require(pending["status"] == "unsupported" and pending["assurance"] == level and
            pending["diagnostic"]["code"] == "routine_polymorphic_invocation" and pending["evidence"] == "none" and
            "polymorphicFamily" not in pending and "outputColumns" not in pending, pending)
    proof = pending["staticContract"]
    require(proof["kind"] == "polymorphic" and proof["stage"] == "conditional-sql-body" and
            proof["conditions"] and "resolved-input-types" in proof["obligations"] and
            proof["specialization"]["callerSupplied"] is False and proof["callerRecord"] is caller_record, proof)
    return pending


def operation(token):
    if isinstance(token, list):
        return token
    tag, part = token.split(":")
    if tag == "input":
        return [tag, int(part)]
    require(tag == "array", token)
    return [tag, *[["input", int(n)] for n in part.split(",")]]


def check_containers(doc, tier, tokens, strict=None):
    pending = check_invocation(doc, tier)
    proof = pending["staticContract"]
    der = proof["derivation"]
    expected = [der["operation"]] if proof["rule"] == "guarded" else der["operations"]
    require(tokens == expected and "polymorphicProjection" not in doc, (tokens, proof))
    ops = list(map(operation, tokens))
    dims = {"scan": 1, "matrix": 2}.get(ops[0][0], 0)
    if strict is None:
        strict = proof["specialization"]["routine"] in ("unnest", "first_el")
    require(doc["polymorphicContainers"] == dict(scope="all-admissible-frames", operations=ops, strict=strict,
            procedure=proof["routineKind"] == "procedure", scanDimensions=dims, setReturning=proof["setReturning"],
            inputs=[a["type"] for a in proof["inputs"]], outputs=proof["resultTypes"]), (doc, tokens))
    return pending


def examples(k):
    """Give expected output cells directly, independently of the typed program."""
    if k in (6, 45, 46, 209, 238):
        name = {6: "unnest", 45: "unnest1", 46: "unnest2", 209: "polyf", 238: "first_el"}[k]
        empty = "SELECT 1 WHERE false"
        nulls = "VALUES (NULL::int),(NULL::int)"
        for array, one, two, index in [
            ("NULL::int[]", empty, empty, "NULL::int"),
            ("'{}'::int[]", empty, empty, "NULL::int"),
            ("'[0:2]={4,NULL,6}'::int[]", "VALUES (4),(NULL),(6)", empty, "NULL::int"),
            ("'[-1:1]={3,3,7}'::int[]", "VALUES (3),(3),(7)", empty, "7"),
            ("'[2:3]={4,8}'::int[]", "VALUES (4),(8)", empty, "NULL::int"),
            ("'[2:3][-1:0]={{1,NULL},{4,4}}'::int[]", nulls, "VALUES (1),(NULL),(4),(4)", "NULL::int"),
            ("ARRAY[[[8,9]],[[6,7]]]", nulls, nulls, "NULL::int"),
            ("ARRAY[[[[[[8,9]]]]]]", "SELECT NULL::int", "SELECT NULL::int", "NULL::int"),
            ("ARRAY['blue'::shade,NULL]", "VALUES ('blue'::shade),(NULL)", "SELECT NULL::shade WHERE false",
             "'blue'::shade"),
        ]:
            expected = one if k in (6, 45) else two if k == 46 else "SELECT " + index
            yield f"SELECT public.{name}({array})", expected
    elif k in (141, 326, 327, 328):
        for x in ("NULL::int", "19::smallint", "4.25", "'red'::shade", "'e'::text"):
            if k == 141:
                yield f"CALL public.ptest6b({x},NULL,NULL)", f"SELECT {x},ARRAY[{x}]"
            else:
                yield f"SELECT * FROM public.dup({x})", f"SELECT {x},ARRAY[{x},{x}]"
    elif k in (213, 270, 278, 279):
        name = "polyf" if k == 213 else "anyctest"
        args = "1,ARRAY[1]," if k == 279 else ""
        for x, y, out in [("1::smallint", "2::bigint", "ARRAY[1,2]::bigint[]"),
                          ("3", "4.25", "ARRAY[3,4.25]"), ("NULL::int", "7::smallint", "ARRAY[NULL,7]"),
                          ("'red'::shade", "NULL::shade", "ARRAY['red'::shade,NULL]")]:
            yield f"SELECT public.{name}({args}{x},{y})", "SELECT " + out
    elif k in (194, 195, 197, 215, 222, 224, 225, 226):
        for arg, lo, hi, merged in [
            ("'{[1,2),[6,8)}'::int4multirange", "1", "8", "'[1,8)'::int4range"),
            ("'{(,4),[7,)}'::int4multirange", "NULL::int", "NULL::int", "'(,)'::int4range"),
            ("'{}'::int4multirange", "NULL::int", "NULL::int", "'empty'::int4range"),
            ("NULL::int4multirange", "NULL::int", "NULL::int", "NULL::int4range"),
        ]:
            name, out = {
                194: ("mr_outparam_succeed2", f"ARRAY[{hi}],'foo'::text"),
                195: ("mr_outparam_succeed3", f"{merged},'foo'::text"),
                197: ("mr_inoutparam_succeed", f"{hi},{arg}"),
                215: ("polyf", f"ARRAY[{lo},{hi},7,NULL]"),
                222: ("polyf", lo), 224: ("polyf", merged), 225: ("polyf", merged), 226: ("polyf", lo),
            }[k]
            extra = ",7::smallint,NULL::integer" if k == 215 else ""
            yield f"SELECT * FROM public.{name}({arg}{extra})", "SELECT " + out
    else:
        for arg, lo, hi, multi in [
            ("'(0,4]'::int4range", "1", "5", "'{[1,5)}'::int4multirange"),
            ("'(,4)'::int4range", "NULL::int", "4", "'{(,4)}'::int4multirange"),
            ("'[7,)'::int4range", "7", "NULL::int", "'{[7,)}'::int4multirange"),
            ("'empty'::int4range", "NULL::int", "NULL::int", "'{}'::int4multirange"),
            ("NULL::int4range", "NULL::int", "NULL::int", "NULL::int4multirange"),
        ]:
            name, out = {
                196: ("mr_outparam_succeed4", f"{multi},'foo'::text"),
                212: ("polyf", f"ARRAY[{lo},{hi}]"), 214: ("polyf", f"ARRAY[{lo},{hi},7,NULL]"),
                221: ("polyf", multi), 223: ("polyf", multi),
                331: ("dup", f"{lo},ARRAY[{lo},{hi}],{arg}"),
                366: ("outparam2_succeed", f"ARRAY[{lo},{hi}],ARRAY[{hi},{lo}]"),
                367: ("outparam_succeed2", f"ARRAY[{hi}],'foo'::text"),
                368: ("inoutparam_succeed", f"{hi},{arg}"), 369: ("table_succeed", f"{lo},{hi}"),
            }[k]
            extra = ",7::smallint,NULL::integer" if k == 214 else ""
            yield f"SELECT * FROM public.{name}({arg}{extra})", "SELECT " + out


def wire(db, query):
    if query is None:
        return [], []
    result = db.execute(query).pgresult
    return ([result.ftype(j) for j in range(result.nfields)],
            [[result.get_value(i, j) for j in range(result.nfields)] for i in range(result.ntuples)])


def native(db, sql, k):
    import psycopg

    calls = list(examples(k))
    with db.transaction(force_rollback=True):
        db.execute(sql)
        for query, direct in calls:
            types, rows = wire(db, query)
            expected_types, expected_rows = wire(db, direct)
            require(types == expected_types and Counter(map(tuple, rows)) == Counter(map(tuple, expected_rows)),
                    (sql, query, direct, types, rows, expected_types, expected_rows))
        # An array-valued element has no ordinary array type of its own.
        failures = {141: "CALL public.ptest6b(ARRAY[1],NULL,NULL)",
                    270: "SELECT public.anyctest(ARRAY[1],ARRAY[2])",
                    326: "SELECT * FROM public.dup(ARRAY[2])"}
        if k in failures:
            try:
                with db.transaction(force_rollback=True):
                    db.execute(failures[k])
            except psycopg.Error as e:
                require(e.sqlstate == "42704", (sql, e))
            else:
                raise AssertionError(failures[k])
    return len(calls)


def verify_body(args, path, db, k, sql, operations, reference, *, check, field, strict, replay):
    """Verify both spellings and both tiers, including the prior caller and initial registration."""
    from check_domain_production_pairs_cli import typed
    from check_sql_polymorphic_families_cli import assurance, canonical_pin
    from sql_family_context import invocation

    left, = typed(args.binary, path, [sql], {"tables": []})
    same, = typed(args.binary, path, [sql], {"tables": [], "rawModeVariables": []})
    require(left["static"] == same["static"], ("empty variables", k))
    rendered = left["canonical"]
    right, = typed(args.binary, path, [rendered], {"tables": []})
    require(all(left[field] == right[field] for field in ("ast", "static", "canonical")), (k, sql, rendered))
    require(hashlib.sha256(sql.encode()).hexdigest() == reference["sqlSha256"] and
            hashlib.sha256(rendered.encode()).hexdigest() == canonical_pin(reference, baseline=args.baseline), k)
    for form in (sql, rendered):
        doc = assurance(args.binary, form, "contract", path)
        checked = assurance(args.binary, form, "checked", path)
        require(doc == left["static"], (form, doc))
        if args.baseline:
            for old in (doc, checked):
                require(old["status"] == "unsupported" and old["diagnostic"]["code"] == "routine_polymorphic_invocation"
                        and old["staticContract"]["kind"] == "polymorphic", old)
            require({**doc, "assurance": "executable"} == checked, (form, checked))
            pending = doc
        else:
            pending = check(doc, "contract", operations, strict=strict)
            second = check(checked, "checked", operations, strict=strict)
            require({**pending, "assurance": "executable"} == second and
                    doc[field] == checked[field], form)
        # The initial registration and the unresolved concrete caller are
        # preserved. The symbolic body judgment never chooses a caller.
        initial = assurance(args.binary, form, "contract")
        if not args.baseline:
            require(initial[field] == doc[field], ("changed stock body", k, form))
            initial = invocation(initial)
        require(initial["creationAssurance"]["status"] == "valid" and initial["status"] == "unsupported" and
                initial["diagnostic"] == pending["diagnostic"] and
                initial["polymorphicFamily"]["symbolicBody"]["tokens"] == operations, initial)
        other = assurance(args.binary, form, "checked")
        if not args.baseline:
            require(other[field] == checked[field], ("changed stock body", k, form))
            other = invocation(other)
        require(other["creationAssurance"]["status"] == "checked" and other["status"] == "unsupported" and
                other["diagnostic"] == pending["diagnostic"] and
                other["polymorphicFamily"] == initial["polymorphicFamily"], other)
        count = replay(db, form, k)
    return count


def stock_control(binary, path, db, item, operation):
    """These concrete invocations have no symbolic container proof."""
    from check_domain_production_pairs_cli import typed
    from check_initial_control_bodies_cli import proof, registered, tiers
    from check_sql_polymorphic_families_cli import ELEMENTS, literal, observe

    endpoint = operation == "endpoint"
    error = "42P13" if endpoint else None
    if endpoint:
        types = ["int4range", "int8range", "numrange", "tsrange", "tstzrange", "daterange"]
        analysis = dict(bindings=[dict(input=t, recordField=None, sqlstate=error) for t in types])
    else:
        types = [t + "[]" for t in ELEMENTS]
        arity = 2 if operation == "second-array" else 1
        calls = [dict(types=[t] * arity, expectedRecord=None) for t in types]
        analysis = dict(broadVectors=calls, broadDecisions=dict(
            count=len(calls), validCount=len(calls), accepted=calls, refutations=[]))
    rule = "range-endpoint" if endpoint else "stock-bindings"
    for sql in (item["source"], item["canonical"]):
        abstract, = typed(binary, path, [sql], dict(tables=[], rawModeVariables=["x"]))
        prior = abstract["static"]
        require(prior["status"] == "unsupported" and prior["diagnostic"]["code"] == "routine_polymorphic_invocation"
                and "bodyAssurance" not in prior, prior)
        row, = typed(binary, path, [sql], {"tables": []})
        doc = row["static"]
        # The stored prosrc follows the spelling and is checked against
        # pg_proc below. Canonicalization must preserve the body judgment.
        require(row["ast"] == item["ast"] and row["canonical"] == item["canonical"]
                and doc["bodyAssurance"] == item["static"]["bodyAssurance"]
                and "polymorphicContainers" not in doc, sql)
        proof(doc, "sql-creation", "sqlean-pg16-language-routines-v0.1")
        body = doc["bodyAssurance"]
        proof(body, "sql-body", "sqlean-pg16-routine-body-v0.1", error)
        require(doc["priorDiagnostic"] == body["priorDiagnostic"] == prior["diagnostic"]
                and "polymorphicContainers" not in body and "polymorphicFamily" not in body
                and body["controlBody"] == dict(rule=rule, analysis=analysis), body)
        tiers(binary, path, sql, doc)
        with db.transaction(force_rollback=True):
            db.execute(sql)
            require(doc["outputRoutine"] == registered(db), doc)
        for t in types:
            if endpoint:
                result = observe(db, sql, f"SELECT public.example({literal(t)})")
                require(result["sqlstate"] == error, (sql, t, result))
                continue
            elem = literal(t[:-2])
            value = wire(db, "SELECT " + elem)[1][0][0].decode()
            # A single subscript on a matrix yields NULL. For the
            # two-array scan, only the second argument determines the indices.
            args, rows = {
                "dimension-two": (f"ARRAY[{literal(t)},{literal(t)}]", [[None], [None]]),
                "filtered": (f"ARRAY[NULL,{elem}]", [[value]]),
                "second-array": (f"ARRAY[{elem}],{literal(t)}", [[value], [None]]),
            }[operation]
            result = observe(db, sql, f"SELECT * FROM public.example({args})")
            require(result == dict(sqlstate="00000", fields=[["example", t[:-2]]], rows=rows), (sql, t, result))


def controls(binary, path, baseline, db):
    from check_domain_production_pairs_cli import typed
    import psycopg

    def body(signature, expr):
        return f"CREATE FUNCTION example{signature} LANGUAGE sql AS 'SELECT {expr}'"

    index = "(anyarray) RETURNS anyelement"
    scan = "(anyarray) RETURNS SETOF anyelement"
    ctor = "(anyelement) RETURNS anyarray"
    append = body("(anyarray,anyelement) RETURNS anyarray", "$1 || $2")
    stock = {
        body(scan, "$1[i] FROM generate_subscripts($1,2) AS a(i)"): "dimension-two",
        body(scan, "$1[i] FROM generate_subscripts($1,1) AS a(i) WHERE i>1"): "filtered",
        body("(anyarray,anyarray) RETURNS SETOF anyelement", "$1[i] FROM generate_subscripts($2,1) AS a(i)"): "second-array",
        body("(anyrange) RETURNS anyarray", "upper($1)"): "endpoint",
    }
    negatives = [
        body(ctor, "ARRAY[$2]"), body(ctor, "ARRAY[$1] FROM missing"),
        body("(anyelement,anycompatible) RETURNS anyarray", "ARRAY[$2]"),
        body(index, "$1[1]+$1[2]+$1[3]+$1[4]"), body(index, "$1[1:2]"),
        *stock, body("(anymultirange) RETURNS anyrange", "$1"),
        body("(anyarray,anyelement) RETURNS anyarray", "array_append($1,$3)"),
    ]
    from sql_family_context import missing_relation
    for source, item in zip(negatives, typed(binary, path, negatives, {"tables": []}), strict=True):
        doc = item["static"]
        require("polymorphicContainers" not in doc, item)
        if not baseline and source in stock:
            stock_control(binary, path, db, item, stock[source])
            continue
        if not baseline and source == body(ctor, "ARRAY[$1] FROM missing"):
            doc = missing_relation(doc, "missing")
        require(doc["status"] == "unsupported", item)
    # Preserve the direct ARRAY control formerly outside the projection fragment.
    construct = body(ctor, "ARRAY[$1]")
    item, = typed(binary, path, [construct], {"tables": []})
    if baseline:
        require(item["static"]["status"] == "unsupported", item)
    else:
        check_containers(item["static"], "contract", ["array:1"], strict=False)
    for context in (dict(tables=[dict(name="t", columns=[dict(name="x", type="int")])]),
                    dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[]))):
        item, = typed(binary, path, [construct], context)
        require(item["static"]["status"] == "unsupported" and "polymorphicContainers" not in item["static"], item)
    item, = typed(binary, path, [construct], dict(tables=[], routineInvocationTypes=["integer"]))
    require(item["static"]["status"] == "valid" and "polymorphicContainers" not in item["static"] and
            "invocationAssurance" not in item["static"], item)
    # A caller binding alone cannot make append safe at arbitrary ranks.
    with db.transaction(force_rollback=True):
        db.execute(append)
        try:
            with db.transaction(force_rollback=True):
                db.execute("SELECT public.example(ARRAY[[1,2],[3,4]],5)")
        except psycopg.Error as e:
            require(e.sqlstate == "22000", e)
        else:
            raise AssertionError(append)


def main():
    from check_initial_database_transitions_cli import local_cluster
    from check_sql_signature_obligations_cli import pinned

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", type=Path, required=True)
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--baseline", action="store_true")
    args = ap.parse_args()
    source = dict(zip(*pinned(), strict=True))
    reference = json.loads((ROOT / "docs/corpus/typed-coverage-v0.37/sql-source-bodies.json").read_text())
    calls = 0
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        db.execute("CREATE TYPE shade AS ENUM ('blue','red')")
        for k, tokens in CONTAINERS.items():
            calls += verify_body(args, path, db, k, source[k], tokens, reference["definitions"][k],
                                 check=check_containers, field="polymorphicContainers",
                                 strict=k in (6, 238), replay=native)
        controls(args.binary, path, args.baseline, db)
    require(len(CONTAINERS) == 31 and calls == 163, calls)
    print("SQL polymorphic containers", "baseline unsupported" if args.baseline else "valid bodies",
          "31 source declarations, 163 calls and 3 refused callers on each spelling, 15 boundaries")


if __name__ == "__main__":
    main()
