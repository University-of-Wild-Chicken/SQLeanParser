#!/usr/bin/env python3
"""Check polymorphic SQL projections on the pinned declarations and real PostgreSQL 16 calls."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_sql_polymorphic_containers_cli import CONTAINERS, check_containers, check_invocation, wire
from check_sql_polymorphic_operators_cli import OPERATORS, check_operators
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_frames_cli import FRAMES, check_frames


# Zero-based indices in the 434 SQL declarations, counting repeated sources.
PROJECTED = {
    **{k: ["input:1"] for k in (50, 53, 55, 210, 217, 219, 227, 231, 232, 234, 280)},
    139: ["null:integer"], 140: ["input:1", "input:1"],
    193: ["input:1", "text:foo"], 198: ["input:1", "input:2"],
    236: ["case:1,2,3"], 268: ["case:3,1,2"], 272: ["input:2"], 275: ["input:2"],
    330: ["input:1", "input:2"], 365: ["input:1", "text:foo"],
}


SUPPORTED_BODIES = {**PROJECTED, **CONTAINERS, **OPERATORS, **FRAMES}


def family_body(family):
    """Select by the independent finite-family program from the initial replay."""
    tokens = (family.get("symbolicBody") or {}).get("tokens", [])
    if tokens in CONTAINERS.values() or tokens in OPERATORS.values() or tokens in FRAMES.values():
        return tokens
    if tokens and all(isinstance(t, str) and t.startswith(("input:", "text:", "case:", "null:integer"))
                      for t in tokens):
        return tokens
    return None


def check_body(doc, tier, operations):
    if operations in FRAMES.values():
        return check_frames(doc, tier, operations)
    if operations in OPERATORS.values():
        return check_operators(doc, tier, operations)
    if operations in CONTAINERS.values():
        return check_containers(doc, tier, operations)
    return check_projection(doc, tier, operations)


def check_projection(doc, tier, operations, strict=False):
    pending = check_invocation(doc, tier)
    proof = pending["staticContract"]
    program = doc["polymorphicProjection"]
    require(program == dict(scope="all-admissible-frames", operations=operations, strict=strict,
                            procedure=proof["routineKind"] == "procedure", discarded=proof["rule"] == "discard",
                            setReturning=proof["setReturning"], inputs=[a["type"] for a in proof["inputs"]],
                            outputs=proof["resultTypes"]), (program, proof, operations))
    expected = (["input:" + str(i) for i in proof["derivation"]["inputPositions"]]
                if proof["rule"] == "projection" else proof["derivation"]["operations"])
    require(operations == expected, (operations, proof))
    return pending


def examples(k):
    """Each call has an independent expression for its expected descriptor and cells."""
    scalars = ["42::smallint", "NULL::bigint", "'blue'::shade", "99::positive",
               "ROW(NULL,NULL)::pair", "ROW(1,2)::pair", "ARRAY[NULL,3]", "'x'::text"]
    arrays = ["'[0:2]={4,NULL,6}'::integer[]", "ARRAY[[3,4],[5,6]]", "NULL::integer[]",
              "ARRAY[ROW(2,3)::pair,NULL]", "'{}'::shade[]", "ARRAY['text'::text,NULL]"]
    bounds = ["int4range(2,7)", "'empty'::int4range", "NULL::int4range"]
    multis = ["int4multirange(int4range(1,2),int4range(5,8))", "'{}'::int4multirange", "NULL::int4multirange"]
    if k in (50, 53, 55):
        for x in scalars:
            yield f"SELECT public.dup({x})", f"SELECT {x}"
    elif k == 139:
        for x in scalars:
            yield f"CALL public.ptest6(1,{x})", None
    elif k == 140:
        for x in scalars:
            yield f"CALL public.ptest6a({x},NULL)", f"SELECT {x},{x}"
    elif k in (193, 365):
        name = "mr_outparam_succeed" if k == 193 else "outparam_succeed"
        for x in multis if k == 193 else bounds:
            yield f"SELECT * FROM public.{name}({x})", f"SELECT {x},'foo'::text"
    elif k == 198:
        for x in multis:
            yield f"SELECT * FROM public.mr_table_succeed(42,{x})", f"SELECT 42,{x}"
    elif k in (210, 227, 231, 232, 234):
        name = {210: "polyf", 227: "stfp", 231: "tf1p", 232: "tf2p", 234: "ffp"}[k]
        other = {231: ",7", 232: ",'x'::text"}.get(k, "")
        for x in arrays[:3] if k == 232 else arrays:
            yield f"SELECT public.{name}({x}{other})", f"SELECT {x}"
    elif k in (217, 219, 272, 275):
        for x in bounds if k in (217, 272) else multis:
            call = (f"polyf({x},ARRAY[2::smallint])" if k in (217, 219)
                    else f"anyctest(2::smallint,{x})")
            yield f"SELECT public.{call}", f"SELECT {x}"
    elif k == 236:
        for flag in ("true", "false", "NULL"):
            for x, y in [("NULL::text", "'other'::text"), ("ARRAY[1]", "ARRAY[2]"),
                         ("ROW(3,4)::pair", "NULL::pair")]:
                yield f"SELECT public.sql_if({flag},{x},{y})", "SELECT " + (x if flag == "true" else y)
    elif k == 268:
        for values, expect in [("5", "5"), ("5,NULL", "5"), ("5,7,NULL", "7"),
                               ("5,NULL,false", "NULL::int"), ("NULL::int,4,true", "NULL::int")]:
            yield f"SELECT public.dfunc({values})", f"SELECT {expect}"
    elif k == 280:
        for x in arrays:
            yield f"SELECT public.anyctest(VARIADIC {x})", f"SELECT {x}"
        yield "SELECT public.anyctest(3::int2,4::bigint,NULL)", "SELECT ARRAY[3,4,NULL]::bigint[]"
    elif k == 330:
        yield "SELECT * FROM public.dup(3::int2,ARRAY[4::bigint])", "SELECT 3::bigint,ARRAY[4::bigint]"
        yield "SELECT * FROM public.dup(3.5,ARRAY[4])", "SELECT 3.5,ARRAY[4::numeric]"
    elif k in ("scalar", "set"):
        for arg in ("1", "NULL::integer"):
            for flag in ("1", "NULL"):
                skip = arg != "1" or flag != "1"
                expected = ("SELECT NULL::int" if k == "scalar" else "SELECT 1 WHERE false") if skip else "SELECT 1"
                yield f"SELECT public.strict_read({arg},{flag})", expected
    else:
        raise AssertionError(k)


def native(db, sql, k):
    import psycopg
    calls = list(examples(k))
    require(calls, k)
    with db.transaction(force_rollback=True):
        db.execute(sql)
        for query, direct in calls:
            observed = wire(db, query)
            expected = wire(db, direct)
            require(observed == expected, (sql, query, direct, observed, expected))
        # Binding a caller and SQL handler admission are separate obligations.
        failures = {50: [("SELECT public.dup(NULL)", "42804"),
                         ("SELECT public.dup(ARRAY[ROW(1,2)])", "42P13")],
                    217: [("SELECT public.polyf(int4range(1,4),ARRAY[2::numeric])", "42883")]}
        for query, state in failures.get(k, []):
            try:
                with db.transaction(force_rollback=True):
                    db.execute(query)
            except psycopg.Error as exc:
                require(exc.sqlstate == state, (query, state, exc))
            else:
                raise AssertionError(("unexpected call success", query))
    return len(calls)


def verify(args, path, db, k, sql, operations, reference=None):
    from check_domain_production_pairs_cli import typed
    from check_sql_polymorphic_families_cli import assurance
    from sql_family_context import invocation

    left, = typed(args.binary, path, [sql], {"tables": []})
    same, = typed(args.binary, path, [sql], {"tables": [], "rawModeVariables": []})
    require(left["static"] == same["static"], ("empty variables", k))
    rendered = left["canonical"]
    right, = typed(args.binary, path, [rendered], {"tables": []})
    require(all(left[field] == right[field] for field in ("ast", "static", "canonical")), (k, sql, rendered))
    if reference:
        require(hashlib.sha256(sql.encode()).hexdigest() == reference["sqlSha256"] and
                hashlib.sha256(rendered.encode()).hexdigest() == reference["canonicalSha256"], k)
    for form in (sql, rendered):
        doc = assurance(args.binary, form, "contract", path)
        checked = assurance(args.binary, form, "checked", path)
        require(doc == left["static"], (form, doc))
        if args.baseline:
            for old in (doc, checked):
                require(old["status"] == "unsupported" and old["diagnostic"]["code"] == "routine_polymorphic_invocation"
                        and old["staticContract"]["kind"] == "polymorphic", old)
            pending = doc
        else:
            pending = check_projection(doc, "contract", operations, strict=not reference)
            second = check_projection(checked, "checked", operations, strict=not reference)
            require({**pending, "assurance": "executable"} == second and
                    doc["polymorphicProjection"] == checked["polymorphicProjection"], form)
        # The initial registration and the unresolved concrete caller are
        # preserved. The symbolic body judgment never chooses a caller.
        initial = assurance(args.binary, form, "contract")
        if not args.baseline:
            require(initial["polymorphicProjection"] == doc["polymorphicProjection"], ("changed stock body", k, form))
            initial = invocation(initial)
        require(initial["creationAssurance"]["status"] == "valid" and initial["status"] == "unsupported" and
                initial["diagnostic"] == pending["diagnostic"] and
                initial["polymorphicFamily"]["symbolicBody"]["tokens"] == operations, initial)
        count = native(db, form, k)
    return count


def stock_control(binary, path, db, sql, doc, rule):
    """These bodies fall outside projections, but have seven stock first-use judgments."""
    import check_initial_control_bodies_cli as control

    body = doc["bodyAssurance"]
    bad_parameter = rule == "scalar-bindings"
    control.proof(doc, "sql-creation", "sqlean-pg16-language-routines-v0.1")
    control.proof(body, "sql-body", "sqlean-pg16-routine-body-v0.1", "42P02" if bad_parameter else None)
    require("polymorphicProjection" not in body and doc["priorDiagnostic"] == body["priorDiagnostic"] and
            body["priorDiagnostic"]["code"] == "routine_polymorphic_invocation", doc)
    rows = []
    with db.transaction(force_rollback=True):
        db.execute(sql)
        require(doc["outputRoutine"] == control.registered(db), doc)
        for t in control.TYPES:
            error = "42P02" if bad_parameter else (None if t in ("boolean", "text") else "42P13")
            call = control.invoke(db, "example", rule, dict(routineInvocationTypes=[t]), error)
            if bad_parameter:
                rows.append(dict(element=t, sqlstate=call["sqlstate"]))
            else:
                rows.append(dict(input=t, recordField=None, sqlstate=call["sqlstate"] or "00000"))
    require(body["controlBody"] == dict(rule=rule, analysis=dict(bindings=rows)), body)
    control.tiers(binary, path, sql, doc)


def controls(binary, path, db, baseline):
    from sql_family_context import invocation, missing_relation
    from check_domain_production_pairs_cli import typed

    identity = "CREATE FUNCTION example(anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"
    def body(text):
        return identity.replace("SELECT $1", text)
    stock = {body("SELECT $2"): "scalar-bindings", body("SELECT $1; SELECT TRUE"): "final-boolean"}
    negatives = [
        body("SELECT $2"), body("SELECT $1+$1+$1+$1"), body("SELECT $1 FROM missing_table"),
        body("SELECT $1; SELECT TRUE"), identity.replace("RETURNS anyelement", "RETURNS anyarray"),
        body("SELECT ARRAY[$1]"),
        identity.replace("example(", "app.example("),
        identity.replace("anyelement)", "anyelement, anycompatible)").replace("SELECT $1", "SELECT $2"),
    ]
    for source, item in zip(negatives, typed(binary, path, negatives, {"tables": []}), strict=True):
        doc = item["static"]
        require("polymorphicProjection" not in doc, item)
        if not baseline and source in stock:
            stock_control(binary, path, db, source, doc, stock[source])
            continue
        if not baseline and source == body("SELECT $1 FROM missing_table"):
            doc = missing_relation(doc, "missing_table")
        if not baseline and source == identity.replace("example(", "app.example("):
            entry = doc["polymorphicEntry"]
            require(entry["schema"] == "app" and entry["installation"] == "assumed" and
                    entry["rule"] == "projection" and entry["broadDecisions"]["validCount"] == 7, entry)
            doc = invocation(doc)
        require(doc["status"] == "unsupported", item)
    for context in (dict(tables=[dict(name="t", columns=[dict(name="x", type="int")])]),
                    dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[]))):
        item, = typed(binary, path, [identity], context)
        require(item["static"]["status"] == "unsupported" and "polymorphicProjection" not in item["static"], item)
    item, = typed(binary, path, [identity], dict(tables=[], routineInvocationTypes=["integer"]))
    require(item["static"]["status"] == "valid" and "polymorphicProjection" not in item["static"], item)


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
    calls = Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        db.execute("CREATE TYPE pair AS (lo int, hi int)")
        db.execute("CREATE TYPE shade AS ENUM ('blue','red')")
        db.execute("CREATE DOMAIN positive AS int CHECK(VALUE>0)")
        for k in sorted(PROJECTED):
            calls["source"] += verify(args, path, db, k, source[k], PROJECTED[k], reference["definitions"][k])
        for key, result in [("scalar", "anyelement"), ("set", "SETOF anyelement")]:
            sql = ("CREATE FUNCTION strict_read(x anyelement, i int) RETURNS " + result +
                   " STRICT LANGUAGE sql AS 'SELECT x';")
            calls["strict"] += verify(args, path, db, key, sql, ["input:1"])
        controls(args.binary, path, db, args.baseline)
    require(len(PROJECTED) == 21 and calls == {"source": 111, "strict": 8}, calls)
    print("SQL polymorphic projections", "baseline unsupported" if args.baseline else "valid bodies",
          "21 source declarations, 2 strict controls, 119 calls and 3 refused callers on each spelling, 11 boundaries"
          + ("" if args.baseline else " including 14 stock calls"))


if __name__ == "__main__":
    main()
