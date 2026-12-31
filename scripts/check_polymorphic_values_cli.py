#!/usr/bin/env python3
"""Compare SQL polymorphic calls over derived VALUES with PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_source_calls import digest, encoded, population
from check_polymorphic_targets_cli import format_name
from check_postgresql_cli import sql_identifier
from sql_family_context import invocation
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import (REVIEWED, assurance, canonical_pin, definition, literal,
                                               observe, vectors)


LEGACY_PAIRS = "eca756e6acb7ea3e56266a7e61dc555670043c17d1529bf4da051f99f6357dee"
PAIRS = "ca70e4748ba4df5a277dba461e2f9155522da38194f0c9fbf3a803c298f5e1a1"
OBSERVATIONS = "93687a53153ea0dcc1e68df90940d3e7a06c63acc39b3c17cf9ea0eb0af4b04c"
EXPECTED = {"00000": 181, "42703": 6, "42804": 6, "42846": 6, "42883": 12, "42P01": 6}


def declarations(binary, *, baseline=False):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    require(len(rows) == 90 and digest(encoded([[r["sqlSha256"], r["canonicalSha256"]]
            for r in rows])) == REVIEWED, "reviewed SQL population changed")
    seen = set()
    for i, row in enumerate(rows):
        if row["canonicalSha256"] in seen:
            continue
        seen.add(row["canonicalSha256"])
        src = definition(row)
        info = typed(binary, src)
        canonical = info["canonical"]
        require(digest(canonical.encode()) == canonical_pin(row, baseline=baseline) and
                typed(binary, canonical)["ast"] == info["ast"], src)
        proc = info["static"]["outputRoutine"]
        if proc["kind"] == "p":
            continue
        yield i, (src, canonical), proc


def queries(i, proc):
    name = "public." + sql_identifier(proc["name"])
    layout = proc.get("parameterLayout", {})
    packed = bool(layout.get("variadic"))
    modes = layout.get("modes", ["i"] * len(proc["args"]))
    names = [n for n, mode in zip(proc.get("argumentNames", []), modes) if mode in {"i", "b", "v"}]
    trials = vectors(proc, arithmetic=True)
    first = trials[0]["types"]
    cols = ["c" + str(k) for k in range(len(first))]

    def cells(types):
        row = list(map(literal, types))
        if proc["name"] == "unnest2":
            row = [f"ARRAY[{row[0]},{row[0]}]"]
        return ",".join(row)

    def query(args, rows, labels=cols):
        return f"SELECT {name}({args}) AS result FROM (VALUES {rows}) AS v({','.join(labels)})"

    def args(named):
        refs = [("v." if k % 2 == 0 else "") + c for k, c in enumerate(cols)]
        if packed:
            refs[-1] = "VARIADIC " + refs[-1]
        elif named and names and all(names):
            refs = [sql_identifier(n) + "=>" + ref for n, ref in reversed(list(zip(names, refs, strict=True)))]
        return ", ".join(refs)

    # Keep a range's OID fixed. Unlike arrays of numbers, int4range and
    # int8range have no mutual implicit cast at the VALUES boundary.
    def wide(t):
        return {"integer": "bigint", "integer[]": "bigint[]"}.get(t, t)

    promoted = [wide(t) if oid not in {16, 23, 25, 1007} else t
                for oid, t in zip(proc["args"], first, strict=True)]
    if any("range" in t for t in first):
        promoted = first
    rows = f"({cells(first)}),({cells(promoted)})"
    yield "promote", query(args(True), rows)
    nulls = ",".join("NULL::" + t for t in first)
    blank = ",".join("NULL" for _ in first)
    yield "null", query(args(False), f"({blank}),({nulls})")
    if i in {1, 37, 48, 57, 73, 84}:
        yield "missing", query("v.c0,missing,bad.c0", rows)
        yield "qualifier", query("bad.c0,missing", rows)
        yield "category", query("missing", "(1,true),(2,3)", ["x", "y"])
        yield "coercion", query("v.x", "(ARRAY[1],1),(ARRAY[true],false)", ["x", "y"])
    if packed:
        leading = first[:-1]
        expanded = [*leading, first[-1][:-2], first[-1][:-2]]
        labels = cols + ["lastval"]
        yield "expanded", query(",".join(labels), f"({cells(expanded)}),({cells(expanded)})", labels)
    if i in {10, 45, 51, 60, 71}:
        vals = "(ARRAY[1],2),(ARRAY[3],4::bigint)"
        if i in {60, 71}:
            vals = "(2,ARRAY[1]),(4::bigint,ARRAY[3])"
        yield "family", query("c0,v.c1", vals)
    if i in {27, 28, 48}:
        for case, data in [("operator", "(true),(false)"), ("strict", "(NULL::bool),(NULL)")]:
            yield case, query(",".join(["v.a"] * len(first)), data, ["a"])
    if i in {4, 56}:
        yield "unknown", query("a", "('a'),('b')", ["a"])
        yield "untypedNull", query("v.a", "(NULL),(NULL)", ["a"])
    if i in {10, 45, 51}:
        yield "nullLiteral", query("v.a,NULL", "(ARRAY[1]),(ARRAY[2])", ["a"])
        yield "nullColumn", query("v.a,b", "(ARRAY[1],NULL),(ARRAY[2],NULL)", ["a", "b"])
    if i == 57:
        yield "default", query("a=>v.x", "(1),(2::bigint)", ["x"])
    if i == 66:
        yield "mixed", query("v.a,v.b,d=>v.d,c=>c", "(1,ARRAY[1],2,3),(2,ARRAY[2],2::bigint,4)",
                             ["a", "b", "c", "d"])


def check_result(proc, query, case, obs, relation, doc):
    state = obs["sqlstate"]
    ctx = (query, obs, doc)
    report = doc["namedCall"]
    if case in {"category", "coercion"}:
        require(report["stage"] == "values-type" and report["sqlstate"] == state and
                relation["sqlstate"] == state and "selectedCall" not in doc, ctx)
        expected = (1, ["boolean", "integer"]) if case == "category" else (0, ["integer[]", "boolean[]"])
        require((report["index"], report["types"]) == expected, ctx)
        return
    src = report["valuesSource"]
    cols = src["columns"]
    require(src["alias"] == "v" and src["rows"] == len(relation["rows"]) == 2 and
            [[c["name"], format_name(c["type"])] for c in cols] == relation["fields"] and
            all(c["isNull"] == (row[k] is None) for k, c in enumerate(cols) for row in relation["rows"]), ctx)
    if case in {"missing", "qualifier"}:
        require(report["stage"] == "values-reference" and report["sqlstate"] == state and
                report["index"] == (1 if case == "missing" else 0) and "selectedCall" not in doc, ctx)
        return
    if report["stage"] != "bound":
        require(report["sqlstate"] == state and "selectedCall" not in doc, ctx)
        return
    flags = report["nullInputs"]
    require(len(flags) == len(report["inputTypes"]) == len(proc["args"]), ctx)
    if case == "expanded":
        require(report["variadic"] == "expanded" and report["variadicElements"] == 2
                and not flags[-1] and report["elementType"] + "[]" == report["inputTypes"][-1], ctx)
    elif proc.get("parameterLayout", {}).get("variadic"):
        require(report["variadic"] == "explicit", ctx)
    if case in {"promote", "null"}:
        require(report["inputTypes"] == [c["type"] for c in cols] and
                flags == [c["isNull"] for c in cols], ctx)
    if case == "nullLiteral":
        require(report["inputTypes"] == ["integer[]", "integer"] and flags == [False, True], ctx)
    if case == "mixed":
        require(report["positions"] == [0, 1, 3, 2] and
                report["inputTypes"] == ["integer", "integer[]", "bigint", "bigint"], ctx)
    if case == "default":
        require(report["defaults"] == [1, 2] and flags == [False, True, False], ctx)
    planning = proc["strict"] and case == "strict"
    require(doc.get("routineBodyPlanning", False) == planning, ctx)
    skip = proc["strict"] and any(flags) and not planning
    require(doc.get("routineBodySkipped", False) == skip, ctx)
    if state != "00000":
        require(not skip and case in {"operator", "strict"}, ctx)
        return
    if skip:
        require(obs["rows"] == ([] if proc["setResult"] else [[None], [None]]), ctx)
    if proc["name"] == "array_to_set":
        require(obs["fields"] == [["result", "record"]] and
                (skip or doc["recordCall"]["inferredTypes"] == ["integer", cols[0]["type"][:-2]]), ctx)
    else:
        target = doc["selectedCall"]
        require([[target["name"], format_name(target["type"])]] == obs["fields"] and
                target["setReturning"] == proc["setResult"], ctx)


def compare(args, db, path, forms, proc, query, case, seen):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=query)))
    obs, other = [observe(db, src, query) for src in forms]
    relation = observe(db, forms[0], "SELECT * FROM " + query.split(" FROM ", 1)[1])
    if proc["name"] == "sum3" and case == "strict":
        for src in forms:
            plan = observe(db, src, "EXPLAIN " + query)
            require(plan["sqlstate"] == obs["sqlstate"] == "42883", (src, plan, obs))
    expected = {"category": "42804", "coercion": "42846"}.get(case, "00000")
    require(obs == other and relation["sqlstate"] == expected, (forms, query, obs, other, relation))
    futures = [args.pool.submit(assurance, args.binary, src, tier, path)
               for src in forms for tier in ("contract", "checked")]
    docs = [f.result() for f in futures]
    doc = docs[0]
    ctx = (forms, query, obs, doc)
    keys = ("namedCall", "selectedCall", "recordCall", "routineBodySkipped", "routineBodyPlanning")
    state = obs["sqlstate"]
    if args.baseline:
        require(all(d["status"] == "unsupported" and not any(k in d for k in keys) for d in docs), ctx)
    else:
        expected = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in docs] == expected * 2 and all(
            d["externalConditions"] and all(d.get(k) == doc.get(k) for k in (*keys, "diagnostic"))
            for d in docs), ctx)
        if state == "00000":
            require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2, ctx)
        else:
            require(doc["diagnostic"]["code"] == "postgresql." + state, ctx)
        check_result(proc, query, case, obs, relation, doc)
    if case not in seen:
        seen.add(case)
        for form in forms:
            static = typed(args.binary, form, path)["static"]
            body = static.get("bodyAssurance", static)
            require(all(body.get(k) == doc.get(k) for k in (*keys, "status")), (ctx, body))
    return [state, obs.get("fields"), obs.get("rows"), relation["sqlstate"],
            relation.get("fields"), relation.get("rows")]


def strict_controls(args, db, path, forms):
    # A single VALUES row can be pulled up as a NULL constant. A
    # separate literal NULL also avoids scalar inlining inspection.
    for actuals, values in [("x,x,x", "(NULL::bool)"), ("x,NULL,x", "(NULL::bool),(NULL)")]:
        call = f"SELECT public.sum3({actuals}) FROM (VALUES {values}) AS v(x)"
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
        for form in forms:
            plan, result = [observe(db, form, prefix + call) for prefix in ("EXPLAIN ", "")]
            require(plan["sqlstate"] == result["sqlstate"] == "00000" and
                    result["rows"] == [[None]] * (1 if actuals == "x,x,x" else 2), (plan, result))
            for tier, accepted in [("contract", "valid"), ("checked", "checked")]:
                doc = assurance(args.binary, form, tier, path)
                if args.baseline:
                    require(doc["status"] == "unsupported" and "namedCall" not in doc, (call, doc))
                else:
                    require(doc["status"] == accepted and doc["routineBodySkipped"] and
                            "routineBodyPlanning" not in doc, (call, doc))


def controls(args, path):
    src = "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
    base = "SELECT public.f(x) FROM (VALUES (1), (2)) v(x)"
    for call in [base + " WHERE false", base + " ORDER BY 1", base + " LIMIT 0",
                 base.replace("(2)", "(NULL)"), base.replace("(2)", "('bad')"),
                 base.replace("(2)", "(unknown_column)"), base.replace("v(x)", "v(x,x)"),
                 base.replace("f(x)", "f(v)"), base.replace("f(x)", "f(v.missing)"),
                 base.replace("f(x)", "f(x+1)"), base.replace("public.", "other.")]:
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
        for tier in ("contract", "checked"):
            result = assurance(args.binary, src, tier, path)
            if not args.baseline and call == base.replace("(2)", "(NULL)"):
                report = result["namedCall"]
                require(result["status"] == ("valid" if tier == "contract" else "checked")
                        and report["inputTypes"] == ["integer"] and "nullInputs" not in report
                        and report["rowBindings"] == [
                            dict(index=i, nullInputs=[flag], onCall="enterBody")
                            for i, flag in enumerate([False, True])], (call, result))
            else:
                require(result["status"] == "unsupported" and "namedCall" not in result, (call, result))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    input_pin = LEGACY_PAIRS if args.baseline else PAIRS
    pairs, results, counts, seen = [], [], Counter(), set()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=4) as pool:
        args.pool = pool
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "schema.json"
        controls(args, path)
        for i, forms, proc in declarations(args.binary, baseline=args.baseline):
            if i == 48:
                strict_controls(args, db, path, forms)
            if i in {1, 37, 48, 57, 73, 84}:
                for form in forms:
                    for tier in ("contract", "checked"):
                        doc = assurance(args.binary, form, tier)
                        if not args.baseline:
                            require("familyContext" in doc and "namedCall" not in doc, (form, doc))
                            doc = invocation(doc)
                        require(doc["status"] == "unsupported" and doc["stage"] == "sql-body" and
                                doc["diagnostic"]["code"] == "routine_polymorphic_invocation" and
                                doc["creationAssurance"]["status"] == ("valid" if tier == "contract" else "checked")
                                and "namedCall" not in doc, (form, doc))
            for case, query in queries(i, proc):
                pairs.append([i, *forms, case, query])
                result = compare(args, db, path, forms, proc, query, case, seen)
                results.append(result)
                counts[result[0]] += 1
    require(len(pairs) == len({(p[2], p[4]) for p in pairs}) == 217 and len({p[2] for p in pairs}) == 82
            and digest(encoded(pairs)) == input_pin, (len(pairs), digest(encoded(pairs))))
    require(counts == EXPECTED and digest(encoded(results)) == OBSERVATIONS, (counts, digest(encoded(results))))
    print("VALUES callers", len(pairs), len({p[2] for p in pairs}), dict(sorted(counts.items())),
          input_pin, OBSERVATIONS)


if __name__ == "__main__":
    main()
