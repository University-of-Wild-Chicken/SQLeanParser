#!/usr/bin/env python3
"""Replay typed FROM calls on the stock polymorphic SQL declarations."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_source_calls import digest, encoded, population
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import (REVIEWED, assurance, canonical_pin, definition, observe, vectors,
                                               literal, command)


LEGACY_PAIRS = "c46680c7471e7095fc359c370b6937ff31524b492def2e76b2d16818da8e8beb"
PAIRS = "d9cc31ac499cea757daf1abbe7d2960d857ef65d7478ff0389a1a17333e9d542"
EXPECTED = {"00000": 243, "42601": 80, "42704": 2, "42804": 4, "42883": 80, "42P10": 80}


def functions(binary, *, baseline=False):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    require(digest(encoded([[r["sqlSha256"], r["canonicalSha256"]] for r in rows])) == REVIEWED,
            "upstream declaration population changed")
    seen = set()
    for row in rows:
        source = definition(row)
        if row["canonicalSha256"] in seen:
            continue
        seen.add(row["canonicalSha256"])
        item = typed(binary, source)
        form = item["canonical"]
        require(hashlib.sha256(form.encode()).hexdigest() == canonical_pin(row, baseline=baseline), source)
        proc = item["static"]["outputRoutine"]
        if proc["kind"] == "p" or proc["result"] == 2249 and not proc.get("parameterLayout"):
            continue
        require(typed(binary, form)["ast"] == item["ast"], source)
        yield (source, form), proc


def cases(proc):
    layout = proc.get("parameterLayout", {})
    modes = layout.get("modes", ["i"] * len(proc["args"]))
    fields = max(1, sum(m in {"b", "o", "t"} for m in modes))
    inputs = [n for n, m in zip(proc.get("argumentNames", []), modes) if m in {"i", "b", "v"}]
    trials = vectors(proc, arithmetic=True)
    original = command(proc, trials[0])
    head = "SELECT * FROM "
    name = "public." + proc["name"]
    yield original
    # Pick one bigint for each independent family. Ordinary positions
    # have fixed declaration types under all vectors.
    domain = {"bigint", "bigint[]", "int8range", "int8multirange"}
    wide, = [v["types"] for v in trials if all(
        t in domain for oid, t in zip(proc["args"], v["types"], strict=True)
        if oid not in {16, 23, 25, 1007})]
    args = list(map(literal, wide))
    if layout.get("variadic"):
        args[-1] = "VARIADIC " + args[-1]
    elif inputs and all(inputs):
        args = [n + "=>" + a for n, a in reversed(list(zip(inputs, args, strict=True)))]
    call = name + "(" + ", ".join(args) + ")"
    aliases = ", ".join("a" + str(i) for i in range(fields + 1))
    yield head + "LATERAL ROWS FROM (" + call + ") WITH ORDINALITY AS t(" + aliases + ")"
    yield head + call + " AS t"
    yield original + " AS t(" + aliases + ")"
    yield original + " AS t(x int)"
    yield head + name + "(absent=>0) AS t(x int)"
    if proc["strict"]:
        args = ["NULL::" + t for t in trials[0]["types"]]
        if layout.get("variadic"):
            args[-1] = "VARIADIC " + args[-1]
        yield head + name + "(" + ", ".join(args) + ") WITH ORDINALITY"


def plan(db, declaration, call):
    """View creation records the pre-execution shape of reordered OUT columns."""
    import psycopg
    with db.transaction(force_rollback=True):
        db.execute(declaration, prepare=False)
        try:
            db.execute("CREATE TEMP VIEW planned_result AS " + call, prepare=False)
        except psycopg.Error as error:
            return error.sqlstate
        return [list(row) for row in db.execute(
            "SELECT attname, format_type(atttypid,atttypmod) FROM pg_attribute "
            "WHERE attrelid = 'pg_temp.planned_result'::regclass AND attnum > 0 ORDER BY attnum")]


def compare(args, db, path, forms, proc, call):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    first, second = [observe(db, form, call) for form in forms]
    require(first == second, (forms, call, first, second))
    state = first["sqlstate"]
    context = (forms[0][:100], call, first)
    if state in {"42704", "42804"}:
        shape, other = [plan(db, form, call) for form in forms]
        require(shape == other and (shape == "42704" if state == "42704" else isinstance(shape, list)),
                (context, shape, other))
    docs = [assurance(args.binary, form, tier, path) for form in forms for tier in ("contract", "checked")]
    if args.baseline:
        require(all(d["status"] == "unsupported" and "namedCall" not in d for d in docs), (context, docs[0]))
        return state
    doc = docs[0]
    ok = state == "00000"
    expected = ["valid", "checked"] if ok else ["invalid", "rejected"]
    require([d["status"] for d in docs] == expected * 2, (context, doc))
    named, info = doc.get("namedCall"), doc.get("declaredRange")
    require(named and all(d.get("namedCall") == named and d.get("declaredRange") == info and
                          d["externalConditions"] for d in docs), (context, doc))
    if state in {"42704", "42804"} or proc["name"] in {"mr_table_succeed", "first_el"}:
        for form in forms:
            tree = typed(args.binary, form, path)["static"]
            body = tree.get("bodyAssurance", tree)
            require(body["status"] == doc["status"] and body.get("declaredRange") == info and
                    body.get("namedCall") == named, (context, tree))
    if not ok:
        require(doc["diagnostic"]["code"] == "postgresql." + state and
                all(d["diagnostic"] == doc["diagnostic"] for d in docs), (context, doc))
        if named["stage"] != "bound":
            require(named["sqlstate"] == state and info is None, (context, doc))
        else:
            expected_stage = {"42704": "output-resolution", "42804": "row-transfer"}.get(state, "range-binding")
            require(info["sqlstate"] == state and info["stage"] == expected_stage, (context, doc))
            if state == "42804":
                seen = [[c["name"], c["type"]] for c in info["visibleColumns"]]
                require(seen == shape and [t for _, t in seen[:len(info["columns"])]] !=
                        [c["type"] for c in info["columns"]], (context, info, shape))
        return state
    require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2,
            (context, doc))
    require(named["stage"] == "bound" and info["withOrdinality"] == ("WITH ORDINALITY" in call)
            and info["rowsFrom"] == ("ROWS FROM" in call), (context, doc))
    seen = [[c["name"], c["type"]] for c in info["visibleColumns"]]
    require(seen == first["fields"], (context, info))
    if info["withOrdinality"]:
        require(info["visibleColumns"][-1]["nullable"] is False and
                all(row[-1] == str(i) for i, row in enumerate(first["rows"], 1)), (context, info))
    skip = proc["strict"] and any(named["nullInputs"])
    require(all(d.get("routineBodySkipped", False) == skip for d in docs), (context, doc))
    return state


def filter_control(args, db, path, forms, call, plan):
    """Exact WHERE boundary retained when moving from deferred to checked."""
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    obs, other = [observe(db, f, call) for f in forms]
    require(obs == other and obs["sqlstate"] == "00000", (call, obs, other))
    empty = call.endswith(" WHERE false")
    require(bool(obs["rows"]) != empty, (call, obs))
    for form in forms:
        for tier, status in (("contract", "valid"), ("checked", "checked")):
            doc = assurance(args.binary, form, tier, path)
            if args.baseline:
                require(doc["status"] == "unsupported" and "rangeFilter" not in doc, (call, doc))
            else:
                require(doc["status"] == status and doc["rangeProjection"]["columns"] and
                        doc["rangeFilter"]["plan"] == plan and
                        doc.get("routineBodySkipped", False) == (plan == "empty"), (call, doc))


def order_control(args, db, path, forms, query):
    """Check the exact ordinal control formerly deferred by the range reader."""
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=query)))
    obs, other = [observe(db, f, query) for f in forms]
    require(obs == other and obs["sqlstate"] == "00000", (query, obs, other))
    for form in forms:
        for tier, status in (("contract", "valid"), ("checked", "checked")):
            doc = assurance(args.binary, form, tier, path)
            if args.baseline:
                require(doc["status"] == "unsupported" and "rangeOrder" not in doc, (query, doc))
            else:
                require(doc["status"] == status, (query, doc))
                key, = doc["rangeOrder"]["keys"]
                require(key["source"] == "ordinal" and key["targetIndex"] == 0 and
                        key["type"] == doc["rangeProjection"]["columns"][0]["type"], (query, doc))
                if " WHERE false " in query:
                    require(not obs["rows"] and "rangeFilter" in doc, (query, doc))


def pagination_control(args, db, path, forms, query):
    """Retain exact pagination boundaries as they move from deferred to checked."""
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=query)))
    obs, other = [observe(db, f, query) for f in forms]
    limit = int(query.rsplit(" ", 1)[1])
    require(obs == other and obs["sqlstate"] == "00000" and len(obs["rows"]) <= limit, (query, obs, other))
    for form in forms:
        for tier, status in (("contract", "valid"), ("checked", "checked")):
            doc = assurance(args.binary, form, tier, path)
            if args.baseline:
                require(doc["status"] == "unsupported" and "rangePagination" not in doc, (query, doc))
            else:
                require(doc["status"] == status and doc["rangePagination"]["limit"] == limit and
                        doc["rangeProjection"]["columns"], (query, doc))
                if " WHERE " in query:
                    require("rangeFilter" in doc, (query, doc))
                if " ORDER BY " in query:
                    require("rangeOrder" in doc, (query, doc))


def controls(args, db, path):
    src = "CREATE FUNCTION f(x anyrange) RETURNS TABLE(l anyelement,u anyelement) " \
          "LANGUAGE sql AS 'SELECT lower(x),upper(x)'"
    call = "public.f(int4range(1,3))"
    order_control(args, db, path, (src, typed(args.binary, src)["canonical"]),
                  "SELECT * FROM " + call + " ORDER BY 1")
    for tail in (" WHERE true LIMIT 0", " ORDER BY 1 LIMIT 1"):
        pagination_control(args, db, path, (src, typed(args.binary, src)["canonical"]), "SELECT * FROM " + call + tail)
    contexts = [dict(tables=[], routineNamedCall="SELECT * FROM " + frag) for frag in [
        call + " LIMIT 1+1", call + "; SELECT 2",
        call.replace("public.", ""), call.replace("public.", "other."),
        "ROWS FROM (" + call + ", " + call + ")",
        "public.f(int4range(3,1))", "public.f(int4range(1::bigint,2))",
        "public.f(other.int4range(1,2))", "public.f(int4range(x,y))",
        "public.f(NULL::custom)", "public.f(int4range(1,2,'[]'))"]]
    contexts.append(dict(tables=[], routineNamedCall="SELECT * FROM " + call,
                         routineInvocationTypes=["int4range"]))
    filter_control(args, db, path, (src, typed(args.binary, src)["canonical"]),
                   "SELECT * FROM " + call + " WHERE true", "scan")
    for ctx in contexts:
        path.write_text(json.dumps(ctx))
        for form in (src, typed(args.binary, src)["canonical"]):
            for tier in ("contract", "checked"):
                doc = assurance(args.binary, form, tier, path)
                require(doc["status"] == "unsupported" and "declaredRange" not in doc, (ctx, doc))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    input_pin = LEGACY_PAIRS if args.baseline else PAIRS
    totals, inputs = Counter(), []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "schema.json"
        for forms, proc in functions(args.binary, baseline=args.baseline):
            for call in cases(proc):
                inputs.append((forms[1], call))
                totals[compare(args, db, path, forms, proc, call)] += 1
        controls(args, db, path)
    require(len(inputs) == len(set(inputs)) and digest(encoded(inputs)) == input_pin, "changed FROM cases")
    require(len({f for f, _ in inputs}) == 80 and totals == EXPECTED, totals)
    print("SQL FROM pairs", len(inputs), dict(sorted(totals.items())))


if __name__ == "__main__":
    main()
