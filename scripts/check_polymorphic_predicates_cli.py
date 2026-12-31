#!/usr/bin/env python3
"""Check predicates over a single SQL or PL/pgSQL function range against PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import typed
from check_polymorphic_projection_cli import declarations
from check_polymorphic_record_projection_cli import declarations as record_declarations
from check_polymorphic_source_calls import digest, encoded
from check_polymorphic_targets_cli import format_name
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, command, observe, vectors


def calls(proc, line):
    name = "public." + sql_identifier(proc["name"])
    if line == 229:
        yield "SELECT t IS NULL FROM " + name + "(NULL) AS t"
        yield "SELECT missing IS FALSE FROM " + name + "(1) AS t"
        return
    layout = proc.get("parameterLayout", {})
    width = max(1, sum(m in ("b", "o", "t") for m in layout.get("modes", [])))
    columns = ", ".join("a" + str(i) for i in range(width))
    numeric = vectors(proc, arithmetic=True)
    call = command(proc, numeric[0]).removeprefix("SELECT * FROM ")
    wide = command(proc, numeric[-1]).removeprefix("SELECT * FROM ")
    bare = call + " AS t(" + columns + ")"
    ordinal = "LATERAL ROWS FROM (" + wide + ") WITH ORDINALITY AS t(" + columns + ", k)"
    for targets in [
        "a0, a0 IS NULL, t.a0 IS NOT NULL AS present",
        "t, t IS NULL, t IS NOT NULL, t IS DISTINCT FROM NULL, NULL IS NOT DISTINCT FROM t",
        "NOT (t.a0 IS NULL OR a0 IS NOT DISTINCT FROM NULL), t.*",
        "t.a0 IS TRUE AS ok",
        "NOT a0, missing IS NOT UNKNOWN",
        "a0 IS NOT NULL AS ok, ok IS NOT FALSE",
        "a0 IS NULL AND absent IS UNKNOWN, bad.*",
        "FALSE AND (bad.f IS NULL)",
    ]:
        yield "SELECT " + targets + " FROM " + bare
    for targets in [
        "t.*, NOT (k IS NOT NULL) AS absent, (t IS NULL) IS FALSE",
        "a0 IS NULL, (k IS NOT NULL AND t IS DISTINCT FROM NULL) IS NOT UNKNOWN",
        "TRUE OR t.k",
        "k AND missing IS NULL",
        "t.*, k IS NOT NULL, (x.y IS TRUE) OR t.k",
    ]:
        yield "SELECT " + targets + " FROM " + ordinal
    yield "SELECT NOT (t.dup IS NULL) FROM " + call + " WITH ORDINALITY AS t(dup,dup)"
    yield "SELECT missing IS NULL FROM " + call + " AS t(" + columns + ", excess)"
    yield "SELECT bad.x IS NULL FROM " + name + "(absent=>1) AS t"
    if proc["strict"]:
        args = ["NULL::" + t for t in numeric[0]["types"]]
        if layout.get("variadic"):
            args[-1] = "VARIADIC " + args[-1]
        yield "SELECT a0 IS NULL FROM " + name + "(" + ", ".join(args) + ") AS t(" + columns + ")"
    if line in (1565, 1575):
        for target in ["t IS NOT NULL", "t IS TRUE", "absent IS NOT NULL"]:
            yield "SELECT " + target + " FROM " + name + "(2147483647) AS t(a0)"
    if line is None and proc["name"] == "dup" and proc["args"] == [2283] and proc["result"] == 2283:
        for arg in ("true", "false", "NULL::boolean"):
            for items in [
                "a, NOT a, a AND TRUE, a OR FALSE",
                "t IS TRUE, t IS NOT FALSE, t IS UNKNOWN, t IS NOT UNKNOWN",
                "a IS FALSE AND TRUE OR t.a IS NOT TRUE",
                "a AND t.a IS NULL AS flag, t.a OR NOT t.a AS complement",
                "a IS NOT DISTINCT FROM NULL, NULL IS DISTINCT FROM a",
            ]:
                yield "SELECT " + items + " FROM " + name + "(" + arg + ") AS t(a)"


def record_calls(key):
    name = "public." + ("array_to_set" if key in ("532", "550") else key)
    if key == "single_col":
        yield "SELECT t IS TRUE FROM " + name + "(true) AS t(a boolean)"
        yield "SELECT a IS TRUE, NOT a, t IS NULL FROM " + name + "(true) AS t(a boolean)"
        return
    for args in (("1", "b=>NULL, a=>1") if key in ("simple_row", "common_row")
                 else ("ARRAY[1,NULL]", "NULL::int[]")):
        fn = f"{name}({args})"
        for items in ["t.*, t IS NULL, t IS NOT NULL, t IS DISTINCT FROM NULL, t IS NOT DISTINCT FROM NULL",
                      "t.i IS NULL OR NOT (t.v IS NOT NULL)", "v IS NOT UNKNOWN", "t IS NULL, NOT missing"]:
            yield "SELECT " + items + " FROM " + fn + " AS t(i int,v int)"
        yield "SELECT NOT t.a FROM ROWS FROM (" + fn + " AS (i int,v int)) AS t(a,a)"
        yield "SELECT missing IS NULL FROM " + fn + " AS t(a int, a text)"
        yield "SELECT t IS NULL FROM " + fn + " AS t(i int, v bool)"


def population(binary, *, baseline=False):
    for lang, forms, proc, line in declarations(binary, baseline=baseline):
        yield lang, forms, calls(proc, line)
    for key, source, canon in record_declarations(binary):
        yield "record", (source, canon), record_calls(key)


LEGACY_PAIRS = "c6ae25d682695ec447c948a7975d4b103d219f448dbeca850bfff6228faf8885"
PAIRS = "082fcb922d4d5f9b10534098fb1467d4fb188aae0b219f198540d8e93d3214e9"
OBSERVATIONS = "0bdb5cbc227d3ddb93d57a80c53bdc2450c6173d6e9ef7fb3f3bd2dd5e248c8b"
EXPECTED = {
    "sql": {"00000": 425, "42804": 318, "42703": 161, "42P01": 160, "42702": 80, "42P10": 80, "42883": 80},
    "plpgsql": {"00000": 89, "42804": 66, "42703": 38, "42P01": 34, "42883": 19, "42702": 17, "42P10": 17,
                "22003": 2},
    "record": {"00000": 27, "42804": 13, "42703": 12, "42702": 12, "42701": 12, "42P13": 10},
}


def projection(lang, call, obs, doc):
    state = obs["sqlstate"]
    ctx = (lang, call, obs, doc)
    named = doc["namedCall"]
    source = doc.get("recordCall" if lang == "record" else "declaredRange")
    result = doc.get("rangeProjection")
    if state == "42883":
        require(named["sqlstate"] == state and source is None and result is None, ctx)
        return
    require(named["stage"] == "bound", ctx)
    if state in ("42P10", "42701"):
        require(source["sqlstate"] == state and result is None, ctx)
        return
    if state in ("42804", "42703", "42P01", "42702"):
        target = 2 if call.startswith("SELECT t.*, k IS NOT NULL") else int(call.startswith(
            ("SELECT a0 IS NOT NULL AS ok", "SELECT NOT a0, missing", "SELECT t IS NULL, NOT missing")))
        if state == "42804":
            target = 0
        require(source is None and result["sqlstate"] == state and result["targetIndex"] == target and
                result["visibleColumns"] and "routineBodySkipped" not in doc, ctx)
        return
    cols = result["columns"]
    if state in ("22003", "42P13"):
        require(cols[0]["type"] == "boolean" and not cols[0]["nullable"] and source, ctx)
        if state == "22003":
            require(source["stage"] == "body-execution" and source["sqlstate"] == state, ctx)
        return
    fields = [[c["name"], format_name(c["type"])] for c in cols]
    require(state == "00000" and source and fields == obs["fields"], ctx)
    require(all(c["nullable"] or all(row[i] is not None for row in obs["rows"])
                for i, c in enumerate(cols)), ctx)
    if call.startswith("SELECT a0, a0 IS NULL"):
        require(not cols[1]["nullable"] and not cols[2]["nullable"] and
                all(row[1:] == (["t", "f"] if row[0] is None else ["f", "t"]) for row in obs["rows"]), ctx)
    if call.startswith("SELECT a, NOT a,"):
        require(all(c["nullable"] for c in cols) and all(row[2:] == [row[0]] * 2 for row in obs["rows"]), ctx)


def compare(args, db, path, lang, forms, call, seen):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    obs, other = [observe(db, form, call) for form in forms]
    require(obs == other, (forms, call, obs, other))
    docs = [assurance(args.binary, form, tier, path) for form in forms for tier in ("contract", "checked")]
    doc = docs[0]
    ctx = (forms, call, obs, doc)
    keys = ("namedCall", "declaredRange", "recordCall", "rangeProjection")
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
        projection(lang, call, obs, doc)
    if state not in seen:
        seen.add(state)
        for form in forms:
            static = typed(args.binary, form, path)["static"]
            body = static.get("bodyAssurance", static)
            require(all(body.get(k) == doc.get(k) for k in (*keys, "status")), (ctx, body))
    return [state, obs.get("fields"), obs.get("rows")]


def controls(args, path):
    source = "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"
    suffix = " FROM public.f('value'::text) AS t(a)"
    for target in ("t.length IS NULL", "NOT t.unknown", "t.a IS DISTINCT FROM a", "a IS UNKNOWN OR upper(a) IS NULL",
                   "FALSE AND t.unclosed", "TRUE OR t.length IS NOT NULL", "absent IS TRUE, t.a + 2"):
        path.write_text(json.dumps(dict(tables=[], routineNamedCall="SELECT " + target + suffix)))
        for tier in ("contract", "checked"):
            doc = assurance(args.binary, source, tier, path)
            require(doc["status"] == "unsupported" and "rangeProjection" not in doc, (target, doc))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    input_pin = LEGACY_PAIRS if args.baseline else PAIRS
    pairs, results = [], []
    counts = {lang: Counter() for lang in EXPECTED}
    seen = {lang: set() for lang in EXPECTED}
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "schema.json"
        controls(args, path)
        for lang, forms, queries in population(args.binary, baseline=args.baseline):
            for call in queries:
                pairs.append([lang, *forms, call])
                result = compare(args, db, path, lang, forms, call, seen[lang])
                results.append(result)
                counts[lang][result[0]] += 1
    require(len(pairs) == len(set(map(tuple, pairs))) and digest(encoded(pairs)) == input_pin,
            "predicate caller drift")
    require(len({p[2] for p in pairs}) == 105 and counts == EXPECTED and digest(encoded(results)) == OBSERVATIONS,
            (counts, digest(encoded(results))))
    print("Range predicates", len(pairs), {lang: dict(sorted(c.items())) for lang, c in counts.items()}, input_pin)


if __name__ == "__main__":
    main()
