#!/usr/bin/env python3
"""Compare aggregate targets and filters over polymorphic function scans with PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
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
        yield "SELECT COUNT(*) FROM " + name + "(NULL) t"
        yield "SELECT MAX(missing) FROM " + name + "(1) t"
        return
    layout = proc.get("parameterLayout", {})
    width = max(1, sum(m in ("b", "o", "t") for m in layout.get("modes", [])))
    columns = ", ".join("a" + str(i) for i in range(width))
    numeric = vectors(proc, arithmetic=True)
    basic = command(proc, numeric[0]).removeprefix("SELECT * FROM ")
    wide = command(proc, numeric[-1]).removeprefix("SELECT * FROM ")
    plain = basic + " AS t(" + columns + ")"
    rows = "LATERAL ROWS FROM (" + wide + ") WITH ORDINALITY AS t(" + columns + ", k)"
    for head in [
        "count(*), count(a0) AS n", "count(DISTINCT t.a0)",
        "count(*) FILTER (WHERE a0 IS NULL)", "count(a0 IS NULL)",
        "count(missing)", "min(o.a0)", "sum(a0 IS NULL)", "avg(a0 IS NULL)",
        "count(*) FILTER (WHERE o.a0)", "sum(a0 IS NULL) FILTER (WHERE missing)",
        "a0, count(*)", "count(a0), t.*", "count(*), missing",
    ]:
        yield "SELECT " + head + " FROM " + plain
    for head, end in [
        ("min(k), max(k), sum(k), avg(k)", ""), ("count(*) FILTER (WHERE k)", ""),
        ("sum(k) FILTER (WHERE a0 IS NOT NULL)", ""), ("count(a0) FILTER (WHERE FALSE)", ""),
        ("a0 AS v, count(*)", "a0"), ("k AS v, count(*)", "v"),
        ("count(*), k", "2"), ("count(*), k", "1"),
        ("k AS a0, count(*)", "a0"), ("k, count(*) AS n", "n"),
        ("min(k)", "o.k"), ("avg(k)", "missing"), ("max(k)", "0"),
        ("k IS NULL, count(*)", "k"), ("k, count(*)", "k IS NULL"),
    ]:
        yield f"SELECT {head} FROM {rows}" + (" GROUP BY " + end if end else "")
    if line in (1565, 1575):
        yield "SELECT count(*) FILTER (WHERE FALSE) FROM " + name + "(2147483647) t(a)"
        yield "SELECT sum(a IS NOT NULL) FROM " + name + "(2147483647) t(a)"


def record_calls(key):
    name = "public." + ("array_to_set" if key in ("532", "550") else key)
    if key == "single_col":
        for head in ("count(*)", "count(t)", "SUM(i)", "avg(t.i)", "i, count(*)"):
            yield f"SELECT {head} FROM {name}(1) t(i int)"
        return
    for args in (("1", "b=>NULL, a=>1") if key in ("simple_row", "common_row")
                 else ("ARRAY[1,NULL]", "NULL::int[]")):
        fn = f"{name}({args})"
        for head in ("count(t)", "count(*), avg(i), sum(v)", "min(i), max(v)", "i, count(v)", "count(unknown_col)"):
            yield f"SELECT {head} FROM {fn} AS t(i int,v int)"
        for head in ("count(*)", "count(i) FILTER (WHERE v)", "sum(v)", "count(*) FILTER (WHERE i)"):
            yield f"SELECT {head} FROM {fn} AS t(i int,v bool)"
        yield f"SELECT count(*) FROM {fn} AS t(i int,i int)"
        yield f"SELECT count(a) FROM ROWS FROM ({fn} AS (i int,v int)) AS t(a,a)"
        yield f"SELECT count(*) FROM {fn} AS t(i int,v int) GROUP BY t"


def population(binary, *, baseline=False):
    for lang, forms, proc, line in declarations(binary, baseline=baseline):
        yield lang, forms, calls(proc, line)
    for key, source, canon in record_declarations(binary):
        yield "record", (source, canon), record_calls(key)


LEGACY_PAIRS = "2479efbc8402d9430c0b0a3e846f82a8de9d8865730ecc66e95d0a26e6abe7dc"
PAIRS = "d0ea661a4a1e0b73a125c639441e9b69cadf7843f70118a90780c31c82e71152"
OBSERVATIONS = "0c09d008c7ed627148b87e98cc6f44774baf3ecdd49195a0e1ec4303eb3a4dcd"
EXPECTED = {'sql': {'00000': 880,
         '42703': 320,
         '42803': 480,
         '42804': 80,
         '42883': 160,
         '42P01': 240,
         '42P10': 80},
 'plpgsql': {'00000': 187,
             '22003': 2,
             '42703': 68,
             '42803': 102,
             '42804': 17,
             '42883': 38,
             '42P01': 51,
             '42P10': 17},
 'record': {'00000': 56,
            '42701': 12,
            '42702': 12,
            '42703': 12,
            '42803': 13,
            '42804': 12,
            '42883': 12,
            '42P13': 20}}


def check_binding(call, obs, doc):
    state = obs["sqlstate"]
    ctx = (call, obs, doc)
    result = doc.get("rangeAggregate")
    if not result:
        require(state in ("42883", "42701") and (doc.get("namedCall", {}).get("sqlstate") == state or
                doc.get("recordCall", {}).get("sqlstate") == state), ctx)
        return
    require(doc["namedCall"]["stage"] == "bound" and "rangeProjection" not in doc, ctx)
    if result["stage"] != "bound":
        require(result["sqlstate"] == state and not doc.get("routineBodySkipped") and
                "declaredRange" not in doc and "recordCall" not in doc, ctx)
        idx = result.get("index")
        if result["stage"] in ("group", "aggregateKey"):
            require(idx == 0 and " GROUP BY " in call, ctx)
        elif result["stage"] == "ungrouped":
            require(idx is None and state == "42803", ctx)
        elif result["stage"] == "projection":
            require(idx == 1 and state == "42703", ctx)
        elif result["stage"] == "signature":
            require(idx == 0 and state == "42883", ctx)
        elif result["stage"] == "filter":
            require(idx == 0 and state in ("42804", "42P01", "42703"), ctx)
        else:
            require(idx == 0 and result["stage"] == "argument" and state in ("42P01", "42703", "42702"), ctx)
        return
    require(result["aggregateTargets"] and all(0 <= idx < len(result["columns"])
            for idx in result["aggregateTargets"]) and all(0 <= idx < result["width"]
            for idx in result["groupTargets"]) and len(result["columns"]) <= result["width"] <= 1664, ctx)
    if state != "00000":
        require(state in ("22003", "42P13", "42883"), ctx)
        return
    cols = result["columns"]
    require([[c["name"], format_name(c["type"])] for c in cols] == obs["fields"], ctx)
    require(all(c["nullable"] or all(row[i] is not None for row in obs["rows"])
                for i, c in enumerate(cols)), ctx)


def compare(args, db, path, forms, call, seen):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    obs, other = [observe(db, form, call) for form in forms]
    # GROUP BY does not prescribe an output order. Retain duplicates.
    for result in (obs, other):
        if "rows" in result:
            result["rows"].sort(key=encoded)
    require(obs == other, (forms, call, obs, other))
    futures = [args.pool.submit(assurance, args.binary, form, tier, path)
               for form in forms for tier in ("contract", "checked")]
    docs = [future.result() for future in futures]
    doc = docs[0]
    ctx = (forms, call, obs, doc)
    keys = ("namedCall", "declaredRange", "recordCall", "rangeProjection", "rangeFilter", "rangeOrder", "rangeDistinctOn", "rangePagination", "rangeGrouping", "rangeAggregate")
    state = obs["sqlstate"]
    if args.baseline:
        require(all(d["status"] == "unsupported" and not any(k in d for k in keys) for d in docs), ctx)
    else:
        expected = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in docs] == expected * 2 and all(
            d["externalConditions"] and all(d.get(k) == doc.get(k) for k in (*keys, "diagnostic", "routineBodySkipped"))
            for d in docs), ctx)
        if state == "00000":
            require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2, ctx)
        else:
            require(doc["diagnostic"]["code"] == "postgresql." + state, ctx)
        check_binding(call, obs, doc)
    if state not in seen:
        seen.add(state)
        for form in forms:
            static = typed(args.binary, form, path)["static"]
            body = static.get("bodyAssurance", static)
            require(all(body.get(k) == doc.get(k) for k in (*keys, "status")), (ctx, body))
    return [state, obs.get("fields"), obs.get("rows")]


def controls(args, db, path):
    src = "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
    fn = "public.f(1) WITH ORDINALITY AS t(a,k)"
    for head, tail, state, stage, idx in [
        ("sum(missing) FILTER (WHERE x.k)", "", "42703", "argument", 0),
        ("count(*), sum(a IS NULL) FILTER (WHERE x.k)", "", "42P01", "filter", 1),
        ("sum(a IS NULL) FILTER (WHERE k)", "", "42804", "filter", 0),
        ("sum(a IS NULL) FILTER (WHERE false)", "", "42883", "signature", 0),
        ("count(*), absent, count(x.a)", "", "42703", "projection", 1),
        ("t.*, count(a)", "GROUP BY a", "42803", "ungrouped", None),
        ("t.*, count(a)", "GROUP BY a,k", "00000", "bound", None),
        ("count(*) AS n", "GROUP BY n,unknown", "42803", "aggregateKey", 0),
        ("k,count(a)", "GROUP BY 1,2", "42803", "aggregateKey", 1),
        ("k,count(a)", "GROUP BY 3", "42P10", "group", 0),
        ("count(*)", "WHERE FALSE", "00000", None, None),
        ("count(*)", "ORDER BY 1", "00000", None, None),
        ("count(*)", "GROUP BY ROLLUP(a)", "00000", None, None),
        ("count(*)", "HAVING count(*) > 0", "00000", None, None),
        ("sum(NULL)", "", "42725", None, None),
    ]:
        query = f"SELECT {head} FROM {fn} {tail}"
        obs = observe(db, src, query)
        require(obs["sqlstate"] == state, (query, obs))
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=query)))
        for tier, ok, bad in [("contract", "valid", "invalid"), ("checked", "checked", "rejected")]:
            doc = assurance(args.binary, src, tier, path)
            if args.baseline or stage is None:
                require(doc["status"] == "unsupported" and "rangeAggregate" not in doc, (query, doc))
            else:
                agg = doc["rangeAggregate"]
                require(doc["status"] == (ok if state == "00000" else bad)
                        and agg["stage"] == stage and agg.get("index") == idx
                        and agg.get("sqlstate", "00000") == state, (query, doc))
                if stage == "bound":
                    require(agg["groupTargets"] == [0, 1] and agg["aggregateTargets"] == [2], (query, doc))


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
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=4) as pool:
        args.pool = pool
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "schema.json"
        controls(args, db, path)
        for lang, forms, queries in population(args.binary, baseline=args.baseline):
            for call in queries:
                pairs.append([lang, *forms, call])
                result = compare(args, db, path, forms, call, seen[lang])
                results.append(result)
                counts[lang][result[0]] += 1
    require(len(pairs) == len(set(map(tuple, pairs))) == 2871 and digest(encoded(pairs)) == input_pin,
            ("changed aggregate callers", len(pairs), digest(encoded(pairs))))
    require(len({p[2] for p in pairs}) == 105 and counts == EXPECTED and digest(encoded(results)) == OBSERVATIONS,
            (counts, digest(encoded(results))))
    print("Aggregate callers", len(pairs), {lang: dict(sorted(c.items())) for lang, c in counts.items()}, input_pin)


if __name__ == "__main__":
    main()
