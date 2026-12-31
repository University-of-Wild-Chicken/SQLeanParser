#!/usr/bin/env python3
"""Compare GROUP BY and HAVING over polymorphic function scans with PostgreSQL 16.15."""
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
        yield "SELECT * FROM " + name + "(NULL) t GROUP BY TRUE"
        yield "SELECT missing FROM " + name + "(1) t GROUP BY 1 ORDER BY 1"
        return
    layout = proc.get("parameterLayout", {})
    width = max(1, sum(m in ("b", "o", "t") for m in layout.get("modes", [])))
    columns = ", ".join("a" + str(i) for i in range(width))
    numeric = vectors(proc, arithmetic=True)
    basic = command(proc, numeric[0]).removeprefix("SELECT * FROM ")
    wide = command(proc, numeric[-1]).removeprefix("SELECT * FROM ")
    plain = basic + " AS t(" + columns + ")"
    rows = "LATERAL ROWS FROM (" + wide + ") WITH ORDINALITY AS t(" + columns + ", k)"
    for tail in [
        "GROUP BY " + columns, "GROUP BY t.a0 IS NULL",
        "GROUP BY 0", "GROUP BY TRUE", "GROUP BY missing", "GROUP BY o.a0",
        "GROUP BY missing HAVING a0 IS NULL ORDER BY 0",
    ]:
        yield "SELECT * FROM " + plain + " " + tail
    for head, tail in [
        ("a0 AS k", "GROUP BY k"), ("a0 AS k", "GROUP BY 1 ORDER BY k"),
        ("t.a0 AS x", "GROUP BY x HAVING x IS NULL"),
        ("a0", "GROUP BY k HAVING k"),
        ("a0", "GROUP BY k LIMIT 0"),
        ("a0", "GROUP BY k LIMIT k"),
        ("k", "GROUP BY a0,k ORDER BY t.a0"),
        ("a0", "GROUP BY 1 ORDER BY k"),
        ("DISTINCT a0", "GROUP BY k ORDER BY k"),
        ("DISTINCT ON (k) a0", "GROUP BY a0 ORDER BY k"),
        ("DISTINCT ON (k) a0", "GROUP BY k,a0 ORDER BY k LIMIT 1"),
        ("k AS x, a0 AS x", "GROUP BY x"),
        ("a0 IS NULL AS x", "GROUP BY x HAVING a0 IS NULL"),
        ("a0 IS NULL", "GROUP BY t.a0 HAVING k IS NULL"),
        ("t.*", "WHERE k GROUP BY missing HAVING k"),
        ("a0", "HAVING TRUE"),
    ]:
        yield f"SELECT {head} FROM {rows} {tail}"
    if line in (1565, 1575):
        for tail in ("GROUP BY 1", "GROUP BY k", "GROUP BY a LIMIT 0", "WHERE FALSE GROUP BY 1"):
            yield f"SELECT a FROM {name}(2147483647) WITH ORDINALITY t(a,k) {tail}"


def record_calls(key):
    name = "public." + ("array_to_set" if key in ("532", "550") else key)
    if key == "single_col":
        for head, tail in [("t", "t"), ("t", "i"), ("i", "t"), ("*", "1")]:
            yield f"SELECT {head} FROM {name}(1) t(i int) GROUP BY {tail}"
        return
    for args in (("1", "b=>NULL, a=>1") if key in ("simple_row", "common_row")
                 else ("ARRAY[1,NULL]", "NULL::int[]")):
        fn = f"{name}({args})"
        for head, tail in [
            ("*", "1,2 ORDER BY 1,2"), ("t.*", "t"), ("t", "t ORDER BY t"),
            ("t", "i,v"), ("i AS v", "v"), ("v", "1 HAVING i IS NULL"),
        ]:
            yield f"SELECT {head} FROM {fn} AS t(i int,v int) GROUP BY {tail}"
        for tail in ("1,2", "i", "v", "i,v HAVING missing"):
            yield f"SELECT * FROM {fn} AS t(i int,v bool) GROUP BY {tail}"
        yield f"SELECT * FROM {fn} AS t(i int,i int) GROUP BY TRUE"
        yield f"SELECT TRUE FROM ROWS FROM ({fn} AS (i int,v int)) AS t(a,a) GROUP BY a"


def population(binary, *, baseline=False):
    for lang, forms, proc, line in declarations(binary, baseline=baseline):
        yield lang, forms, calls(proc, line)
    for key, source, canon in record_declarations(binary):
        yield "record", (source, canon), record_calls(key)


LEGACY_PAIRS = "2bbf087275dc34960e0fcd54d95e790fe09f73c7d9f4809e5ced46b43f015ada"
PAIRS = "b84a4ba11359bdb9e44a4ad3feb23a4bd4d027af2ef77646ed3c2c619271da0e"
OBSERVATIONS = "d9a46bb3802afe2828e060b990ba9e3f3560e1245a62dddc20612a2b15ef1401"
EXPECTED = {
    "sql": {
        "00000": 400,
        "42803": 560,
        "42P10": 320,
        "42601": 80,
        "42703": 160,
        "42P01": 80,
        "42804": 160,
        "42702": 80
    },
    "plpgsql": {
        "00000": 89,
        "42803": 121,
        "42P10": 68,
        "42601": 17,
        "42703": 34,
        "42P01": 17,
        "42804": 34,
        "42702": 17,
        "42883": 2,
        "22003": 2
    },
    "record": {
        "00000": 28,
        "42803": 74,
        "42P13": 10,
        "42703": 12,
        "42701": 12,
        "42702": 12
    }
}


def check_binding(call, obs, doc):
    state = obs["sqlstate"]
    ctx = (call, obs, doc)
    group = doc.get("rangeGrouping")
    projected = doc.get("rangeProjection")
    source = doc.get("declaredRange") or doc.get("recordCall")
    if state == "42883":
        require(doc["namedCall"]["sqlstate"] == state and not projected and not group, ctx)
        return
    require(doc["namedCall"]["stage"] == "bound", ctx)
    if state == "42701":
        require(source["sqlstate"] == state and not projected and not group, ctx)
        return
    cols = projected["columns"]
    if " WHERE k GROUP" in call:
        require(doc["rangeFilter"]["sqlstate"] == state == "42804" and not group and not source, ctx)
        return
    if call.endswith("LIMIT k"):
        require(doc["rangePagination"]["sqlstate"] == state == "42P10" and not group and not source, ctx)
        return
    require(group and group["having"] == (" HAVING " in call), ctx)
    if group["stage"] != "bound":
        require(not source and not doc.get("routineBodySkipped") and group["sqlstate"] == state, ctx)
        if state == "42803":
            require(group["stage"] == "ungrouped" and "rangePagination" not in doc, ctx)
        elif "ORDER BY 0" in call:
            require(group["stage"] == "order" and group["keyIndex"] == 0, ctx)
        elif " HAVING " in call:
            require(group["stage"] == "having", ctx)
        elif "SELECT DISTINCT" in call:
            require(group["stage"] == "prefix", ctx)
        else:
            require(group["stage"] == "group" and group["keyIndex"] == 0, ctx)
        return
    require("sqlstate" not in group and len(cols) <= group["width"] <= 1664, ctx)
    for key in ("groupTargets", "orderTargets", "distinctTargets"):
        require(all(0 <= i < group["width"] for i in group[key]), ctx)
    if " GROUP BY k,a0 ORDER BY k" in call:
        require(group["groupTargets"] == [1, 0] and group["width"] == 2 and
                group["orderTargets"] == group["distinctTargets"] == [1], ctx)
    if state != "00000":
        require(state in ("22003", "42P13") and source, ctx)
        return
    require([[c["name"], format_name(c["type"])] for c in cols] == obs["fields"], ctx)
    require(all(c["nullable"] or all(row[i] is not None for row in obs["rows"])
                for i, c in enumerate(cols)), ctx)
    if "2147483647" in call:
        require(doc.get("routineBodySkipped") and not source and not obs["rows"], ctx)


def compare(args, db, path, forms, call, seen):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    obs, other = [observe(db, form, call) for form in forms]
    require(obs == other, (forms, call, obs, other))
    futures = [args.pool.submit(assurance, args.binary, form, tier, path)
               for form in forms for tier in ("contract", "checked")]
    docs = [future.result() for future in futures]
    doc = docs[0]
    ctx = (forms, call, obs, doc)
    keys = ("namedCall", "declaredRange", "recordCall", "rangeProjection", "rangeFilter", "rangeOrder", "rangeDistinctOn", "rangePagination", "rangeGrouping")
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


def control(args, db, path, src, query, state, defer=False):
    obs = observe(db, src, query)
    require(obs["sqlstate"] == state, (query, obs))
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=query)))
    for tier, ok, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
        doc = assurance(args.binary, src, tier, path)
        if args.baseline or defer:
            require(doc["status"] == "unsupported" and "rangeGrouping" not in doc, (query, doc))
        elif state == "00000":
            require(doc["status"] == ok, (query, doc))
        else:
            require(doc["status"] == bad and doc["diagnostic"]["code"] == "postgresql." + state, (query, doc))
    return doc


def controls(args, db, path):
    src = "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT $1'"
    fn = "public.f(1) WITH ORDINALITY t(a,k)"
    for head, tail, state, stage, targets in [
        ("a AS k", "GROUP BY k", "42803", "ungrouped", [1]),
        ("a AS k", "GROUP BY 1 ORDER BY k", "00000", "bound", [0]),
        ("k AS t", "GROUP BY t", "00000", "bound", [0]),
        ("a AS x, a AS x", "GROUP BY x", "00000", "bound", [0]),
        ("NULL AS x, NULL AS x", "GROUP BY 1,x", "42702", "group", None),
        ("NULL AS x, NULL AS x", "GROUP BY 1,2,x", "00000", "bound", [0, 1, 0]),
        ("a", "GROUP BY 1,missing,0", "42703", "group", None),
        ("a", "GROUP BY 1 HAVING k ORDER BY missing", "42804", "having", None),
        ("a", "GROUP BY 1 HAVING t.k IS NULL", "42803", "ungrouped", [0]),
        ("a", "GROUP BY ()", "42803", "ungrouped", []),
        ("TRUE", "GROUP BY ()", "00000", "bound", []),
        ("TRUE", "HAVING TRUE", "00000", "bound", []),
        ("a,k", "GROUP BY (a,k)", "00000", "bound", [0, 1]),
        ("a", "GROUP BY ALL a, a", "00000", "bound", [0, 0]),
        ("a", "GROUP BY DISTINCT a", "00000", "bound", [0]),
        ("a IS NULL", "GROUP BY NULL IS NOT DISTINCT FROM t.a", "00000", "bound", [0]),
        ("a", "GROUP BY a IS NULL", "42803", "ungrouped", [1]),
        ("a", "GROUP BY k LIMIT -1", "42803", "ungrouped", [1]),
        ("a", "GROUP BY k LIMIT TRUE", "42804", None, None),
        ("DISTINCT ON (missing) a", "GROUP BY 0", "42P10", "group", None),
        ("DISTINCT ON (missing) a", "GROUP BY k", "42703", "distinct", None),
        ("DISTINCT ON (a) a", "GROUP BY k ORDER BY k", "42P10", "prefix", [1]),
    ]:
        query = f"SELECT {head} FROM {fn} {tail}"
        doc = control(args, db, path, src, query, state)
        if not args.baseline:
            if stage is None:
                require(doc["rangePagination"]["sqlstate"] == state and "rangeGrouping" not in doc, doc)
            else:
                group = doc["rangeGrouping"]
                require(group["stage"] == stage and group.get("groupTargets") == targets, (query, doc))
                if stage == "group" and "," in tail:
                    require(group["keyIndex"] == 1, doc)
    for n, tail, stage, state in [
        (1663, "GROUP BY a,k ORDER BY k", "bound", "00000"),
        (1664, "GROUP BY a,k ORDER BY k", "width", "54011"),
        (1664, "GROUP BY k", "ungrouped", "42803"),
        (1665, "GROUP BY 1 LIMIT TRUE", None, "42804"),
    ]:
        query = "SELECT " + ",".join(["a"] * n) + " FROM " + fn + " " + tail
        doc = control(args, db, path, src, query, state)
        if not args.baseline:
            if stage is None:
                require(doc["rangePagination"]["sqlstate"] == state and "rangeGrouping" not in doc, doc)
            else:
                require(doc["rangeGrouping"]["stage"] == stage, (query, doc))
    pl = "CREATE FUNCTION f(x anyelement) RETURNS anyelement LANGUAGE plpgsql {} AS 'BEGIN RETURN x+1; END'"
    query = "SELECT a FROM public.f(2147483647) t(a) GROUP BY a "
    for volatility, state in (("IMMUTABLE", "22003"), ("VOLATILE", "00000")):
        for tail in ("HAVING FALSE", "LIMIT 0"):
            defer = tail == "HAVING FALSE" or volatility == "IMMUTABLE"
            control(args, db, path, pl.format(volatility), query + tail, state, defer=defer)
    for tail in ["GROUP BY ROLLUP(a)", "GROUP BY CUBE(a)", "GROUP BY GROUPING SETS ((a),())",
                 "GROUP BY a+1", "GROUP BY 1 FOR UPDATE", "GROUP BY a HAVING count(*) > 0",
                 "GROUP BY a HAVING a IS NULL AND k IS NULL", "GROUP BY a; SELECT 1"]:
        call = f"SELECT a FROM {fn} {tail}"
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
        doc = assurance(args.binary, src, "contract", path)
        require(doc["status"] == "unsupported" and "rangeGrouping" not in doc, (tail, doc))


def row_checks(args, db, path, forms):
    fn = "public.unnest(ARRAY[2,NULL,1,2]) WITH ORDINALITY t(a,k)"
    for tail, values in [
        ("GROUP BY a ORDER BY a", ["1", "2", None]),
        ("GROUP BY 1 HAVING t.a IS NOT NULL ORDER BY 1 DESC", ["2", "1"]),
        ("GROUP BY a,k ORDER BY a,k LIMIT 2 OFFSET 1", ["2", "2"]),
        ("WHERE a IS NULL GROUP BY 1 HAVING a IS NULL", [None]),
    ]:
        query = f"SELECT a FROM {fn} {tail}"
        for form in forms:
            doc = control(args, db, path, form, query, "00000")
            rows = observe(db, form, query)["rows"]
            require(rows == [[v] for v in values], (query, rows))
            if not args.baseline:
                require(doc["rangeGrouping"]["stage"] == "bound", doc)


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
        checked_rows = False
        for lang, forms, queries in population(args.binary, baseline=args.baseline):
            if lang == "sql" and "function unnest(" in forms[0]:
                row_checks(args, db, path, forms)
                checked_rows = True
            for call in queries:
                pairs.append([lang, *forms, call])
                result = compare(args, db, path, forms, call, seen[lang])
                results.append(result)
                counts[lang][result[0]] += 1
    require(checked_rows, "missing unnest row comparison")
    require(len(pairs) == len(set(map(tuple, pairs))) and digest(encoded(pairs)) == input_pin,
            "grouping caller drift")
    require(len({p[2] for p in pairs}) == 105 and counts == EXPECTED and digest(encoded(results)) == OBSERVATIONS,
            (counts, digest(encoded(results))))
    print("Range grouping", len(pairs), {lang: dict(sorted(c.items())) for lang, c in counts.items()}, input_pin)


if __name__ == "__main__":
    main()
