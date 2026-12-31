#!/usr/bin/env python3
"""Compare DISTINCT ON and sort-group references over polymorphic function scans with PostgreSQL 16.15."""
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


def query(source, distinct, targets, order="", where=""):
    base = f"SELECT DISTINCT ON ({distinct}) {targets} FROM {source}"
    return base + (" WHERE " + where if where else "") + (" ORDER BY " + order if order else "")


def calls(proc, line):
    name = "public." + sql_identifier(proc["name"])
    if line == 229:
        yield query(name + "(NULL) t", "1", "*")
        yield query(name + "(1) t", "missing", "t.*", "0")
        return
    layout = proc.get("parameterLayout", {})
    width = max(1, sum(m in ("b", "o", "t") for m in layout.get("modes", [])))
    columns = ", ".join("a" + str(i) for i in range(width))
    numeric = vectors(proc, arithmetic=True)
    call = command(proc, numeric[0]).removeprefix("SELECT * FROM ")
    wide = command(proc, numeric[-1]).removeprefix("SELECT * FROM ")
    plain = call + " AS t(" + columns + ")"
    rows = "LATERAL ROWS FROM (" + wide + ") WITH ORDINALITY AS t(" + columns + ", k)"
    for distinct, targets, order in [
        ("a0", "*", ""), ("1", "t.*,t.a0", "a0 DESC"),
        ("t.a0", "a0 AS x,t.a0 AS y", "y"),
        ("1,2", "a0 AS x,t.a0 AS y", "y"),
        ("2", "a0 AS x,t.a0 AS y", "x, y"),
        ("o.a0", "*", ""), ("0", "a0", "t.a0"), ("FALSE", "*", ""),
        ("a0, missing", "t", "t"), ("1", "missing", "absent"),
    ]:
        yield query(plain, distinct, targets, order)
    for distinct, targets, order in [
        ("k", "a0", "t.k DESC, t.a0"), ("k,a0", "t.*", "a0"),
        ("a0", "k AS a0", "k, t.a0"), ("t.a0", "k AS a0", "a0, t.a0"),
        ("a0 IS NULL", "k", "NULL IS NOT DISTINCT FROM t.a0,k"),
        ("k, t.a0", "a0", "k, t, t.a0"), ("x", "t.a0 AS x, k AS x", "2"),
        ("k, NOT k", "t.a0", "t.a0"), ("0", "*", "k, absent"),
    ]:
        yield query(rows, distinct, targets, order, "t.a0 IS NOT NULL")
    yield query(rows, "missing", "*", "0", "k")
    if line in (1565, 1575):
        for where in ("", "FALSE"):
            for order in ("1", "k"):
                yield query(name + "(2147483647) WITH ORDINALITY t(a,k)", "a", "a", order, where)


def record_calls(key):
    name = "public." + ("array_to_set" if key in ("532", "550") else key)
    if key == "single_col":
        for distinct, order in [("i", "t"), ("t", "t"), ("i", "t.i"), ("t", "i")]:
            yield query(name + "(1) t(i int)", distinct, "t", order)
        return
    for args in (("1", "b=>NULL, a=>1") if key in ("simple_row", "common_row")
                 else ("ARRAY[1,NULL]", "NULL::int[]")):
        fn = f"{name}({args})"
        for distinct, fields, order in [
            ("v", "i", "v DESC NULLS LAST, i"), ("i,v", "v", "v,i"),
            ("3", "t.*", "i"), ("x", "i AS x,v AS x", ""), ("v", "i", "i"),
            ("t", "t", "t.i IS NULL"), ("t IS NULL", "i", "t IS NOT DISTINCT FROM NULL"),
        ]:
            yield query(fn + " AS t(i int,v int)", distinct, fields, order)
        yield query(fn + " AS t(i int,i text)", "0", "i")
        yield query(fn + " AS t(i int,v bool)", "i", "*", "1")
        yield query(fn + " AS t(i int,v bool)", "i", "*", "2")
        yield query("ROWS FROM (" + fn + " AS (i int,v int)) AS t(a,a)", "a", "t.*")


def population(binary, *, baseline=False):
    for lang, forms, proc, line in declarations(binary, baseline=baseline):
        yield lang, forms, calls(proc, line)
    for key, source, canon in record_declarations(binary):
        yield "record", (source, canon), record_calls(key)


LEGACY_PAIRS = "cd058f87b8cb1e3914da14cb5ecee7198565e84a8ec892ca238c7299645b5270"
PAIRS = "ddfe157dc62708685305a6bb93dd8849b9cc39d4734cdb354c136a51004175d8"
OBSERVATIONS = "38b58281e48217ecff066995296c1ec682a67ce0e895d0d5c499da32eea78877"
EXPECTED = {
    "sql": {"00000": 560, "42P10": 400, "42703": 240, "42804": 160, "42P01": 80, "42601": 80, "42702": 80},
    "plpgsql": {"00000": 121, "42P10": 89, "42703": 51, "42804": 34, "42P01": 17, "42601": 17, "42702": 17,
                "42883": 2, "22003": 2},
    "record": {"42P10": 62, "00000": 28, "42702": 24, "42701": 12, "42P13": 10},
}


def check_binding(call, obs, doc):
    state = obs["sqlstate"]
    ctx = (call, obs, doc)
    result = doc.get("rangeDistinctOn")
    projected = doc.get("rangeProjection")
    source = doc.get("declaredRange") or doc.get("recordCall")
    where = doc.get("rangeFilter")
    if state == "42883":
        require(doc["namedCall"]["sqlstate"] == state and not projected and not result and not where, ctx)
        return
    require(doc["namedCall"]["stage"] == "bound", ctx)
    if state == "42701":
        require(source["sqlstate"] == state and not projected and not result, ctx)
        return
    if ") missing FROM " in call:
        require(state == "42703" and projected["sqlstate"] == state and not result and not source, ctx)
        return
    cols = projected["columns"]
    if " WHERE k " in call:
        require(where == {"sqlstate": "42804"} and not result and not source, ctx)
        return
    if call.endswith(" ORDER BY k, absent"):
        require(result == {"stage": "order", "keyIndex": 1, "sqlstate": "42703"} and state == "42703", ctx)
        return
    if result["stage"] == "distinct":
        require(result["sqlstate"] == state and state in ("42703", "42702", "42P01", "42601", "42804", "42P10"), ctx)
        second = call.startswith(("SELECT DISTINCT ON (k, NOT", "SELECT DISTINCT ON (a0, missing"))
        require(result["keyIndex"] == int(second), ctx)
        if state == "42P10":
            require(call.startswith(("SELECT DISTINCT ON (0)", "SELECT DISTINCT ON (3)")), ctx)
        return
    require(result["stage"] in ("prefix", "bound"), ctx)
    on = result["distinctTargets"]
    order = result["orderTargets"]
    require(len(on) == len(call.partition(") ")[0].split(",")), ctx)
    require(len(order) == (len(call.partition(" ORDER BY ")[2].split(",")) if " ORDER BY " in call else 0), ctx)
    require(all(0 <= i < result["width"] for i in on + order), ctx)
    # Compare the relevant prefix independently of the Lean list scan.
    unique = list(dict.fromkeys(order))
    initial = set(unique[:len(set(on))])
    mismatch = not initial.issubset(set(on))
    require(mismatch == (state == "42P10") == (result["stage"] == "prefix"), ctx)
    if state == "42P10":
        require(result["sqlstate"] == state and not source and not doc.get("routineBodySkipped"), ctx)
        return
    if state in ("22003", "42P13"):
        require(source and not doc.get("routineBodySkipped"), ctx)
        return
    require(state == "00000" and [[c["name"], format_name(c["type"])] for c in cols] == obs["fields"], ctx)
    require(all(c["nullable"] or all(row[i] is not None for row in obs["rows"])
                for i, c in enumerate(cols)), ctx)
    if " WHERE FALSE " in call:
        require(where["plan"] == "empty" and not source and doc["routineBodySkipped"] and not obs["rows"], ctx)
    else:
        require(source and (not doc.get("routineBodySkipped") or doc["strictOnNullInput"]), ctx)


def compare(args, db, path, forms, call, seen):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    obs, other = [observe(db, form, call) for form in forms]
    require(obs == other, (forms, call, obs, other))
    futures = [args.pool.submit(assurance, args.binary, form, tier, path)
               for form in forms for tier in ("contract", "checked")]
    docs = [future.result() for future in futures]
    doc = docs[0]
    ctx = (forms, call, obs, doc)
    keys = ("namedCall", "declaredRange", "recordCall", "rangeProjection", "rangeFilter", "rangeOrder", "rangeDistinctOn")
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
    for distinct, fields, order, state, on, keys, width in [
        ("a", "*", "1", "00000", [0], [0], 2),
        ("a", "*", "1 USING <", "00000", [0], [0], 2),
        ("t.a", "k", "a USING OPERATOR(pg_catalog.>),k", "00000", [1], [1, 0], 2),
        ("t.a", "k", "k USING OPERATOR(pg_catalog.<),a", "42P10", [1], [0, 1], 2),
        ("t.a", "a,a", "2", "42P10", [0], [1], 2),
        ("2,1", "a,a", "2", "00000", [1, 0], [1], 2),
        ("2,1", "a,a", "2, k", "42P10", [1, 0], [1, 2], 3),
        ("2,1", "a,a", "2, k, 1", "42P10", [1, 0], [1, 2, 0], 3),
        ("1,1", "k", "1,a,1", "00000", [0, 0], [0, 1, 0], 2),
        ("k", "a AS k", "t.k", "42P10", [0], [1], 2),
        ("a", "k", "a USING >,k,a USING <", "00000", [1], [1, 0, 1], 2),
        ("a IS NULL", "k", "NULL IS NOT DISTINCT FROM t.a", "00000", [1], [1], 2),
        ("1,x", "NULL AS x,NULL AS x", "", "00000", [0, 0], [], 2),
        ("1,x", "NULL AS x,NULL AS x", "1", "42702", [], [], 2),
        ("1,x", "NULL AS x,NULL AS x", "1,2", "00000", [0, 0], [0, 1], 2),
        ("1", "k", "a, 2", "42P10", [], [], 2),
        ("x IS NULL", "a AS x", "", "42703", [], [], 1),
        ("a,missing", "k", "k", "42703", [], [], 2),
        ("-1", "t", "", "42P10", [], [], 1),
        ("2147483648", "*", "missing", "42703", [], [], 2),
        ("'1'", "*", "", "42601", [], [], 2),
        ("2.0", "*", "", "42601", [], [], 2),
    ]:
        check_control(args, db, path, src, query(fn, distinct, fields, order), state, on, keys, width)
    for n, distinct, order, state in [(1663, "k,k", "k", "00000"), (1664, "k", "", "54011"),
                                       (1664, "a", "k", "42P10"), (1665, "missing", "", "42703")]:
        check_control(args, db, path, src, query(fn, distinct, ",".join(["a"] * n), order), state,
                      [1663, 1663] if n == 1663 else [0], [n], n + 1)
    check_control(args, db, path, src, query(fn, "k", "a", "a LIMIT 0"), "42P10", [1], [0], 2)
    for sql in [
        query(fn, "t.unknown", "*"), query(fn, "1", "*", "1 USING ="),
        query(fn, "a", "*", "a USING OPERATOR(public.>)"),
        query(fn, "k", "a", "a LIMIT 1+1"), query(fn, "a+1", "k"),
        query(fn, "k IS NULL AND a IS NULL", "a", "1"),
    ]:
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=sql)))
        doc = assurance(args.binary, src, "contract", path)
        require(doc["status"] == "unsupported" and "rangeDistinctOn" not in doc, (sql, doc))


def check_control(args, db, path, src, sql, state, on, keys, width):
    obs = observe(db, src, sql)
    require(obs["sqlstate"] == state, (sql, obs))
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=sql)))
    for tier, status in (("contract", "valid"), ("checked", "checked")):
        doc = assurance(args.binary, src, tier, path)
        if args.baseline:
            require(doc["status"] == "unsupported", (sql, doc))
            continue
        result = doc["rangeDistinctOn"]
        if state == "00000":
            require(doc["status"] == status and result["stage"] == "bound", (sql, doc))
        else:
            require(result["sqlstate"] == state and doc["diagnostic"]["code"] == "postgresql." + state, (sql, doc))
        if state == "42P10" and on:
            require(result["stage"] == "prefix", result)
        if result["stage"] in ("prefix", "bound"):
            require((result["distinctTargets"], result["orderTargets"], result["width"]) == (on, keys, width), (sql, doc))
        if state == "54011":
            require(result["stage"] == "width" and result["width"] == 1665, result)


def row_checks(args, db, path, forms):
    fn = "public.unnest(ARRAY[2,NULL,1,2]) WITH ORDINALITY AS t(a,k)"
    for order, rows in [
        ("a,k", [["1", "3"], ["2", "1"], [None, "2"]]),
        ("a DESC,k DESC", [[None, "2"], ["2", "4"], ["1", "3"]]),
        ("a USING <,k USING OPERATOR(pg_catalog.>)", [["1", "3"], ["2", "4"], [None, "2"]]),
    ]:
        call = query(fn, "a", "a,k", order)
        outcome = compare(args, db, path, forms, call, set())
        require(outcome[0] == "00000" and outcome[-1] == rows, (call, outcome))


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
            "DISTINCT ON caller drift")
    require(len({p[2] for p in pairs}) == 105 and counts == EXPECTED and digest(encoded(results)) == OBSERVATIONS,
            (counts, digest(encoded(results))))
    print("Range DISTINCT ON", len(pairs), {lang: dict(sorted(c.items())) for lang, c in counts.items()}, input_pin)


if __name__ == "__main__":
    main()
