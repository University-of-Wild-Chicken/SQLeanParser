#!/usr/bin/env python3
"""Check ORDER BY and DISTINCT over a single SQL or PL/pgSQL function range against PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_from_cli import pagination_control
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
        yield "SELECT * FROM " + name + "(NULL) t ORDER BY 0"
        yield "SELECT DISTINCT t.* FROM " + name + "(1) t ORDER BY absent"
        return
    layout = proc.get("parameterLayout", {})
    width = max(1, sum(m in ("b", "o", "t") for m in layout.get("modes", [])))
    columns = ", ".join("a" + str(i) for i in range(width))
    numeric = vectors(proc, arithmetic=True)
    call = command(proc, numeric[0]).removeprefix("SELECT * FROM ")
    wide = command(proc, numeric[-1]).removeprefix("SELECT * FROM ")
    plain = call + " AS t(" + columns + ")"
    rows = "LATERAL ROWS FROM (" + wide + ") WITH ORDINALITY AS t(" + columns + ", k)"
    yield f"SELECT DISTINCT * FROM {plain}"
    for fields, key in [
        ("*", "1"), ("t.*, a0", f"{width+1} DESC NULLS LAST, a0"),
        ("t.*, t", f"{width+2}"), ("t.a0 AS ok", "ok DESC, t.a0 IS NULL NULLS FIRST"),
        ("a0 AS ok", "ok IS NULL"), ("a0", "a0, FALSE"),
        ("t", "o.a0"), ("a0", "a0, absent, 0"), ("a0", "-1"),
    ]:
        yield f"SELECT {fields} FROM {plain} ORDER BY {key}"
    for fields, key in [
        ("t.k AS a0", "a0, t.a0, k"), ("t.*, t.k AS a0", "a0"),
        ("DISTINCT t.a0", "k"), ("DISTINCT t.a0", "t.a0"), ("DISTINCT t.a0", "k, absent"),
        ("DISTINCT k", "k, 2"),
    ]:
        yield f"SELECT {fields} FROM {rows} WHERE t.a0 IS NOT NULL ORDER BY {key}"
    yield f"SELECT t.a0 FROM {rows} WHERE k ORDER BY missing"
    yield f"SELECT t.k FROM {rows} WHERE t.a0 IS NOT NULL ORDER BY NOT k"
    if line in (1565, 1575):
        for suffix in ("ORDER BY 1", "ORDER BY z", "WHERE FALSE ORDER BY 1", "WHERE FALSE ORDER BY z"):
            yield f"SELECT * FROM {name}(2147483647) t(a) {suffix}"


def record_calls(key):
    name = "public." + ("array_to_set" if key in ("532", "550") else key)
    if key == "single_col":
        for fields, sort in (("t", "t"), ("t", "i"), ("DISTINCT t", "t.i"), ("DISTINCT i", "t")):
            yield f"SELECT {fields} FROM {name}(1) t(i int) ORDER BY {sort}"
        return
    for args in (("1", "b=>NULL, a=>1") if key in ("simple_row", "common_row")
                 else ("ARRAY[1,NULL]", "NULL::int[]")):
        fn = f"{name}({args})"
        for fields, sort in (("i,v", "v DESC NULLS LAST"), ("DISTINCT t.*", "v,i"), ("t.*", "3"),
                             ("i AS k,v AS k", "k"), ("DISTINCT v", "i"), ("t", "t.i IS NULL")):
            yield f"SELECT {fields} FROM {fn} AS t(i int,v int) ORDER BY {sort}"
        yield f"SELECT v FROM {fn} AS t(i int,i text) ORDER BY missing"
        yield f"SELECT * FROM {fn} AS t(i int,v bool) ORDER BY 1"
        yield f"SELECT * FROM {fn} AS t(i int,v bool) ORDER BY absent"
        yield f"SELECT t.* FROM ROWS FROM ({fn} AS (i int,v int)) AS t(a,a) ORDER BY a"


def population(binary, *, baseline=False):
    for lang, forms, proc, line in declarations(binary, baseline=baseline):
        yield lang, forms, calls(proc, line)
    for key, source, canon in record_declarations(binary):
        yield "record", (source, canon), record_calls(key)


LEGACY_PAIRS = "c49ef07a0d12fda69b2220c9e6b888ad95e234ac21ef014cb6222435f2d62699"
PAIRS = "793357e2937850527e92036f0f4b588764ec52c18f507e80e416f1ce6e954d40"
OBSERVATIONS = "e416ef32cf818282b1959c6b2750fb4cf1b938e06601e80c6b3a4aa1aba02047"
EXPECTED = {
    "sql": {"00000": 480, "42P10": 320, "42703": 240, "42804": 160, "42601": 80, "42P01": 80, "42702": 80},
    "plpgsql": {"00000": 104, "42P10": 68, "42703": 55, "42804": 34, "42601": 17, "42P01": 17,
                "42702": 17, "42883": 2, "22003": 2},
    "record": {"00000": 40, "42P10": 26, "42702": 24, "42701": 12, "42703": 12, "42P13": 10},
}


def check_binding(call, obs, doc):
    state = obs["sqlstate"]
    ctx = (call, obs, doc)
    order = doc.get("rangeOrder")
    projected = doc.get("rangeProjection")
    source = doc.get("declaredRange") or doc.get("recordCall")
    where = doc.get("rangeFilter")
    if state == "42883":
        require(doc["namedCall"]["sqlstate"] == state and not projected and not order and not where, ctx)
        return
    require(doc["namedCall"]["stage"] == "bound", ctx)
    if state == "42701":
        require(source["sqlstate"] == state and not projected and not order, ctx)
        return
    cols = projected["columns"]
    if " WHERE k " in call:
        require(where == {"sqlstate": "42804"} and not order and not source, ctx)
        return
    if state in ("42702", "42703", "42P01", "42P10", "42601", "42804"):
        require(order["sqlstate"] == state and not source and not doc.get("routineBodySkipped"), ctx)
        if call.startswith("SELECT DISTINCT ") and call.endswith(
                (" ORDER BY k", " ORDER BY i", " ORDER BY t", " ORDER BY t.i")):
            require(order["minimumWidth"] == len(cols) + 1 and state == "42P10", ctx)
        else:
            require(order["keyIndex"] == int(call.endswith((", absent", ", absent, 0", ", FALSE", ", 2"))), ctx)
        return
    require(order["distinct"] == call.startswith("SELECT DISTINCT "), ctx)
    suffix = call.partition(" ORDER BY ")[2]
    keys = order["keys"]
    parts = [part.strip() for part in suffix.split(",")] if suffix else []
    require(len(keys) == len(parts), ctx)
    for part, key in zip(parts, keys, strict=True):
        label = part.split()[0]
        desc = " DESC" in part
        require(key["descending"] == desc and key["nullsFirst"] ==
                ("NULLS FIRST" in part or (desc and "NULLS LAST" not in part)), ctx)
        if label.isdigit():
            require(key["source"] == "ordinal" and key["targetIndex"] == int(label) - 1, ctx)
        elif "." not in label and any(c["name"] == label for c in cols):
            require(key["source"] == "label" and key["targetIndex"] ==
                    next(i for i, c in enumerate(cols) if c["name"] == label), ctx)
        else:
            require(key["source"] == "input" and "targetIndex" not in key, ctx)
        if "targetIndex" in key:
            require(key["type"] == cols[key["targetIndex"]]["type"], ctx)
        if part.startswith("t.a0 IS NULL"):
            require(key["type"] == "boolean", ctx)
    if call.startswith("SELECT t.k AS a0"):
        require(keys[0]["type"] == "bigint" and keys[2]["type"] == "bigint", ctx)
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
    docs = [assurance(args.binary, form, tier, path) for form in forms for tier in ("contract", "checked")]
    doc = docs[0]
    ctx = (forms, call, obs, doc)
    keys = ("namedCall", "declaredRange", "recordCall", "rangeProjection", "rangeFilter", "rangeOrder")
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
    fn = " FROM public.f(1) WITH ORDINALITY AS t(a,k) "
    for target, order, state in [
        ("a AS x,k AS x", "x", "42702"), ("a AS x,t.a AS x", "x", "00000"),
        ("NULL AS x,NULL AS x", "x", "00000"), ("NULL AS x,NULL AS x", "x,x", "42702"),
        ("NULL AS x,NULL AS x", "1,2,x", "00000"), ("NULL AS x,NULL AS x", "2,x", "42702"),
        ("a", "0", "42P10"), ("a", "2147483648", "42601"), ("a", "-2147483648", "42601"),
        ("k", "k, NULL", "42601"), ("a", "'1'", "42601"), ("k", "2.0", "42601"),
        ("a", "k, 2", "42P10"), ("a AS k", "k IS NULL", "00000"),
        ("missing", "2", "42703"), ("DISTINCT t", "a", "42P10"),
        ("DISTINCT t.*", "k", "00000"), ("DISTINCT t.*", "t", "42P10"),
        ("a", "k USING <", "00000"), ("DISTINCT a", "k USING >", "42P10"),
        ("DISTINCT a", "a IS NULL", "42P10"), ("a IS NULL AS x,k IS NULL AS x", "x", "42702"),
        ("a IS NULL AS x,NULL IS NOT DISTINCT FROM t.a AS x", "x", "00000"),
        ("DISTINCT a IS NULL", "NULL IS NOT DISTINCT FROM t.a", "00000"),
        ("DISTINCT t IS NULL", "t IS NOT DISTINCT FROM NULL", "42P10"),
        ("DISTINCT t IS DISTINCT FROM NULL", "t IS NOT NULL", "42P10"),
    ]:
        q = "SELECT " + target + fn + "ORDER BY " + order
        obs = observe(db, src, q)
        require(obs["sqlstate"] == state, (q, obs))
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=q)))
        for tier, status in (("contract", "valid"), ("checked", "checked")):
            doc = assurance(args.binary, src, tier, path)
            if args.baseline:
                require(doc["status"] == "unsupported", (q, doc))
            elif state == "00000":
                require(doc["status"] == status and len(doc["rangeOrder"]["keys"]) == len(order.split(",")), (q, doc))
            else:
                require(doc["diagnostic"]["code"] == "postgresql." + state, (q, doc))
    for n, key, state in [(1663, "k,k", "00000"), (1664, "k", "54011"),
                          (1664, "t.a", "00000"), (1665, "bad", "42703")]:
        q = "SELECT " + ",".join(["a"] * n) + fn + "ORDER BY " + key
        require(observe(db, src, q)["sqlstate"] == state, (n, key, state))
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=q)))
        doc = assurance(args.binary, src, "contract", path)
        if args.baseline:
            require(doc["status"] == "unsupported", n)
        elif state == "00000":
            require(doc["status"] == "valid" and len(doc["rangeProjection"]["columns"]) == n, n)
        else:
            require(doc["rangeOrder"]["sqlstate"] == state and doc["diagnostic"]["code"] == "postgresql." + state, n)
    pagination_control(args, db, path, (src, typed(args.binary, src)["canonical"]), "SELECT *" + fn + "ORDER BY a LIMIT 0")
    for query in [
        "SELECT a" + fn + "ORDER BY t.unknown", "SELECT DISTINCT ON (a+1) *" + fn + "ORDER BY 1",
        "SELECT a" + fn + "ORDER BY k USING =", "SELECT *" + fn + "ORDER BY a LIMIT 1+1",
        "SELECT k" + fn + "ORDER BY a+1", "SELECT k" + fn + "ORDER BY +1",
        "SELECT DISTINCT a" + fn + "ORDER BY a IS NULL AND k IS NULL",
        "SELECT a IS NULL OR k IS NULL AS x,k IS NULL AS x" + fn + "ORDER BY x",
    ]:
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=query)))
        doc = assurance(args.binary, src, "contract", path)
        require(doc["status"] == "unsupported" and "rangeOrder" not in doc, (query, doc))


def row_checks(args, db, path, forms):
    fn = " FROM public.unnest(ARRAY[2,NULL,1,2]) WITH ORDINALITY AS t(a,k)"
    for target, order, rows in [
        ("DISTINCT a", "a DESC NULLS LAST", [["2"], ["1"], [None]]),
        ("a", "k DESC", [["2"], ["1"], [None], ["2"]]),
        ("k AS a", "a DESC", [["4"], ["3"], ["2"], ["1"]]),
        ("k AS a", "t.a ASC NULLS FIRST, k", [["2"], ["3"], ["1"], ["4"]]),
    ]:
        call = "SELECT " + target + fn + " ORDER BY " + order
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
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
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
            "ORDER BY caller drift")
    require(len({p[2] for p in pairs}) == 105 and counts == EXPECTED and digest(encoded(results)) == OBSERVATIONS,
            (counts, digest(encoded(results))))
    print("Range ordering", len(pairs), {lang: dict(sorted(c.items())) for lang, c in counts.items()}, input_pin)


if __name__ == "__main__":
    main()
