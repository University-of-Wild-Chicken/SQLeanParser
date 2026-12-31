#!/usr/bin/env python3
"""Compare LIMIT, OFFSET and FETCH over polymorphic function scans with PostgreSQL 16.15."""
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
        yield "SELECT * FROM " + name + "(NULL) t LIMIT TRUE"
        yield "SELECT missing FROM " + name + "(1) t ORDER BY 1 LIMIT 0"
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
        "LIMIT 0", "LIMIT ALL OFFSET NULL", "OFFSET 1 ROW",
        "LIMIT -1", "LIMIT -1 OFFSET -2", "LIMIT TRUE OFFSET missing",
        "LIMIT 0 OFFSET a0", "WHERE FALSE LIMIT t.a0 IS NULL",
        "ORDER BY missing LIMIT TRUE",
    ]:
        yield "SELECT * FROM " + plain + " " + tail
    for head, tail in [
        ("a0 AS x", "LIMIT x"), ("t.*", "LIMIT o.a0"),
        ("a0", "LIMIT missing OFFSET TRUE"), ("k", "LIMIT 0 OFFSET 9223372036854775808"),
        ("a0", "ORDER BY k FETCH FIRST ROW WITH TIES"),
        ("DISTINCT a0", "ORDER BY a0 OFFSET 1 ROWS FETCH NEXT (+1) ROW ONLY"),
        ("DISTINCT ON (a0) t.*", "ORDER BY k LIMIT TRUE"),
        ("DISTINCT ON (a0) a0", "WHERE k LIMIT missing"),
        ("DISTINCT ON (k) a0", "WHERE k IS NOT NULL ORDER BY k FETCH FIRST 0 ROWS WITH TIES"),
    ]:
        yield f"SELECT {head} FROM {rows} {tail}"
    if line in (1565, 1575):
        for tail in ("LIMIT 0", "LIMIT NULL", "LIMIT -1", "OFFSET 1",
                     "FETCH FIRST 0 ROWS WITH TIES", "FETCH NEXT ROW ONLY"):
            yield f"SELECT DISTINCT ON (a) a FROM {name}(2147483647) WITH ORDINALITY t(a,k) ORDER BY 1 {tail}"


def record_calls(key):
    name = "public." + ("array_to_set" if key in ("532", "550") else key)
    if key == "single_col":
        for tail in ("LIMIT t", "LIMIT i", "LIMIT 0", "LIMIT 1 OFFSET NULL"):
            yield f"SELECT t FROM {name}(1) t(i int) {tail}"
        return
    for args in (("1", "b=>NULL, a=>1") if key in ("simple_row", "common_row")
                 else ("ARRAY[1,NULL]", "NULL::int[]")):
        fn = f"{name}({args})"
        for tail in ("LIMIT t.i", "OFFSET 1 LIMIT 2", "ORDER BY i FETCH FIRST ROW WITH TIES"):
            yield f"SELECT * FROM {fn} AS t(i int,v int) {tail}"
        for tail in ("LIMIT 0", "LIMIT -1 OFFSET -1", "LIMIT 1", "FETCH NEXT 0 ROWS WITH TIES"):
            if key == "550" and tail != "LIMIT 1":  # Inlining may check the descriptor during planning.
                continue
            yield f"SELECT DISTINCT ON (i) * FROM {fn} AS t(i int,v bool) ORDER BY 1 {tail}"
        yield f"SELECT * FROM {fn} AS t(i int,i int) LIMIT TRUE"
        yield f"SELECT * FROM ROWS FROM ({fn} AS (i int,v int)) AS t(a,a) LIMIT a"


def population(binary, *, baseline=False):
    for lang, forms, proc, line in declarations(binary, baseline=baseline):
        yield lang, forms, calls(proc, line)
    for key, source, canon in record_declarations(binary):
        yield "record", (source, canon), record_calls(key)


LEGACY_PAIRS = "cc90b555f3eef8ed03591c5980b40416ec8c9f9b66bcb1a9576fd6291cb2b9d3"
PAIRS = "6a68e57bb1cde1565a952c63f8f6e142fa420b80855f46b372883b41553d9ad8"
OBSERVATIONS = "471d48314ddd036161d836da41f6da15c8d298bd215ae9ea94c5118dcab8e2f9"
EXPECTED = {
    "sql": {
        "00000": 480,
        "42804": 284,
        "42703": 240,
        "42P10": 116,
        "2201W": 80,
        "2201X": 80,
        "42P01": 80,
        "22003": 80
    },
    "plpgsql": {
        "00000": 106,
        "42804": 64,
        "42703": 51,
        "22003": 23,
        "42P10": 21,
        "2201W": 19,
        "2201X": 17,
        "42P01": 17,
        "42883": 2
    },
    "record": {
        "00000": 48,
        "42P10": 13,
        "42701": 12,
        "42702": 12,
        "2201X": 10,
        "42P13": 10,
        "42804": 1
    }
}


def check_binding(call, obs, doc):
    state = obs["sqlstate"]
    ctx = (call, obs, doc)
    page = doc.get("rangePagination")
    projected = doc.get("rangeProjection")
    source = doc.get("declaredRange") or doc.get("recordCall")
    if state == "42883":
        require(doc["namedCall"]["sqlstate"] == state and not projected and not page, ctx)
        return
    require(doc["namedCall"]["stage"] == "bound", ctx)
    if state == "42701":
        require(source["sqlstate"] == state and not projected and not page, ctx)
        return
    cols = projected["columns"]
    if " WHERE k LIMIT" in call:
        require(doc["rangeFilter"]["sqlstate"] == state == "42804" and not page and not source, ctx)
        return
    if " ORDER BY missing " in call:
        require(doc["rangeOrder"]["sqlstate"] == state == "42703" and not page and not source, ctx)
        return
    if " ORDER BY k LIMIT TRUE" in call:
        require(doc["rangeDistinctOn"]["stage"] == "prefix" and state == "42P10" and not page and not source, ctx)
        return
    require(page and page["withTies"] == ("WITH TIES" in call), ctx)
    require(page["offsetFirst"] == ("OFFSET 1 LIMIT 2" in call or "OFFSET 1 ROWS FETCH" in call), ctx)
    if page["stage"] != "bound":
        require(not source and not doc.get("routineBodySkipped") and page["sqlstate"] == state, ctx)
        stage = {"2201W": "execution", "2201X": "execution", "22003": "coercion"}.get(state, "binding")
        require(page["stage"] == stage and (page["clause"] == "offset") == (" OFFSET " in call), ctx)
        return
    if "DISTINCT ON" in call:
        require(doc["rangeDistinctOn"]["stage"] == "bound", ctx)
    if state != "00000":
        require(state in ("22003", "42P13") and source and page["plan"] == "scan" and "sqlstate" not in page, ctx)
        return
    require([[c["name"], format_name(c["type"])] for c in cols] == obs["fields"], ctx)
    require(all(c["nullable"] or all(row[i] is not None for row in obs["rows"])
                for i, c in enumerate(cols)), ctx)
    if page["limit"] == 0:
        require(not obs["rows"] and page["plan"] in ("conditional", "empty"), ctx)
        if page["plan"] == "empty":
            require(doc.get("routineBodySkipped") and not source, ctx)
        if "2147483647" in call or "v bool" in call:
            require(page["plan"] == "empty", ctx)
    else:
        require(page["plan"] == "scan" and source, ctx)
        if page["limit"] is not None and not page["withTies"]:
            require(len(obs["rows"]) <= page["limit"], ctx)


def compare(args, db, path, forms, call, seen):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    obs, other = [observe(db, form, call) for form in forms]
    require(obs == other, (forms, call, obs, other))
    futures = [args.pool.submit(assurance, args.binary, form, tier, path)
               for form in forms for tier in ("contract", "checked")]
    docs = [future.result() for future in futures]
    doc = docs[0]
    ctx = (forms, call, obs, doc)
    keys = ("namedCall", "declaredRange", "recordCall", "rangeProjection", "rangeFilter", "rangeOrder", "rangeDistinctOn", "rangePagination")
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
    fn = "public.f(1) WITH ORDINALITY t(a,k)"
    base = "SELECT * FROM " + fn + " "
    for tail, state, stage, limit, offset in [
        ("LIMIT 0.49", "00000", "bound", 0, 0), ("LIMIT 5e-1", "00000", "bound", 1, 0),
        ("LIMIT -0.49", "00000", "bound", 0, 0), ("LIMIT -0.5", "2201W", "execution", None, None),
        ("LIMIT 1.5 OFFSET 0.5", "00000", "bound", 2, 1),
        ("LIMIT 9223372036854775807", "00000", "bound", 9223372036854775807, 0),
        ("LIMIT 9223372036854775807.5", "22003", "coercion", None, None),
        ("LIMIT -9223372036854775808.4", "2201W", "execution", None, None),
        ("LIMIT 9223372036854775808 OFFSET -1", "22003", "coercion", None, None),
        ("LIMIT -1 OFFSET 9223372036854775808", "22003", "coercion", None, None),
        ("LIMIT TRUE OFFSET 9223372036854775808", "42804", "binding", None, None),
        ("LIMIT 0 OFFSET -1", "2201X", "execution", None, None),
        ("ORDER BY k FETCH FIRST NULL ROWS ONLY", "00000", "bound", None, 0),
        ("ORDER BY k FETCH FIRST NULL ROWS WITH TIES", "2201W", "binding", None, None),
        ("ORDER BY k OFFSET -1 FETCH NEXT NULL ROWS WITH TIES", "2201W", "binding", None, None),
        ("ORDER BY k OFFSET k FETCH NEXT NULL ROWS WITH TIES", "42P10", "binding", None, None),
        ("ORDER BY k FETCH NEXT ROW WITH TIES OFFSET 1", "00000", "bound", 1, 1),
    ]:
        doc = control(args, db, path, src, base + tail, state)
        if not args.baseline:
            page = doc["rangePagination"]
            require(page["stage"] == stage and page["withTies"] == ("WITH TIES" in tail), (tail, doc))
            if stage == "bound":
                require((page["limit"], page["offset"]) == (limit, offset), (tail, doc))
            else:
                require(page["sqlstate"] == state, (tail, doc))
    for n, head, tail, stage, state in [
        (1665, "", "LIMIT TRUE", "rangePagination", "42804"),
        (1665, "", "OFFSET -1", "rangeProjection", "54011"),
        (1664, "", "ORDER BY k LIMIT missing", "rangePagination", "42703"),
        (1664, "", "ORDER BY k LIMIT 9223372036854775808", "rangeOrder", "54011"),
        (1664, "DISTINCT ON (k) ", "ORDER BY k LIMIT 0", "rangeDistinctOn", "54011"),
        (1664, "DISTINCT ON (a) ", "ORDER BY k OFFSET TRUE", "rangeDistinctOn", "42P10"),
        (1664, "DISTINCT ON (k) ", "ORDER BY k LIMIT TRUE", "rangePagination", "42804"),
        (1664, "DISTINCT ON (k) ", "ORDER BY k FETCH FIRST NULL ROWS WITH TIES", "rangePagination", "2201W"),
    ]:
        query = "SELECT " + head + ",".join(["a"] * n) + " FROM " + fn + " " + tail
        doc = control(args, db, path, src, query, state)
        if not args.baseline:
            require(doc[stage]["sqlstate"] == state and
                    ("rangePagination" in doc) == (stage == "rangePagination"), (tail, doc))
    # Inlining and immutable evaluation can force the body before a zero or negative bound.
    sql = "CREATE FUNCTION f(x anyelement) RETURNS {}anyelement LANGUAGE SQL {} AS 'SELECT true'"
    pl = "CREATE FUNCTION f(x anyelement) RETURNS anyelement LANGUAGE plpgsql {} AS 'BEGIN RETURN x+1; END'"
    for source, early in [
        (sql.format("", "VOLATILE"), "42P13"), (sql.format("SETOF ", "IMMUTABLE"), "42P13"),
        (sql.format("SETOF ", "IMMUTABLE STRICT"), None), (sql.format("SETOF ", "VOLATILE"), None),
        (pl.format("IMMUTABLE"), "22003"), (pl.format("STABLE"), None),
    ]:
        for tail, expected in (("LIMIT 0", "00000"), ("LIMIT -1", "2201W")):
            query = "SELECT * FROM public.f(2147483647) " + tail
            doc = control(args, db, path, source, query, early or expected, defer=bool(early))
            if not args.baseline and not early and expected == "00000":
                require(doc["routineBodySkipped"] and doc["rangePagination"]["plan"] == "empty", doc)
    for tail in ["LIMIT t.unknown", "LIMIT 1+1", "OFFSET (SELECT 1)", "LIMIT $1",
                 "FETCH FIRST ROW WITH TIES", "LIMIT 0 FOR UPDATE", "LIMIT 0; SELECT 1"]:
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=base + tail)))
        doc = assurance(args.binary, src, "contract", path)
        require(doc["status"] == "unsupported" and "rangePagination" not in doc, (tail, doc))


def control(args, db, path, src, query, state, defer=False):
    obs = observe(db, src, query)
    require(obs["sqlstate"] == state, (query, obs))
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=query)))
    for tier, ok, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
        doc = assurance(args.binary, src, tier, path)
        if args.baseline or defer:
            require(doc["status"] == "unsupported" and "rangePagination" not in doc, (query, doc))
        elif state == "00000":
            require(doc["status"] == ok, (query, doc))
        else:
            require(doc["status"] == bad and doc["diagnostic"]["code"] == "postgresql." + state, (query, doc))
    return doc


def row_checks(args, db, path, forms):
    fn = "public.unnest(ARRAY[2,NULL,1,2]) WITH ORDINALITY t(a,k)"
    for tail, values in [
        ("ORDER BY a,k LIMIT 2 OFFSET 1", ["2", "2"]),
        ("ORDER BY a OFFSET 1 FETCH FIRST ROW WITH TIES", ["2", "2"]),
        ("ORDER BY a DESC NULLS LAST FETCH FIRST ROW WITH TIES", ["2", "2"]),
        ("ORDER BY a,k OFFSET 2 ROWS FETCH NEXT 2 ROWS ONLY", ["2", None]),
    ]:
        query = f"SELECT a FROM {fn} {tail}"
        for form in forms:
            doc = control(args, db, path, form, query, "00000")
            rows = observe(db, form, query)["rows"]
            require(rows == [[v] for v in values], (query, rows))
            if not args.baseline:
                require(doc["rangePagination"]["withTies"] == ("WITH TIES" in tail), doc)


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
            "pagination caller drift")
    require(len({p[2] for p in pairs}) == 105 and counts == EXPECTED and digest(encoded(results)) == OBSERVATIONS,
            (counts, digest(encoded(results))))
    print("Range pagination", len(pairs), {lang: dict(sorted(c.items())) for lang, c in counts.items()}, input_pin)


if __name__ == "__main__":
    main()
