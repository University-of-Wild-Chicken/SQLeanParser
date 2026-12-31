#!/usr/bin/env python3
"""Check WHERE filters over a single SQL or PL/pgSQL function range against PostgreSQL 16.15."""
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
        yield "SELECT * FROM " + name + "(NULL) t WHERE FALSE"
        yield "SELECT t.* FROM " + name + "(1) t WHERE absent"
        return
    layout = proc.get("parameterLayout", {})
    width = max(1, sum(m in ("b", "o", "t") for m in layout.get("modes", [])))
    columns = ", ".join("a" + str(i) for i in range(width))
    numeric = vectors(proc, arithmetic=True)
    call = command(proc, numeric[0]).removeprefix("SELECT * FROM ")
    wide = command(proc, numeric[-1]).removeprefix("SELECT * FROM ")
    bare = call + " AS t(" + columns + ")"
    ordinal = "LATERAL ROWS FROM (" + wide + ") WITH ORDINALITY AS t(" + columns + ", k)"
    for fields, condition in [
        ("*", "a0 IS NOT NULL"), ("t.*, t", "t IS NOT DISTINCT FROM NULL"),
        ("a0 AS ok", "ok IS TRUE"), ("t.a0 AS flag", "a0"),
        ("t.*", "FALSE AND bad.x IS NOT NULL"), ("a0", "TRUE OR missing"),
        ("a0 AS present", "(NOT t.a0 IS NULL) IS TRUE"),
        ("t IS NULL", "NULL"), ("t.a0", "NOT (NULL IS UNKNOWN)"),
        ("t.*", "TRUE OR a0 IS FALSE"), ("missing", "bad.x"),
    ]:
        yield f"SELECT {fields} FROM {bare} WHERE {condition}"
    for condition in ["k IS NOT NULL AND t.a0 IS DISTINCT FROM NULL", "k AND absent", "NULL OR t IS NULL",
                      "t IS NOT NULL AND absent IS TRUE"]:
        yield "SELECT t.k, t.* FROM " + ordinal + " WHERE " + condition
    yield "SELECT * FROM " + call + " WITH ORDINALITY AS t(dup,dup) WHERE t.dup IS NOT NULL"
    yield "SELECT * FROM " + call + " AS t(" + columns + ", excess) WHERE absent"
    yield "SELECT * FROM " + name + "(absent=>1) AS t WHERE FALSE"
    if proc["strict"]:
        args = ["NULL::" + t for t in numeric[0]["types"]]
        if layout.get("variadic"):
            args[-1] = "VARIADIC " + args[-1]
        yield "SELECT a0 FROM " + name + "(" + ", ".join(args) + ") AS t(" + columns + ") WHERE a0 IS NULL"
    if line in (1565, 1575):
        for condition in ["FALSE", "NOT TRUE", "NULL", "NULL IS FALSE", "TRUE", "t.a0 IS NULL",
                          "absent", "a0", "FALSE AND a0 IS NULL", "TRUE OR a0 IS NULL"]:
            yield "SELECT * FROM " + name + "(2147483647) AS t(a0) WHERE " + condition
    if line is None and proc["name"] == "dup" and proc["args"] == [2283] and proc["result"] == 2283:
        for arg in ("true", "false", "NULL::boolean"):
            for condition in ["a", "NOT t", "a IS TRUE", "a IS NOT FALSE", "a IS UNKNOWN",
                              "a OR NULL", "NULL AND a", "t IS NOT DISTINCT FROM NULL", "t AND NOT t.a"]:
                yield f"SELECT t.a AS result FROM {name}({arg}) AS t(a) WHERE {condition}"


def record_calls(key):
    name = "public." + ("array_to_set" if key in ("532", "550") else key)
    if key == "single_col":
        for condition in ("t", "t.i", "NOT i", "i IS FALSE AND t IS NULL"):
            yield f"SELECT t AS whole FROM {name}(true) AS t(i boolean) WHERE {condition}"
        return
    for args in (("1", "b=>NULL, a=>1") if key in ("simple_row", "common_row")
                 else ("ARRAY[1,NULL]", "NULL::int[]")):
        fn = f"{name}({args})"
        for condition in ["i IS NULL OR v IS NOT NULL", "t IS NOT NULL", "t IS DISTINCT FROM NULL",
                          "v", "missing", "FALSE AND absent", "other.x IS NOT TRUE"]:
            yield "SELECT t.*, t AS whole FROM " + fn + " AS t(i int,v int) WHERE " + condition
        yield "SELECT i FROM " + fn + " AS t(i int,i text) WHERE absent"
        yield "SELECT * FROM " + fn + " AS t(i int,v bool) WHERE t.i IS NOT NULL"
        yield "SELECT t.* FROM ROWS FROM (" + fn + " AS (i int,v int)) AS t(a,a) WHERE a IS NULL"
        if key not in ("532", "550"):
            yield "SELECT * FROM " + fn + " AS t(i int,v bool) WHERE FALSE"


def population(binary, *, baseline=False):
    for lang, forms, proc, line in declarations(binary, baseline=baseline):
        yield lang, forms, calls(proc, line)
    for key, source, canon in record_declarations(binary):
        yield "record", (source, canon), record_calls(key)


LEGACY_PAIRS = "5b27c3bb61129c79751945e52736dab764208e98fc4680eded7bf0672ea52732"
PAIRS = "be93cffa3968683958c5bc38ae4a33c03b6c83ffcae729d6dc5e2d7d45b772d9"
OBSERVATIONS = "4e3f0c83f097b269db6156aecf9ba06f9174b1a99fb2c7eccf6d46a34e9d5485"
EXPECTED = {
    "sql": {"00000": 598, "42703": 320, "42804": 238, "42P01": 80, "42702": 80, "42P10": 80, "42883": 80},
    "plpgsql": {"00000": 135, "42703": 70, "42804": 49, "42883": 19, "42P01": 17, "42702": 17, "42P10": 17, "22003": 6},
    "record": {"00000": 49, "42703": 24, "42804": 13, "42P01": 12, "42701": 12, "42702": 12, "42P13": 10},
}


def projection(lang, call, obs, doc):
    state = obs["sqlstate"]
    ctx = (lang, call, obs, doc)
    named = doc["namedCall"]
    source = doc.get("recordCall" if lang == "record" else "declaredRange")
    targets = doc.get("rangeProjection")
    clause = doc.get("rangeFilter")
    if state == "42883":
        require(named["sqlstate"] == state and not source and not targets and not clause, ctx)
        return
    require(named["stage"] == "bound", ctx)
    if state in ("42P10", "42701"):
        require(source["sqlstate"] == state and not targets and not clause, ctx)
        return
    if call.startswith("SELECT missing FROM"):
        require(state == "42703" and targets["sqlstate"] == state and targets["targetIndex"] == 0
                and not clause and not source, ctx)
        return
    cols = targets["columns"]
    if state in ("42804", "42703", "42P01", "42702"):
        require(cols and clause == {"sqlstate": state} and not source and "routineBodySkipped" not in doc, ctx)
        return
    mode = clause["plan"]
    require(clause["type"] == "boolean" and mode in ("scan", "conditional", "empty"), ctx)
    if state in ("22003", "42P13"):
        require(mode == "scan" and source and cols and not doc.get("routineBodySkipped"), ctx)
        if state == "22003":
            require(source["stage"] == "body-execution" and source["sqlstate"] == state, ctx)
        return
    fields = [[c["name"], format_name(c["type"])] for c in cols]
    require(state == "00000" and fields == obs["fields"], ctx)
    require(all(c["nullable"] or all(row[i] is not None for row in obs["rows"])
                for i, c in enumerate(cols)), ctx)
    if mode == "empty":
        require(not obs["rows"] and doc["routineBodySkipped"] and "strictOnNullInput" not in doc
                and not source, ctx)
    else:
        require(source and (not doc.get("routineBodySkipped") or doc["strictOnNullInput"]), ctx)
    if "(2147483647)" in call or call.endswith("v bool) WHERE FALSE"):
        require(mode == "empty", ctx)
    if call.startswith("SELECT t.a AS result"):
        test = call.split(" WHERE ")[1]
        if test in ("a", "a IS TRUE", "a OR NULL"):
            require(all(row == ["t"] for row in obs["rows"]), ctx)
        if test in ("NULL AND a", "t AND NOT t.a"):
            require(not obs["rows"], ctx)


def compare(args, db, path, lang, forms, call, seen):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    obs, other = [observe(db, form, call) for form in forms]
    require(obs == other, (forms, call, obs, other))
    docs = [assurance(args.binary, form, tier, path) for form in forms for tier in ("contract", "checked")]
    doc = docs[0]
    ctx = (forms, call, obs, doc)
    keys = ("namedCall", "declaredRange", "recordCall", "rangeProjection", "rangeFilter")
    state = obs["sqlstate"]
    if args.baseline:
        require(all(d["status"] == "unsupported" and not any(k in d for k in keys) for d in docs), ctx)
    else:
        expected = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in docs] == expected * 2 and all(
            d["externalConditions"] and all(d.get(k) == doc.get(k) for k in (*keys, "diagnostic", "routineBodySkipped", "strictOnNullInput"))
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


def controls(args, db, path):
    source = "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"
    query = "SELECT a FROM public.f('value'::text) AS t(a) WHERE "
    pagination_control(args, db, path, (source, typed(args.binary, source)["canonical"]), query + "TRUE LIMIT 1")
    for condition in ("t.length IS NULL", "NOT t.unknown", "t.a IS DISTINCT FROM a", "upper(a) IS NULL",
                      "FALSE AND t.unclosed", "TRUE OR t.length IS NOT NULL", "TRUE LIMIT 1+1", "TRUE; SELECT 2"):
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=query + condition)))
        for tier in ("contract", "checked"):
            doc = assurance(args.binary, source, tier, path)
            require(doc["status"] == "unsupported" and "rangeFilter" not in doc, (condition, doc))
    # Even a VOLATILE scalar SQL body may be inlined before the filter.
    # A non-immutable PL/pgSQL body and a volatile SQL SRF are different.
    sql = "CREATE FUNCTION f(x anyelement) RETURNS {}anyelement LANGUAGE sql VOLATILE AS 'SELECT true'"
    pl = "CREATE FUNCTION f(x anyelement) RETURNS anyelement LANGUAGE plpgsql {} AS 'BEGIN RETURN x+1; END'"
    for definition, test, state, empty in [
        (sql.format(""), "FALSE", "42P13", False),
        (sql.format("SETOF "), "FALSE", "00000", True),
        (pl.format("IMMUTABLE"), "FALSE", "22003", False),
        (pl.format("STABLE"), "FALSE", "00000", True),
        (pl.format("VOLATILE"), "a IS NULL AND NULL", "00000", True),
        (pl.format("VOLATILE"), "NULL AND (a IS NULL OR a IS NOT NULL)", "00000", True),
        (pl.format("VOLATILE"), "(a IS NULL AND NULL) IS FALSE", "22003", False),
    ]:
        call = "SELECT * FROM public.f(2147483647) t(a) WHERE " + test
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
        for form in (definition, typed(args.binary, definition)["canonical"]):
            obs = observe(db, form, call)
            require(obs["sqlstate"] == state, (form, call, obs))
            for tier, status in (("contract", "valid"), ("checked", "checked")):
                doc = assurance(args.binary, form, tier, path)
                if args.baseline or not empty:
                    require(doc["status"] == "unsupported" and not doc.get("routineBodySkipped"), (form, call, doc))
                else:
                    require(doc["status"] == status and doc["rangeFilter"]["plan"] == "empty"
                            and doc["routineBodySkipped"] and not obs["rows"], (form, call, obs, doc))
    # Width is checked after resolving the WHERE condition.
    many = "SELECT " + ", ".join(["t.*"] * 833) + " FROM public.f(1) WITH ORDINALITY AS t WHERE "
    for condition, state in (("missing", "42703"), ("FALSE", "54011")):
        call = many + condition
        require(observe(db, source, call)["sqlstate"] == state, (condition, state))
        path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
        for tier in ("contract", "checked"):
            doc = assurance(args.binary, source, tier, path)
            if args.baseline:
                require(doc["status"] == "unsupported", doc)
            else:
                key = "rangeProjection" if condition == "FALSE" else "rangeFilter"
                require(doc["diagnostic"]["code"] == "postgresql." + state and doc[key]["sqlstate"] == state
                        and "routineBodySkipped" not in doc, (condition, doc))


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
        for lang, forms, queries in population(args.binary, baseline=args.baseline):
            for call in queries:
                pairs.append([lang, *forms, call])
                result = compare(args, db, path, lang, forms, call, seen[lang])
                results.append(result)
                counts[lang][result[0]] += 1
    require(len(pairs) == len(set(map(tuple, pairs))) and digest(encoded(pairs)) == input_pin,
            "WHERE caller drift")
    require(len({p[2] for p in pairs}) == 105 and counts == EXPECTED and digest(encoded(results)) == OBSERVATIONS,
            (counts, digest(encoded(results))))
    print("Range filters", len(pairs), {lang: dict(sorted(c.items())) for lang, c in counts.items()}, input_pin)


if __name__ == "__main__":
    main()
