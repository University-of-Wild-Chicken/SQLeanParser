#!/usr/bin/env python3
"""Compare declared SQL and PL/pgSQL range projections against PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_range_cli import declarations as pl_declarations
from check_polymorphic_from_cli import filter_control, functions, order_control, pagination_control
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_polymorphic_targets_cli import format_name
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, command, observe, vectors


def declarations(binary, *, baseline=False):
    for forms, proc in functions(binary, baseline=baseline):
        yield "sql", forms, proc, None
    for line, forms, proc in pl_declarations(binary):
        yield "plpgsql", forms, proc, line


def queries(proc, line):
    name = "public." + sql_identifier(proc["name"])
    if line == 229:
        yield "SELECT t.* FROM " + name + "(NULL) AS t"
        yield "SELECT missing FROM " + name + "(1) AS t"
        return
    layouts = proc.get("parameterLayout", {})
    width = max(1, sum(m in ("b", "o", "t") for m in layouts.get("modes", [])))
    fields = ["a" + str(i) for i in range(width)]
    aliases = ", ".join(fields)
    numeric = vectors(proc, arithmetic=True)
    basic = command(proc, numeric[0]).removeprefix("SELECT * FROM ")
    wide = command(proc, numeric[-1]).removeprefix("SELECT * FROM ")
    bare = basic + " AS t(" + aliases + ")"
    ordinal = "LATERAL ROWS FROM (" + wide + ") WITH ORDINALITY AS t(" + aliases + ", k)"
    for targets in [
        "t.*", "t", "t.a0 AS chosen, *, a0, t.*", "a0, a0 AS a0",
        ", ".join("t." + col for col in reversed(fields)), "a0 AS t, t AS original",
        "a0, absent, o.*", "o.*, absent", "t.*, o.a0",
    ]:
        yield "SELECT " + targets + " FROM " + bare
    for targets in ["t.k AS position, t.*, k", 't AS "All columns", t.a0', "t.*", "absent"]:
        yield "SELECT " + targets + " FROM " + ordinal
    yield "SELECT same FROM " + basic + " WITH ORDINALITY AS t(same,same)"
    yield "SELECT t.same FROM " + basic + " WITH ORDINALITY AS t(same,same)"
    yield "SELECT t.*, t FROM " + basic + " WITH ORDINALITY AS t(t,extra)"
    yield "SELECT t.* FROM " + basic + " AS t(" + aliases + ", excess)"
    yield "SELECT missing FROM " + name + "(absent=>0) AS t"
    if line is None and proc["name"] == "unnest":
        for k in (832, 833):
            yield "SELECT " + ",".join(["t.*"] * k) + " FROM " + basic + " WITH ORDINALITY AS t"
    if proc["strict"]:
        args = ["NULL::" + t for t in numeric[0]["types"]]
        if layouts.get("variadic"):
            args[-1] = "VARIADIC " + args[-1]
        null = name + "(" + ", ".join(args) + ") AS t(" + aliases + ")"
        yield "SELECT t, t.a0 FROM " + null
        yield "SELECT missing FROM " + null
    if line in (1565, 1575):
        for target in ["t.*", "t.a0", "t.a0, unresolved"]:
            yield "SELECT " + target + " FROM " + name + "(2147483647) AS t(a0)"
    if line == 1656:
        for target in ["t.*", "t.a0", "unresolved"]:
            for actuals in ["b=>ARRAY[2],a=>1,c=>3,d=>4", "1,ARRAY[ARRAY[1]],3,4"]:
                yield "SELECT " + target + " FROM " + name + "(" + actuals + ") AS t(a0)"


LEGACY_PAIRS = "caf04343c8e8ffc50388501b87cb8c6b086a8c81964e52dd37c43903a0811943"
PAIRS = "bdd4a5711ecf373781e96658daf6c1c12cc30276e6be9db857fb1eed24638ee8"
OBSERVATIONS = "dcbc080a1a2ed0eeb203ac40e2b3177dcb63e6ef36ac3ea3555a5522bfe69eb8"
EXPECTED = {
    "sql": {"00000": 810, "42703": 169, "42P01": 160, "42702": 160, "42P10": 80, "42883": 80, "54011": 1},
    "plpgsql": {"00000": 172, "42703": 40, "42P01": 34, "42702": 34, "42883": 19, "42P10": 17,
                "22003": 4, "42804": 2, "22000": 2},
}


def check_projection(doc, call, obs):
    state = obs["sqlstate"]
    named = doc["namedCall"]
    info = doc.get("declaredRange")
    projection = doc.get("rangeProjection")
    context = (call, obs, doc)
    if state == "42883":
        require(named["sqlstate"] == state and info is None and projection is None, context)
        return
    require(named["stage"] == "bound", context)
    if state == "42P10":
        require(info["stage"] == "range-binding" and info["sqlstate"] == state and projection is None, context)
        return
    if state in ("42702", "42703", "42P01"):
        # Position counts written targets, even when the first expands to several columns.
        later = call.startswith(("SELECT a0, absent", "SELECT t.*, o.a0", "SELECT t.a0, unresolved"))
        require(info is None and projection["sqlstate"] == state and projection["visibleColumns"] and
                projection["targetIndex"] == int(later) and "routineBodySkipped" not in doc, context)
        return
    if state == "54011":
        require(info is None and projection == dict(sqlstate=state, columnCount=1666), context)
        return
    cols = projection["columns"]
    if state in ("22000", "22003", "42804"):
        expected = "row-transfer" if state == "42804" else "body-execution"
        require(info["stage"] == expected and info["sqlstate"] == state and cols, context)
        return
    require(state == "00000" and info["stage"] == "bound", context)
    fields = [[c["name"], format_name(c["type"])] for c in cols]
    require(fields == obs["fields"], context)
    if call.startswith("SELECT t.k AS position"):
        require(not cols[0]["nullable"] and not cols[-1]["nullable"] and
                all(row[0] == row[-1] == str(i) for i, row in enumerate(obs["rows"], 1)), context)
    if call.startswith("SELECT t.a0 AS chosen"):
        require(cols[1:1 + len(info["visibleColumns"])] == info["visibleColumns"] and
                all(row[0] == row[1] == row[len(cols) // 2] for row in obs["rows"]), context)
    if call.startswith("SELECT a0 AS t"):
        require(fields[1] == ["original", "record" if len(info["visibleColumns"]) > 1 else fields[0][1]], context)


def compare(args, path, db, forms, call, seen):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    obs, other = [observe(db, form, call) for form in forms]
    require(obs == other, (forms, call, obs, other))
    state = obs["sqlstate"]
    docs = [assurance(args.binary, form, tier, path) for form in forms for tier in ("contract", "checked")]
    doc = docs[0]
    if args.baseline:
        require(all(d["status"] == "unsupported" and "namedCall" not in d and "rangeProjection" not in d
                    for d in docs), (forms, call, doc))
    else:
        expected = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in docs] == expected * 2 and
                all(d["externalConditions"] and all(d.get(key) == doc.get(key)
                    for key in ("namedCall", "declaredRange", "rangeProjection", "diagnostic"))
                    for d in docs), (forms, call, obs, doc))
        if state == "00000":
            require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2,
                    (forms, call, doc))
        else:
            require(doc["diagnostic"]["code"] == "postgresql." + state, (forms, call, obs, doc))
        check_projection(doc, call, obs)
    if state not in seen:
        seen.add(state)
        for form in forms:
            static = typed(args.binary, form, path)["static"]
            body = static.get("bodyAssurance", static)
            for key in ("status", "namedCall", "declaredRange", "rangeProjection"):
                require(body.get(key) == doc.get(key), (form, call, key, doc, body))
    return [state, obs.get("fields"), obs.get("rows")]


def controls(args, path, db):
    source = "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE sql AS 'SELECT $1'"
    suffix = " FROM public.f('value'::text) AS t(a)"
    # A qualified miss can be resolved by a single-argument function.
    # The supplied declaration alone does not close that lookup.
    require(observe(db, source, "SELECT t.length" + suffix)["rows"] == [["5"]], "field fallback")
    require(observe(db, source, "SELECT t.unknown_field" + suffix)["sqlstate"] == "42703", "missing field")
    bad = ["SELECT " + item + suffix for item in ("t.length", "t.unknown_field", "upper(a)", "a || a")]
    filter_control(args, db, path, (source, typed(args.binary, source)["canonical"]),
                   "SELECT t.a" + suffix + " WHERE false", "conditional")
    for end in (" WHERE false ORDER BY 1", " ORDER BY 1"):
        order_control(args, db, path, (source, typed(args.binary, source)["canonical"]), "SELECT t.a" + suffix + end)
    for end in (" WHERE false ORDER BY 1 LIMIT 1", " ORDER BY 1 LIMIT 1"):
        pagination_control(args, db, path, (source, typed(args.binary, source)["canonical"]), "SELECT t.a" + suffix + end)
    bad.extend(["SELECT t.a" + suffix + end for end in (" LIMIT 1+1", "; SELECT 2")])
    bad.extend(["SELECT t.* FROM public.f(x) t", "SELECT t.* FROM f(1) t",
                "SELECT t.* FROM other.f(1) t", "SELECT t.* FROM public.f(1) t, public.f(2) s"])
    contexts = [dict(routineNamedCall=x) for x in bad]
    contexts.append(dict(routineNamedCall="SELECT t.a" + suffix, routineInvocationTypes=["text"]))
    for context in contexts:
        path.write_text(json.dumps(dict(tables=[], **context)))
        for tier in ("contract", "checked"):
            doc = assurance(args.binary, source, tier, path)
            require(doc["status"] == "unsupported" and "rangeProjection" not in doc, (context, doc))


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
        controls(args, path, db)
        for lang, forms, proc, line in declarations(args.binary, baseline=args.baseline):
            for call in dict.fromkeys(queries(proc, line)):
                pairs.append([lang, *forms, call])
                result = compare(args, path, db, forms, call, seen[lang])
                counts[lang][result[0]] += 1
                results.append(result)
    require(len(pairs) == len(set(map(tuple, pairs))) and digest(encoded(pairs)) == input_pin,
            "changed projection cases")
    require(len({p[2] for p in pairs}) == 98 and counts == EXPECTED and digest(encoded(results)) == OBSERVATIONS,
            (counts, digest(encoded(results))))
    print("Range projections", len(pairs), {lang: dict(sorted(v.items())) for lang, v in counts.items()}, input_pin)


if __name__ == "__main__":
    main()
