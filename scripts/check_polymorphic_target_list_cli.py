#!/usr/bin/env python3
"""Compare independently bound SQL target lists with PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_from_cli import functions
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_search_path_cli import context, pending, reports, statements
from check_polymorphic_source_calls import digest, encoded, population
from check_polymorphic_targets_cli import calls, format_name
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import definition, observe

LEGACY_INPUTS = "e056d8ed8bb1147d2a4c24c8bbbfb3e64b45a06d8e99f41d52575abdad228ea8"
INPUTS = "ceb8274af49a1c7b26c03aba0b352a23edbceef39139abffa051b24048be94f5"
RESULTS = "288c0a0acda216770cca7a53c6399ae027d3ff1ceaaa1f360a8ba2e3b98c5b3e"
LINES = (10, 19, 27, 37, 52, 60, 68, 78, 93, 106)


def cases(binary, *, baseline=False):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    declarations = list(functions(binary, baseline=baseline))
    originals = {forms[0]: (forms, proc) for forms, proc in declarations}
    for index, line in enumerate(LINES, 27):
        row = rows[index]
        forms, proc = originals[definition(row)]
        query, = [q for n, q in statements(row["source"]) if n == line]
        yield "source", line, forms, proc, query
        if index == 27:
            for query in [
                "SELECT polyf(TRUE), polyf(1)",
                "SELECT polyf(1), polyf(TRUE)",
                "SELECT polyf(TRUE), polyf(NULL)",
                "SELECT polyf(), polyf(NULL)",
                "SELECT polyf(NULL), polyf()",
                "SELECT polyf(1), polyf(2), polyf(3.5), polyf(1)",
            ]:
                yield "order", 0, forms, proc, query
        if index == 32:
            for query in [
                "SELECT polyf(1, '2'), polyf(2.5, '3.5')",
                "SELECT polyf(1, 'bad_input'), polyf(1.5, 3.5)",
                "SELECT polyf(1, 'bad_input'), polyf()",
                "SELECT polyf(), polyf(1, 'bad_input')",
            ]:
                yield "order", 0, forms, proc, query
    for index, (forms, proc) in enumerate(declarations):
        if proc.get("parameterLayout", {}).get("variadic"):
            continue
        variants = [q.removeprefix("SELECT ") for q in calls(proc)]
        a, b = variants[:2]
        nulls = next(v for v in variants if v.endswith(" AS projected"))
        yield "mixed", index, forms, proc, f"SELECT {a} AS repeated, {b} AS repeated, {nulls}"
        name = sql_identifier(proc["name"])
        yield "arity", index, forms, proc, f"SELECT {a}, public.{name}(), {b}"


def compare(args, db, path, case, seen):
    family, line, forms, proc, query = case
    lookup = family in {"source", "order"}
    name = sql_identifier(proc["name"])
    installed = forms[1].replace(name, "public." + name, 1)
    ctx = context(query, [installed]) if lookup else dict(tables=[], routineNamedCall=query)
    obs, other = [observe(db, form, query) for form in forms]
    state = obs["sqlstate"]
    detail = (family, line, query, obs)
    require(obs == other, (detail, other))
    docs = reports(args, forms, path, ctx)
    doc = docs[0]
    if args.baseline:
        pending(docs, detail)
        require(all("targetList" not in d for d in docs), (detail, doc))
    else:
        expected = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in docs] == expected * 2 and all(
            d["externalConditions"] and "targetList" in d and
            d["targetList"] == doc["targetList"] and d.get("diagnostic") == doc.get("diagnostic")
            for d in docs), (detail, doc))
        report = doc["targetList"]
        targets = report["targets"]
        require(len(targets) >= 2 and all(("routineLookup" in t) == lookup for t in targets), (detail, doc))
        if state == "00000":
            require(report["stage"] == "bodies" and all(t["namedCall"]["stage"] == "bound" for t in targets)
                    and [d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2,
                    (detail, doc))
            cols = [t["selectedCall"] for t in targets]
            require([[c["name"], format_name(c["type"])] for c in cols] == obs["fields"] and
                    all(c["setReturning"] == proc["setResult"] for c in cols), (detail, doc))
            if family == "mixed":
                require([t["strictSkip"] for t in targets] == [False, False, proc["strict"]] and
                        targets[0]["namedCall"]["inputTypes"] != targets[1]["namedCall"]["inputTypes"],
                        (detail, doc))
        else:
            require(doc["diagnostic"]["code"] == "postgresql." + state, (detail, doc))
            body = family == "order" and "TRUE" in query and "NULL" not in query
            require(report["stage"] == ("bodies" if body else "arguments"), (detail, doc))
            if family == "source":
                require(targets[1]["namedCall"]["stage"] == "nested-lookup" and
                        targets[1]["namedCall"]["name"] == "float8range", (detail, doc))
    key = (family, state)
    if key not in seen:
        seen.add(key)
        for form in forms:
            static = typed(args.binary, form, path)["static"]
            body = static.get("bodyAssurance", static)
            require(all(body.get(k) == doc.get(k) for k in ("targetList", "status", "diagnostic")),
                    (detail, doc, body))
        if lookup:
            pending(reports(args, forms, path, dict(tables=[], routineNamedCall=query)), detail)
    return [state, obs.get("fields"), obs.get("rows")]


def controls(args, db, path):
    src = "CREATE FUNCTION f(a anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT a'"
    forms = (src, typed(args.binary, src)["canonical"])
    stored = src.replace(" f(", " public.f(")
    query = "SELECT f(1), f(2)"
    normal = context(query, [stored])
    for bad in [
        context(query, [stored, stored]), context(query, []),
        context(query, [stored.replace("SELECT a", "SELECT NULL")]),
        dict(normal, routineInvocationTypes=["integer"]), dict(normal, unexpected=True),
        dict(normal, routineRegistry=dict(normal["routineRegistry"], searchPath=["other","public"])),
        *(context(q, [stored]) for q in [
            "SELECT f(1), g(1)", "SELECT f(1), f(a)", "SELECT f(1), 1",
            "SELECT f(1), f(2) FROM t", "SELECT f(1), f(2) ORDER BY 1",
            "SELECT f(1), f(2) WHERE false", "SELECT f(1), f(2); SELECT 3",
            "SELECT f(1), f(unknown_fn(1))", "SELECT f(1), f(unknown_fn(a,2))",
            "SELECT f(1), f(multirange(int4range(2,1)))", "SELECT f(1), f(ARRAY[1,'bad'])",
        ]),
    ]:
        docs = reports(args, forms, path, bad)
        pending(docs, bad)
        require(all("targetList" not in d for d in docs), (bad, docs[0]))

    strict = src.replace("AS 'SELECT a'", "STRICT AS 'SELECT a + 1'")
    forms = (strict, typed(args.binary, strict)["canonical"])
    query = "SELECT public.f(NULL::boolean), public.f(1)"
    ctx = dict(tables=[], routineNamedCall=query)
    for form in forms:
        obs = observe(db, form, query)
        require(obs["sqlstate"] == "00000" and obs["rows"] == [[None, "2"]], (form, query, obs))
    docs = reports(args, forms, path, ctx)
    if args.baseline:
        pending(docs, ctx)
    else:
        require([d["status"] for d in docs] == ["valid", "checked"] * 2 and all(
            [t["strictSkip"] for t in d["targetList"]["targets"]] == [True, False]
            for d in docs), (ctx, docs[0]))
    bad = dict(tables=[], routineNamedCall="SELECT public.f(TRUE), public.f(FALSE)")
    pending(reports(args, forms, path, bad), bad)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    input_pin = LEGACY_INPUTS if args.baseline else INPUTS
    batch = list(cases(args.binary, baseline=args.baseline))
    inputs = [(kind, n, forms, sql) for kind, n, forms, _, sql in batch]
    require(len(inputs) == len(set(inputs)) == 168 and digest(encoded(inputs)) == input_pin,
            ("target list population changed", len(inputs), digest(encoded(inputs))))
    results, seen = [], set()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=4) as pool:
        args.pool = pool
        path = Path(tmp) / "schema.json"
        db.execute("SET search_path = public")
        require(db.info.server_version == 160015 and
                db.execute("SELECT current_schemas(true)").fetchone()[0] == ["pg_catalog", "public"],
                "expected PostgreSQL 16.15 with stock-first public search path")
        controls(args, db, path)
        for case in batch:
            results.append(compare(args, db, path, case, seen))
    counts = Counter(row[0] for row in results)
    require(counts == {"00000": 82, "22P02": 2, "42804": 2, "42883": 82} and
            digest(encoded(results)) == RESULTS, (counts, digest(encoded(results))))
    print("SQL target lists", len(inputs), len({forms[1] for _, _, forms, _ in inputs}), len(LINES),
          dict(sorted(counts.items())), digest(encoded(inputs)), digest(encoded(results)))


if __name__ == "__main__":
    main()
