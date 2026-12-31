#!/usr/bin/env python3
"""Replay unqualified PostgreSQL 16.15 regression calls against singleton installations."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_source_bodies import SOURCES
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_records_cli import TYPES, descriptor
from check_polymorphic_source_calls import digest, encoded, population
from check_polymorphic_targets_cli import format_name
from check_polymorphic_values_cli import queries
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import REVIEWED, assurance, canonical_pin, definition, observe
from extract_statement_corpus import statement_spans


# Indices in REVIEWED map to unchanged caller lines in the same source file.
# The same call text can occur under different installed definitions.
LINES = {
    2: [560], 3: [561], 10: [398], 11: [132], 12: [140, 141], 13: [149, 150], 14: [158, 159],
    16: [726, 729], 17: [744, 745], 18: [751, 752], 19: [757, 759, 762], 20: [769, 772],
    21: [836], 22: [842], 23: [847], 24: [853], 25: [859], 26: [865], 33: [70], 34: [80],
    38: [132, 133], 39: [140, 141], 40: [148, 149], 41: [156, 157], 42: [164, 165], 43: [172, 173],
    53: [665, 666, 667, 668, 671, 672, 675], 55: [694, 695, 696, 697, 698], 56: [795, 796, 797, 798],
    57: [939, 940, 942, 943, 944, 946, 947, 948, 949, 951, 952, 953, 954, 957, 958, 959,
         961, 962, 963, 964, 966, 967, 968, 969, 972, 973, 974, 975],
    58: [1010, 1011, 1012, 1013], 59: [1022, 1023, 1024], 60: [1033, 1034, 1035, 1036, 1037, 1038],
    61: [1047, 1048, 1049, 1050, 1051], 62: [1060, 1061], 63: [1076, 1077, 1078, 1079, 1080],
    64: [1089, 1090], 65: [1105, 1106, 1107], 66: [1117, 1118, 1119, 1120],
    67: [1130, 1131, 1132, 1133, 1134, 1135], 68: [388, 389, 390, 391], 70: [402],
    71: [412, 413, 414], 72: [421, 422, 423], 73: [536, 537, 538, 540, 542], 74: [554, 555, 556, 557],
    75: [504, 507], 76: [522, 523], 77: [529, 530], 78: [535, 537, 540], 79: [608], 80: [614],
    81: [620], 82: [626], 83: [633],
}
# Calls left open in the first registry replay. Keep that population fixed for paired checks.
PRIOR_OPEN = {(56, 797), (58, 1012), (60, 1036), (60, 1037), (61, 1051), (63, 1080),
        (66, 1118), (66, 1119), (67, 1132), (67, 1133), (68, 389), (72, 423), (73, 542), (74, 557)}
QUALIFIED = "ee15a2db9301c91b060fddd78bff78840c1a90bf4825895765bc1e8a40914b05"
LEGACY_INPUTS = "c6d48194215d72a22a4f1fc688f54b2315a8e8cf3d88ea3dd30301227b48c1b0"
INPUTS = "c5f801e4d014f188e7875266a3ad238629762bd8da0c65a3e8cf9d664cccaccf"
RESULTS = "1b5c40dd0cecfaa73d72bc51cc6d80ce2d71c094c6909fc3caa9b779f5b892b9"
KEYS = ("routineLookup", "namedCall", "selectedCall", "procedureCall", "declaredRange",
        "rangeProjection", "recordCall", "routineBodySkipped", "diagnostic", "inputConversions", "recordMismatch")


@cache
def statements(source):
    text = (SOURCES / source).read_text()
    return [(text.count("\n", 0, a) + 1, text[a:b]) for a, b in statement_spans(text)]


def corpus(binary, *, baseline=False):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    require(len(rows) == 90 and digest(encoded([[r["sqlSha256"], r["canonicalSha256"]]
            for r in rows])) == REVIEWED, "reviewed SQL definitions changed")
    seen = set()
    direct = {rows[i]["canonicalSha256"] for i in LINES}
    for i, row in enumerate(rows):
        if i not in LINES and row["canonicalSha256"] in seen | direct:
            continue
        seen.add(row["canonicalSha256"])
        source = definition(row)
        info = typed(binary, source)
        canonical = info["canonical"]
        require(digest(canonical.encode()) == canonical_pin(row, baseline=baseline) and
                typed(binary, canonical)["ast"] == info["ast"], source)
        proc = info["static"]["outputRoutine"]
        name = proc["name"]
        forms = (source, canonical)
        installed = canonical.replace(sql_identifier(name), "public." + sql_identifier(name), 1)
        require(installed != canonical, source)
        if i in LINES:
            for line in LINES[i]:
                query, = [q for n, q in statements(row["source"]) if n == line]
                yield i, line, forms, installed, name, query
        elif name not in ("unnest", "concat"):
            # Keep this separate from the real caller population.
            query = next(queries(i, proc))[1].replace("public.", "", 1)
            yield i, 0, forms, installed, name, query


def context(query, definitions):
    return dict(tables=[], routineNamedCall=query,
                routineRegistry=dict(searchPath=["public"], definitions=definitions))


def reports(args, forms, path, ctx):
    path.write_text(json.dumps(ctx))
    futures = [args.pool.submit(assurance, args.binary, form, tier, path)
               for form in forms for tier in ("contract", "checked")]
    return [f.result() for f in futures]


def pending(docs, details):
    require(all(d["status"] == "unsupported" and "namedCall" not in d and "routineLookup" not in d
                for d in docs), (details, docs[0]))


def controls(args, path):
    src = "CREATE FUNCTION f(x anyelement) RETURNS anyelement LANGUAGE SQL AS 'SELECT x'"
    forms = (src, typed(args.binary, src)["canonical"])
    call = "SELECT f(1)"
    stored = src.replace(" f(", " public.f(")
    ctx = context(call, [stored])
    other = "CREATE FUNCTION public.f(integer) RETURNS integer LANGUAGE SQL AS 'SELECT 42'"
    repeated = context("SELECT f(1), f(2)", [stored])
    docs = reports(args, forms, path, repeated)
    if args.baseline:
        pending(docs, repeated)
    else:
        require([d["status"] for d in docs] == ["valid", "checked"] * 2 and all(
            [t["selectedCall"]["type"] for t in d["targetList"]["targets"]] == ["integer", "integer"]
            for d in docs), (repeated, docs[0]))
    for bad in [
        dict(tables=[], routineNamedCall=call), context(call, []), context(call, [src]),
        context(call, [stored, other]), context(call, [stored, stored]), context(call, [other]),
        context(call, [stored.replace("SELECT x", "SELECT NULL")]),
        context(call, [stored.replace("public", "other")]),
        context(call, [stored.replace(".f(", ".g(")]),
        dict(ctx, routineInvocationTypes=["text"]), dict(ctx, unexpected=True),
        dict(ctx, routineRegistry=dict(searchPath=["other", "public"], definitions=[stored])),
        dict(ctx, routineRegistry=dict(searchPath=[], definitions=[stored])),
        dict(ctx, routineRegistry=dict(ctx["routineRegistry"], unexpected=True)),
        *(context(q, [stored]) for q in [
            "SELECT other.f(1)", "SELECT g(1)", "SELECT f(f(2))",
            "SELECT f(x) FROM t", "SELECT * FROM f(1), f(2)", "SELECT f(1); SELECT 2",
            "SELECT pg_typeof(x) FROM f(1) x GROUP BY x",
            "SELECT f(multirange(int4range(2,1)))", "SELECT f(multirange(int4range(1,2),int4range(2,3)))",
            "SELECT f(int4range(int8range(1,2)))", "SELECT f(other.multirange(int4range(1,2)))",
            "SELECT f(array_append(ARRAY[a],b)) FROM (VALUES (1,TRUE)) v(a,b)",
        ]),
    ]:
        pending(reports(args, forms, path, bad), bad)
    for name in ("unnest", "concat", "int4", "pg_typeof"):
        colliding = tuple(form.replace(" f(", f" {name}(").replace('"f"(', f'"{name}"(') for form in forms)
        bad = context(f"SELECT {name}(1)", [stored.replace(".f(", f".{name}(")])
        pending(reports(args, colliding, path, bad), bad)


def verify_fields(db, forms, doc, obs, query, name):
    fields = obs["fields"]
    detail = (query, obs, doc)
    if "rangeProjection" in doc:
        cols = doc["rangeProjection"]["columns"]
        require(not cols[-1]["nullable"] and fields[-1] == ["pg_typeof", "regtype"] and
                all(row[1] == fields[0][1] for row in obs["rows"]), detail)
    elif "procedureCall" in doc:
        cols = doc["procedureCall"]["fields"]
    elif "selectedCall" in doc:
        cols = [doc["selectedCall"]]
    elif "declaredRange" in doc:
        cols = doc["declaredRange"]["visibleColumns"]
    elif "recordCall" in doc and "visibleColumns" in doc["recordCall"]:
        cols = doc["recordCall"]["visibleColumns"]
        shape = [[c["name"], TYPES.get(c["type"], c["type"])] for c in cols]
        require(all(descriptor(db, form, query) == shape for form in forms), detail)
        return
    elif "recordCall" in doc:
        require(fields == [[name, "record"]] and doc["recordCall"]["inferredTypes"] == ["integer", "text"],
                detail)
        return
    else:
        # Named and variadic direct targets expose the ordered inputs.
        require(len(fields) == 1 and fields[0][0] == name and doc["namedCall"]["stage"] == "bound", detail)
        return
    require([[c["name"], format_name(c["type"])] for c in cols] == fields, detail)


def explicit(case):
    i, line, _, _, name, query = case
    if (i, line) in PRIOR_OPEN or not line or i not in {10, 19, 20, 34, *range(58, 68), 81}:
        return None
    # Repeat the new argument/projection cases under the existing qualified
    # caller interface. Build this SQL independently from the Lean report.
    q = query.replace(name + "(", "public." + name + "(", 1)
    require(q != query, case)
    return q.replace("pg_typeof(", "pg_catalog.pg_typeof(")


def compare(args, db, path, case, seen):
    i, line, forms, installed, name, query = case
    obs, other = [observe(db, form, query) for form in forms]
    state = obs["sqlstate"]
    detail = (i, line, query, obs)
    require(obs == other, (detail, other))
    docs = reports(args, forms, path, context(query, [installed]))
    doc = docs[0]
    if args.baseline:
        pending(docs, detail)
    else:
        expected = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in docs] == expected * 2 and all(
            d["externalConditions"] and all(d.get(k) == doc.get(k) for k in KEYS)
            for d in docs), (detail, doc))
        lookup = doc["routineLookup"]
        require(lookup["name"] == name and lookup["schema"] == "public" and
                lookup["searchPath"] == ["pg_catalog", "public"] and
                f'"public"."{name}"(' in lookup["qualifiedCall"] and doc["namedCall"], (detail, doc))
        if state == "00000":
            verify_fields(db, forms, doc, obs, query, name)
        else:
            require(doc["diagnostic"]["code"] == "postgresql." + state, (detail, doc))
    key = (state, "pg_typeof" in query, line == 0, (i, line) in PRIOR_OPEN, query.startswith("CALL"))
    if key not in seen:
        seen.add(key)
        for form in forms:
            static = typed(args.binary, form, path)["static"]
            body = static.get("bodyAssurance", static)
            require(all(body.get(k) == doc.get(k) for k in (*KEYS, "status")), (detail, doc, body))
        pending(reports(args, forms, path, dict(tables=[], routineNamedCall=query)), detail)
    qualified = explicit(case)
    if qualified:
        for form in forms:
            twin = observe(db, form, qualified)
            require(all(twin.get(k) == obs.get(k) for k in ("sqlstate", "fields", "rows")),
                    (detail, qualified, twin))
        direct = reports(args, forms, path, dict(tables=[], routineNamedCall=qualified))
        if args.baseline:
            pending(direct, qualified)
        else:
            for d, peer in zip(direct, docs, strict=True):
                require("routineLookup" not in d and d["status"] == peer["status"] and
                        all(d.get(k) == peer.get(k) for k in KEYS if k != "routineLookup"),
                        (qualified, d, peer))
    return [state, obs.get("fields"), obs.get("rows")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    input_pin = LEGACY_INPUTS if args.baseline else INPUTS
    cases = list(corpus(args.binary, baseline=args.baseline))
    require(len(cases) == 188 and 186 == len({(forms[1], query) for _, _, forms, _, _, query in cases}) and
            digest(encoded(cases)) == input_pin, ("caller inputs changed", len(cases), digest(encoded(cases))))
    qualified = [q for c in cases if (q := explicit(c))]
    require(sum(bool(c[1]) for c in cases) == 159 and PRIOR_OPEN <= {c[:2] for c in cases} and
            len(qualified) == 39 and digest(encoded(qualified)) == QUALIFIED, "changed caller groups")
    results, counts, added, seen = [], Counter(), Counter(), set()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=4) as pool:
        args.pool = pool
        path = Path(tmp) / "schema.json"
        db.execute("SET search_path = public")
        require(db.execute("SELECT current_schemas(true)").fetchone()[0] == ["pg_catalog", "public"],
                "unexpected search path")
        controls(args, path)
        for case in cases:
            result = compare(args, db, path, case, seen)
            results.append(result)
            if (case[0], case[1]) in PRIOR_OPEN:
                added[result[0]] += 1
            else:
                counts[result[0]] += 1
    require(counts == {"00000": 144, "42601": 1, "42804": 6, "42883": 23}, counts)
    require(added == {"00000": 5, "22P02": 1, "42804": 3, "42883": 3, "42P13": 2}, added)
    print("SQL routine lookup", len(cases), len({c[2][1] for c in cases}), len(cases) - sum((counts + added).values()),
          dict(sorted((counts + added).items())), len(qualified), digest(encoded(qualified)),
          digest(encoded(cases)), digest(encoded(results)))
    require(digest(encoded(results)) == RESULTS, "native search-path results changed")


if __name__ == "__main__":
    main()
