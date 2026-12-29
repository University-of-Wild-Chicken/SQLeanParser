#!/usr/bin/env python3
"""Replay installed numeric range calls against PostgreSQL 16.15 and both assurance levels."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_named_ranges_cli import environment
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_search_path_cli import pending, reports, statements
from check_polymorphic_source_calls import digest, encoded, population
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import definition, observe

ROOT = "src/test/regress/sql/"
ORIGINAL = {31: 52, 33: 68, 34: 78, 35: 93, 36: 106}
MULTI = {16, 17, 19, 34, 36, 39, 41, 42, 43, 63}
INPUTS = "94631586d5db80c22e35b8de255c494455326f369ab94d65f79a5245790c06db"
OBSERVATIONS = "aa5374b926128e2120d82f46202f441b335cb9b0b7e69599648a98d7805b2baf"


def extra(index, bad=False):
    if index in (33, 34):
        return ["7.8", "11::real"] if not bad else ["FALSE", "11"]
    if index in (35, 36):
        return ["ARRAY[11,12]"] if not bad else ["ARRAY[true]"]
    if index in (16, 75):
        return ["ARRAY[7::double precision]"] if not bad else ["ARRAY[7]"]
    if index in (19, 78):
        return ["ARRAY[7::smallint]"] if not bad else ["ARRAY[false]"]
    if index in (61, 63):
        return ["7::bigint"] if not bad else ["true"]
    return []


def target(index, name, span, args, packed, public=False):
    if packed:
        span = ("pg_catalog." if public else "") + "multirange(" + span + ")"
    params = args + [span] if index in (16, 19, 61, 63, 75, 78) else [span] + args
    return ("public." if public else "") + name + "(" + ", ".join(params) + ")"


def cases(binary):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    setup, = [s for n, s in statements(ROOT + "test_setup.sql") if n == 242]
    for i in [31, 33, 34, 35, 36, 16, 17, 19, 38, 39, 40, 41, 42, 43, 61, 63, 75, 76, 78]:
        row = rows[i]
        source = definition(row)
        info = typed(binary, source)
        name = info["static"]["outputRoutine"]["name"]
        forms = source, info["canonical"]
        require(digest(forms[1].encode()) == row["canonicalSha256"]
                and typed(binary, forms[1])["ast"] == info["ast"], forms)
        installed = forms[1].replace(f'"{name}"', f'public."{name}"', 1)
        require(installed != forms[1], source)
        if i in ORIGINAL:
            require(row["source"] == ROOT + "polymorphism.sql", row)
            call, = [q for n, q in statements(row["source"]) if n == ORIGINAL[i]]
            yield i, ORIGINAL[i], forms, installed, "float8range", setup, call

        multi = i in MULTI

        def fn(span, args=None, public=False):
            return target(i, name, span, extra(i) if args is None else args, multi, public)

        for kind, ddl in [("float8range", setup),
                          ("half_span", "CREATE TYPE public.half_span AS RANGE (subtype=float8)")]:
            good = fn(kind + "(-1.25,7.5)")
            wide = fn("public." + kind + "(1,8,'[]')", public=True)
            stock_args = (["3", "1::smallint"] if i in (33, 34) else
                          ["ARRAY[3]"] if i in (16, 75) else
                          ["3"] if i in (61, 63) else extra(i))
            stock = fn("pg_catalog.int4range(1,4)", stock_args)
            targets = [good, wide, good + " AS a, " + stock + " AS a, " + wide + " AS a",
                       stock + ", " + good, good + ", " + fn(kind + "(NULL,NULL)"),
                       fn(kind + "(7,2)"), fn(kind + "(7,2,'xx')"), fn(kind + "(1,2,NULL)"),
                       fn(kind + "(true,2)"), fn(kind + "(1,2,false)")]
            if i not in (16, 75):
                targets.append(fn("int8range(1,5)", stock_args) + ", " +
                               fn("numrange(1.2,3.4)", stock_args) + ", " + good)
            if extra(i):
                targets += [fn(kind + "(1,2)", extra(i, True)),
                            fn(kind + "(7,2)") + ", " + fn(kind + "(1,2)", extra(i, True))]
                if i not in (16, 75):
                    targets += [good + ", " + fn("int4range(1,2)", ["1.25", "1"] if i in (33, 34)
                                                else ["1.25"] if i in (61, 63) else ["ARRAY[1.25]"])]
            for expr in targets:
                yield i, 0, forms, installed, kind, ddl, "SELECT " + expr


def controls(args, path, first):
    _, _, forms, installed, _, ddl, query = first
    ctx = environment(installed, ddl, query)
    cases = [
        dict(routineRegistry={"searchPath": ["public"], "definitions": []}),
        dict(routineRegistry={"searchPath": ["public"], "definitions": [installed, installed]}),
        dict(routineRegistry={"searchPath": ["other"], "definitions": [installed]}),
        dict(routineRegistry={"searchPath": ["public"], "definitions": [installed.replace("upper", "lower")]}),
        dict(routineRangeType=ddl.replace("float8mi", "float4mi")),
        dict(routineRangeType=ddl + " SELECT 1;"),
        dict(routineRangeType="CREATE TYPE float8range AS RANGE (subtype=numeric)"),
        dict(routineInvocationTypes=["int4range"]),
        dict(tables=[dict(name="unexpected", columns=[])]),
        *(dict(routineNamedCall=q) for q in [
            query.replace("float8range", "missing.float8range"),
            query.replace("4.5", "random()"), query.replace("4.5", "4.500000000000001"),
            query.replace("7.8", "1e200"), query.replace(";", " WHERE false;"),
            "SELECT polyf(float8range(1,2)), 1",
            "SELECT polyf(float8range(1,2)); SELECT 1",
            "SELECT polyf(float8range(3,2)), polyf(int4range(1,2,'xx'))",
        ]),
    ]
    for updates in cases:
        bad = dict(ctx, **updates)
        pending(reports(args, forms, path, bad), bad)


def specialized(db, source, sql):
    # Ask PostgreSQL for the definition's formal OIDs. A second SQL body
    # with exactly those inputs reports the specialized parameter types.
    # Roll back the original before installing the observer under its name.
    with db.transaction(force_rollback=True):
        db.execute(source, prepare=False)
        (name, inputs, count), = db.execute("""
            SELECT proname, oidvectortypes(proargtypes), pronargs
              FROM pg_proc
             WHERE pronamespace = 'public'::regnamespace
               AND prolang = (SELECT oid FROM pg_language WHERE lanname='sql')
        """).fetchall()
    require(re.fullmatch(r"[a-z_][a-z_0-9]*", name) and 0 < count <= 100, (name, count))
    cells = ", ".join(f"pg_typeof(${n})::text" for n in range(1, count + 1))
    observer = (f'CREATE FUNCTION public."{name}"({inputs}) RETURNS text LANGUAGE sql '
                f"AS $$SELECT array_to_string(ARRAY[{cells}], '|')$$")
    answer = observe(db, observer, sql)
    require(answer["sqlstate"] == "00000", (observer, sql, answer))
    row, = answer["rows"]
    return [text.split("|") for text in row]


def compare(args, db, path, case, seen):
    i, line, forms, installed, name, ddl, sql = case
    with db.transaction(force_rollback=True):
        db.execute(ddl)
        catalog = db.execute("""SELECT rngtypid::regtype::text, rngmultitypid::regtype::text,
                                       rngsubdiff::oid, rngsubtype::oid, rngsubopc, rngcanonical::oid
                                FROM pg_range WHERE rngtypid=%s::regtype""", (name,)).fetchone()
        require(catalog[3:] == (701, 3123, 0), catalog)
        result, canonical = [observe(db, form, sql) for form in forms]
        require(result == canonical, (case, result, canonical))
        parameters = specialized(db, forms[0], sql) if result["sqlstate"] == "00000" else None
    ctx = environment(installed, ddl, sql)
    answers = reports(args, forms, path, ctx)
    state = result["sqlstate"]
    key = i, line, sql, catalog, result, str(answers[0])[:900]
    if args.baseline:
        pending(answers, key)
    else:
        statuses = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in answers] == statuses * 2 and all(
            d["externalConditions"] and d["numericRangeCall"] == answers[0]["numericRangeCall"]
            and d.get("diagnostic") == answers[0].get("diagnostic") for d in answers), key)
        report = answers[0]["numericRangeCall"]
        require(tuple(report[k] for k in ("installedRange", "installedMultirange", "subtypeDiff"))
                == catalog[:3] and report["schema"] == "public" and report["packed"] == (i in MULTI), key)
        if state == "00000":
            require([d["evidence"] for d in answers] == ["declarative-derivation", "checker-acceptance"] * 2,
                    key)
            require([t["parameterTypes"] for t in report["targets"]] == parameters, (key, parameters))
            require(report["columns"] == result["fields"] and report["stage"] == "body"
                    and [t["column"] for t in report["targets"]] == [n for n, _ in result["fields"]]
                    and all(t["bound"] for t in report["targets"]), key)
        else:
            require(report["sqlstate"] == state and answers[0]["diagnostic"]["code"] == "postgresql." + state
                    and "columns" not in report, key)
        if line:
            require(state == "00000" and
                    [t["subtype"] for t in report["targets"]] == ["integer", "double precision"], key)
    sample = i, state, bool(line)
    if sample not in seen:
        seen.add(sample)
        for form in forms:
            static = typed(args.binary, form, path)["static"]
            body = static.get("bodyAssurance", static)
            require(all(body.get(k) == answers[0].get(k) for k in ("status", "diagnostic", "numericRangeCall")),
                    (key, body))
    return state, catalog, result, parameters


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    batch = list(cases(args.binary))
    inputs = digest(encoded(batch))
    require(len({(c[2], c[5], c[6]) for c in batch}) == len(batch), "duplicate caller")
    require(inputs == INPUTS, inputs)
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp, ThreadPoolExecutor(4) as pool:
        args.pool = pool
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("SET search_path=public")
        path = Path(tmp) / "context.json"
        controls(args, path, batch[0])
        seen = set()
        results = [compare(args, db, path, case, seen) for case in batch]
    observations = digest(encoded(results))
    counts = dict(sorted(Counter(row[0] for row in results).items()))
    require(observations == OBSERVATIONS, (observations, counts))
    print("Numeric range SQL calls", len(batch), len({c[2][1] for c in batch}), sum(bool(c[1]) for c in batch),
          counts, inputs, observations)


if __name__ == "__main__":
    main()
