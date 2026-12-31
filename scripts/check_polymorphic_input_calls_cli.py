#!/usr/bin/env python3
"""Pair previously unresolved SQL routine arguments and row assignments with PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import typed
from check_polymorphic_search_path_cli import (INPUTS, LEGACY_INPUTS, KEYS, PRIOR_OPEN, context, corpus, pending,
                                               reports, verify_fields)
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import observe

PAIRS = "78e7b92838c99dd1c63022e90f0864d15734e0eb6938c2fd06626bb3bae08d79"
NATIVE = "93fd8ac68276c8db8dc827b25fbdf55a54b1ebb5a4da5bdc34ecda9e8ea976b1"


def probes(i):
    def reflect(actual):
        return f"SELECT x, pg_typeof(x) FROM anyctest({actual}) x"

    if i == 56:
        for raw in ("20000229", "24000229", "19991231", "20240430", "19700101", "99991231"):
            yield f"SELECT dfunc(to_date('{raw}', 'yyyymmdd'))"
    if i == 58:
        for actual in ("point(2,-3),11", "1.1,point(2.5,0)", "TRUE,point(-2.125,1)"):
            yield reflect(actual)
    if i == 60:
        for actual in ("11,'{12,13}'", "11,'{}'", "11,'{1,NULL,-3}'", "11,'{1,2147483648}'",
                       "11,'{1,bad}'", "1::smallint,'{-32768,32767}'", "1::smallint,'{32768}'",
                       "1::bigint,'{2147483648}'", "1.1,'{2.5,3.25}'", "11,ARRAY[point(2.5,-1)]"):
            yield reflect(actual)
    if i in {61, 63}:
        for raw in ("unknown", "empty", "(1,3]", "{[1,3)}"):
            yield reflect(f"12,'{raw}'")
    if i == 66:
        for actual in ("1,'{2}',point(1,2),'(3.5,-4)'", "1,'{2,3}',point(1,2),point(-2,1.5)",
                       "d=>'(3,4)',b=>'{1,2}',a=>11,c=>point(1,2)",
                       "1,'{bad}',point(1,2),'(3,4)'", "1,'{2}',12,'13'", "1,'{2}',12,'12.2'",
                       "1,'{2147483648}',12,'bad'", "1,'{bad}',12,'2147483648'"):
            yield reflect(actual)
    if i == 67:
        for base, values in (
                ("1::smallint", ("32767", "-32768", "32768", "-32769", "1.2")),
                ("11", (" 12 ", "2147483647", "-2147483648", "2147483648", "-2147483649",
                        "12_345", "0x10", "0b101", "0o77", "bad", "", "1e4")),
                ("1::bigint", ("9223372036854775807", "-9223372036854775808", "9223372036854775808")),
                ("1.25", ("12.5", "-1.23e3", "not_numeric")),
                ("TRUE", ("false", "Y", "off", "2"))):
            for value in values:
                yield reflect(f"{base},'{value}'")
        for actual in ("1,'2','3'", "1,'bad','2147483648'", "1,'2147483648','bad'",
                       "'2',11,'3'", "point(1,2),'(3,4)'"):
            yield reflect(actual)
    if i == 68:
        for actual in ("''", "'17'", "'(1,2)'", "f1=>'unknown'", "point(3,4)"):
            yield f"SELECT dup({actual})"
    if i == 72:
        for inner in ("missing_constructor(1,2)", "another_range('a','b','[]')", '"MixedName"(1,NULL)'):
            yield f"SELECT dup({inner})"
    if i in {73, 74}:
        for actual, descriptor in (("ARRAY[2,3]", "i point,v int"), ("ARRAY[2,3]", "i int,v point"),
                                   ("ARRAY[1.5]", "i int,v point"), ("ARRAY[1::bigint]", "i int,v point")):
            yield f"SELECT * FROM array_to_set({actual}) AS t({descriptor})"


def pairs(binary, *, baseline=False):
    rows = list(corpus(binary, baseline=baseline))
    require(digest(encoded(rows)) == (LEGACY_INPUTS if baseline else INPUTS),
            "changed regression declarations or callers")
    seen = set()
    for row in rows:
        i, line, forms, installed, name, query = row
        if (i, line) not in PRIOR_OPEN:
            continue
        yield row
        if i not in seen:
            seen.add(i)
            for q in probes(i):
                yield i, 0, forms, installed, name, q


def guards(args, path, cases):
    for i, line, forms, installed, name, query in cases:
        if not line:
            continue
        pending(reports(args, forms, path, dict(tables=[], routineNamedCall=query)), query)
        pending(reports(args, forms, path, context(query, [installed, installed])), query)
        if i == 56:
            for actual in ("to_date('20230229','YYYYMMDD')", "to_date('20080101','YYYYDDMM')",
                           "to_date('now','YYYYMMDD')", "point(1e500,0)", "other.point(1,2)"):
                q = f"SELECT {name}({actual})"
                pending(reports(args, forms, path, context(q, [installed])), q)
        if i == 72:
            for actual in ("could_be_type(1)", "other.textrange('a','b')", "dup(1,2)",
                           "missing(column_name,2)", "sqrt(1,2)"):
                q = f"SELECT {name}({actual})"
                pending(reports(args, forms, path, context(q, [installed])), q)


def verify(db, forms, case, obs, doc):
    i, line, _, _, name, query = case
    state = obs["sqlstate"]
    details = (i, line, query, obs, doc)
    lookup, call = doc["routineLookup"], doc["namedCall"]
    require(lookup["schema"] == "public" and lookup["name"] == name and
            lookup["searchPath"] == ["pg_catalog", "public"], details)
    if state == "00000":
        require(call["stage"] == "bound", details)
        verify_fields(db, forms, doc, obs, query, name)
    else:
        require(doc["diagnostic"]["code"] == "postgresql." + state, details)
    if i == 56:
        require(call["inputTypes"] == ["date"] and state == "00000", details)
    if i == 72:
        require(call["stage"] == "nested-lookup" and call["sqlstate"] == state == "42883"
                and call["name"] in obs["primary"] and "inputTypes" not in call, details)
    if i in {73, 74}:
        failure = doc["recordMismatch"]
        require(failure["index"] == int("v point" in query) and failure["target"] == "point"
                and failure["sqlstate"] == state == "42P13" and
                doc["recordCall"]["columns"][failure["index"]]["type"] == "point", details)
    if state == "42804":
        require(call["stage"] == "argument-resolution" and "inputConversions" not in doc, details)
    if state in ("22P02", "22003"):
        require(call == {"stage": "input-conversion", "sqlstate": state} and
                "routineBodySkipped" not in doc and "rangeProjection" not in doc, details)
    if i in {60, 66, 67} and "'" in query:
        checks = doc["inputConversions"]
        require(checks and checks[-1]["sqlstate"] == state and
                all(c["sqlstate"] == "00000" for c in checks[:-1]) and
                [c["index"] for c in checks] == sorted({c["index"] for c in checks}), details)
        if i == 67 and state == "00000":
            require(all(c["target"] + "[]" == obs["fields"][0][1] for c in checks), details)
        if i == 66 and "d=>" in query:
            require([(c["index"], c["target"]) for c in checks] == [(0, "point"), (1, "integer[]")], details)
        if i == 66 and line == 1119:
            require([(c["index"], c["target"]) for c in checks] == [(1, "integer[]"), (3, "point")], details)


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
        verify(db, forms, case, obs, doc)
    if line or state not in seen:
        seen.add(state)
        for form in forms:
            static = typed(args.binary, form, path)["static"]
            body = static.get("bodyAssurance", static)
            require(all(body.get(k) == doc.get(k) for k in (*KEYS, "status")), (detail, doc, body))
    return [state, obs.get("fields"), obs.get("rows")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    cases = list(pairs(args.binary, baseline=args.baseline))
    require(digest(encoded(cases)) == PAIRS and len(cases) == len({(c[2][1], c[5]) for c in cases}) and
            {c[:2] for c in cases if c[1]} == PRIOR_OPEN, (len(cases), digest(encoded(cases))))
    results, counts, seen = [], Counter(), set()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=4) as pool:
        args.pool = pool
        path = Path(tmp) / "schema.json"
        db.execute("SET search_path = public")
        require(db.execute("SELECT current_schemas(true)").fetchone()[0] == ["pg_catalog", "public"],
                "unexpected search path")
        guards(args, path, cases)
        for case in cases:
            result = compare(args, db, path, case, seen)
            results.append(result)
            counts[result[0]] += 1
    print("SQL input calls", len(cases), len(PRIOR_OPEN), dict(sorted(counts.items())),
          digest(encoded(cases)), digest(encoded(results)))
    require(digest(encoded(results)) == NATIVE, "changed native input observations")


if __name__ == "__main__":
    main()
