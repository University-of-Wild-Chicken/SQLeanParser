#!/usr/bin/env python3
"""Compare PostgreSQL 16.15 analysis and planning of SQL-language table functions."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_records_cli import TYPES
from check_polymorphic_search_path_cli import context, pending, reports, statements
from check_polymorphic_source_calls import digest, encoded, population
from check_polymorphic_targets_cli import format_name
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import REVIEWED, canonical_pin, definition, observe

LEGACY_INPUTS = "bc815dad49cc239d09e207a51c85880c65ab862ef6fe0be48e8f4a84fb37c167"
INPUTS = "bd2926f83c9697f662fa89bc5c9597c9beaa5d7c0d1649620de9e5a9243fb425"
OBSERVATIONS = "f175ccb211da627ea55bdc769d50b5958b8c6a9b4005e18184395b7a13c59f3a"
KEYS = ("routineLookup", "namedCall", "inputConversions", "recordMismatch", "recordCall", "declaredRange",
        "routineExplain", "explainChild", "diagnostic")
ORIGINAL = {73: 545, 74: 558}
CHILD = {2: 560, 3: 561, 26: 865, 83: 633}


def plans(i, row, name):
    source = dict(statements(row["source"]))
    if i in ORIGINAL:
        line = ORIGINAL[i]
        yield line, source[line], source[540], False
        for n in (537, 538, 540, 542):
            child = source[n]
            yield 0, "EXPLAIN " + child, child, False
        for opts in ("FORMAT JSON", "FORMAT YAML", "FORMAT XML", "FORMAT XML, FORMAT JSON",
                     "BUFFERS, COSTS OFF", "GENERIC_PLAN", "TIMING OFF", "ANALYZE, ANALYZE OFF",
                     "WAL", "TIMING", "ANALYZE, GENERIC_PLAN", "FORMAT bogus", "FOO",
                     "VERBOSE bogus, VERBOSE TRUE"):
            child = source[542]
            yield 0, f"EXPLAIN ({opts}) " + child, child, False
        for arg, suffix in [
            ("ARRAY[1]", "t(i int)"), ("ARRAY[1]", "t(i int,v int,x int)"),
            ("ARRAY[1]", "t(i int,v text)"), ("ARRAY[1]", "t(i int,i int)"),
            ("ARRAY[1]", "t(i point,v int)"), ("ARRAY[1]", "t(i text,v text)"),
            ("ARRAY['a']", "t(i int,v int)"), ("ARRAY[1.25]", "t(i bigint,v numeric)"),
            ("ARRAY[true]", "t(i int,v boolean)"), ("ARRAY[1]", "t(i numeric(4,2),v int)"),
            ("NULL::int[]", "t(i int,v int)"), ("NULL", "t(i int,v int)"),
            ("'str'", ""), ("1", "t(i int,i int)"), ("1,2", "t(i int,v int)"),
        ]:
            child = f"SELECT * FROM {name}({arg}) {suffix}"
            for option in ("", " (WAL)"):
                yield 0, "EXPLAIN" + option + " " + child, child, False
        for ordinal in ("", " WITH ORDINALITY"):
            for spec in ("i int,v text", "i point,v text", "i int"):
                child = f"SELECT * FROM ROWS FROM ({name}(ARRAY['a']) AS ({spec})){ordinal}"
                yield 0, "EXPLAIN " + child, child, False
        for spec in ("i numeric(4,2),v text", "i point,v text"):
            for target in ("t.*", "v AS value, t.i, t.v", "v IS NULL AS flag", "v, missing",
                           "other.*", "t.i, pg_typeof(v)", "*, t.v"):
                child = f"SELECT {target} FROM {name}(ARRAY['a']) AS t({spec})"
                yield 0, "EXPLAIN " + child, child, False
                if target == "v, missing":
                    yield 0, "EXPLAIN (TIMING) " + child, child, False
        for key in (537, 538, 540, 542):
            child = source[key].replace(name + "(", "public." + name + "(")
            yield 0, "EXPLAIN (VERBOSE, COSTS OFF) " + child, child, True
    else:
        children = {
            2: ["ARRAY[1.25]", "ARRAY['x']", "ARRAY[1::smallint]"],
            3: ["ARRAY[[1.25],[2.25]]", "ARRAY[['x']]"],
            10: ["ARRAY[1],2", "ARRAY[1.25],2.5", "ARRAY[1],true", "ARRAY[1],'bad'"],
            26: ["123, int4multirange(int4range(1,11))", "true, int4multirange(int4range(1,11))"],
            83: ["int4range(1,11)", "int8range(1,11)", "numrange(1.2,2.3)"],
        }
        if i in CHILD:
            child = source[CHILD[i]]
            yield 0, "EXPLAIN (VERBOSE, COSTS OFF) " + child, child, False
        for target in ("t.*", "x AS value, x IS NULL AS flag", "t.x, absent"):
            child = f"SELECT {target} FROM {name}({children[i][0]}) AS t(x)"
            yield 0, "EXPLAIN (FORMAT XML) " + child, child, False
        for args in children[i]:
            for suffix in ("", " WITH ORDINALITY", " AS t(x int)"):
                child = f"SELECT * FROM {name}({args}){suffix}"
                yield 0, "EXPLAIN (FORMAT JSON) " + child, child, False


def cases(binary, *, baseline=False):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    require(len(rows) == 90 and digest(encoded([[r["sqlSha256"], r["canonicalSha256"]]
            for r in rows])) == REVIEWED, "changed family cohort")
    for i in (73, 74, 2, 3, 10, 26, 83):
        row = rows[i]
        src = definition(row)
        item = typed(binary, src)
        canon = item["canonical"]
        require(digest(canon.encode()) == canonical_pin(row, baseline=baseline) and
                typed(binary, canon)["ast"] == item["ast"], src)
        name = item["static"]["outputRoutine"]["name"]
        installed = canon.replace(sql_identifier(name), "public." + sql_identifier(name), 1)
        for line, query, child, direct in plans(i, row, name):
            require(query.lower().endswith(child.lower()), query)
            yield i, line, (src, canon), installed, name, query, child, direct


def analyze(db, form, child):
    """DESCRIBE after Parse, before planning or executing a possibly incompatible record."""
    from psycopg.pq import DiagnosticField, ExecStatus
    with db.transaction(force_rollback=True):
        db.execute(form, prepare=False)
        parsed = db.pgconn.prepare(b"", child.encode())
        if parsed.status == ExecStatus.FATAL_ERROR:
            return parsed.error_field(DiagnosticField.SQLSTATE).decode(), None
        require(parsed.status == ExecStatus.COMMAND_OK, parsed)
        result = db.pgconn.describe_prepared(b"")
        require(result.status == ExecStatus.COMMAND_OK and result.nfields, child)
        return "00000", [[result.fname(j).decode(), db.execute(
            "SELECT format_type(%s::oid,%s)", (result.ftype(j), result.fmod(j))).fetchone()[0]]
            for j in range(result.nfields)]


def native(db, form, query, child, line):
    parsed, fields = analyze(db, form, child)
    result = observe(db, form, query)
    state = result["sqlstate"]
    require(parsed in ("00000", state), (parsed, child, result))
    if line:
        scan = "public.array_to_set" if line == 545 else "pg_catalog.generate_subscripts"
        require(state == "00000" and scan in result["rows"][0][0], (line, result))
    # Omit plan costs, memory and other variable measurements.
    return state, result.get("fields"), parsed, fields


def compare(args, db, path, case, seen):
    i, line, forms, installed, name, query, child, direct = case
    native1, native2 = [native(db, f, query, child, line) for f in forms]
    require(native1 == native2, (query, native1, native2))
    state, fields, parsed, child_fields = native1
    ctx = dict(tables=[], routineNamedCall=query) if direct else context(query, [installed])
    docs = reports(args, forms, path, ctx)
    doc = docs[0]
    key = i, query, native1, str(doc)[:1400]
    if args.baseline:
        pending(docs, key)
    else:
        status = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in docs] == status * 2 and all(d["externalConditions"] and
                all(d.get(k) == doc.get(k) for k in KEYS) for d in docs), key)
        require(("routineLookup" not in doc) if direct else doc["routineLookup"]["name"] == name, key)
        p = doc["routineExplain"]
        require(p["strict"] == (i == 73), key)
        if state == "00000":
            require(p["stage"] == "planned" and [[c["name"], c["type"]] for c in p["columns"]] == fields
                    and len(fields) == 1 and not p["columns"][0]["nullable"], key)
        else:
            require("columns" not in p and p["sqlstate"] == state and
                    doc["diagnostic"]["code"] == "postgresql." + state, key)
        if parsed != "00000":
            require("inlineCheck" not in p and p["stage"] in ("range-binding", "candidate-lookup",
                    "name-lookup", "argument-resolution", "input-conversion", "projection"), key)
        else:
            bound = doc["recordCall"] if i in ORIGINAL else doc["declaredRange"]
            require([[c["name"], format_name(TYPES.get(c["type"], c["type"]))]
                     for c in doc["explainChild"]["columns"]] == child_fields, key)
            if child.upper().startswith("SELECT * FROM"):
                require([[c["name"], format_name(TYPES.get(c["type"], c["type"]))]
                         for c in bound["visibleColumns"]] == child_fields, key)
            if state in ("00000", "42P13"):
                expected = i not in (73, 26, 83) and "WITH ORDINALITY" not in child
                require(p["inlineCheck"] == expected, key)
                if state == "42P13":
                    require(p["stage"] == "sql-inlining" and expected and
                            doc["recordMismatch"]["sqlstate"] == state, key)
                else:
                    require("recordMismatch" not in doc, key)
            else:
                require("inlineCheck" not in p and p["stage"] == "explain-options", key)
    sample = i, bool(line), state, direct
    if sample not in seen:
        seen.add(sample)
        for f in forms:
            static = typed(args.binary, f, path)["static"]
            body = static.get("bodyAssurance", static)
            require(all(body.get(k) == doc.get(k) for k in (*KEYS, "status")), (key, body))
    return native1


def controls(args, path, case):
    _, _, forms, installed, _, query, child, _ = case
    tests = [dict(tables=[], routineNamedCall=query), context(query, []),
             context(query, [installed, installed]), dict(context(query, [installed]), extra=True)]
    tests.extend(context(q, [installed]) for q in (
        "EXPLAIN ANALYZE " + child, query + " SELECT 1;", query.replace("*", "count(*)"),
        query.replace("array['one', 'two']", "ARRAY[random()]"),
        query.replace("array['one', 'two']", "ARRAY[(SELECT 1)]"),
        query.replace("array_to_set(", "other.array_to_set("), query.rstrip(";") + " WHERE false"))
    for ctx in tests:
        pending(reports(args, forms, path, ctx), ctx)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    input_pin = LEGACY_INPUTS if args.baseline else INPUTS
    batch = list(cases(args.binary, baseline=args.baseline))
    inputs = digest(encoded(batch))
    require(len({(c[2], c[5]) for c in batch}) == len(batch), "duplicate caller")
    require(inputs == input_pin, inputs)
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp, ThreadPoolExecutor(4) as pool:
        args.pool = pool
        db.execute("SET search_path=public")
        path = Path(tmp) / "context.json"
        controls(args, path, batch[0])
        seen = set()
        results = [compare(args, db, path, case, seen) for case in batch]
    observations = digest(encoded(results))
    counts = dict(sorted(Counter(row[0] for row in results).items()))
    require(observations == OBSERVATIONS, (observations, counts))
    print("Polymorphic SQL EXPLAIN", len(batch), len({c[2][1] for c in batch}), sum(bool(c[1]) for c in batch),
          counts, inputs, observations)


if __name__ == "__main__":
    main()
