#!/usr/bin/env python3
"""Verify row-specific polymorphic calls over mixed NULL inputs on PG 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_polymorphic_targets_cli import format_name
from check_polymorphic_values_cli import declarations, queries
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, literal, observe, vectors


LEGACY_PAIRS = "e47a6428273ef908bdb10a706bc3e7766ecb0da06d433f29c4cd79a22702f22d"
PAIRS = "53c33b362e62660a7e3131ed77c50b78ce36f4c9bd00f593727ba49afd2ed532"
OBSERVATIONS = "bd9ce5a50605f8801a53a1bd0fe19a946a09ef0a38ac006d84776fdccc5a6b97"


def mixed(i, proc):
    # Keep the full input and the widened input. A third row makes every
    # column nullable without changing the common type.
    promoted = next(q for case, q in queries(i, proc) if case == "promote")
    width = len(proc["args"])
    blank = "(" + ",".join(["NULL"] * width) + ")"
    yield "promote", promoted.replace("VALUES ", "VALUES " + blank + ",")
    first = vectors(proc, arithmetic=True)[0]["types"]
    cells = list(map(literal, first))
    if proc["name"] == "unnest2":
        cells = [f"ARRAY[{cells[0]},{cells[0]}]"]
    name = "public." + sql_identifier(proc["name"])
    packed = proc.get("parameterLayout", {}).get("variadic")

    def query(kind, labels, args, rows):
        text = f"SELECT {name}({args}) AS result FROM (VALUES {rows}) AS v({labels})"
        return kind, text

    def rows(values):
        def row(mask):
            return "(" + ",".join("NULL" if k % 2 == mask else x
                                    for k, x in enumerate(values)) + ")"
        return ",".join([row(2), row(0), row(1)])

    cols = ["c" + str(k) for k in range(width)]
    args = ["v." + c for c in cols]
    if packed:
        args[-1] = "VARIADIC " + args[-1]
    yield query("alternate", ",".join(cols), ",".join(args), rows(cells))
    if packed:
        labels = cols + ["lastval"]
        values = cells[:-1] + [literal(first[-1][:-2])] * 2
        yield query("expanded", ",".join(labels), ",".join(labels), rows(values))
    if i in {10, 45, 51}:
        yield query("family", "a,b", "a,v.b", "(NULL,1),(ARRAY[3],NULL),(ARRAY[4],5::bigint)")
        yield query("untyped", "a,b", "v.a,b", "(NULL,NULL),(ARRAY[1],NULL)")
        yield query("missing", "a,b", "v.a,missing", "(NULL,3),(ARRAY[1],NULL)")
        yield query("qualifier", "a,b", "absent.a,b", "(NULL,3),(ARRAY[1],NULL)")
        yield query("category", "a,b", "a,b", "(NULL,1),(ARRAY[1],true)")
    if i in {27, 28, 48}:
        yield query("operator", "a", ",".join(["v.a"] * width), "(NULL),(true),(false)")
    if i == 48:
        both = "(NULL,true),(false,NULL)"
        yield query("strictPlan", "a,b", "v.a,b,v.a", both)
        yield query("strictFold", "a,b", "v.a,b,NULL", both)
        yield query("strictSkip", "a,b", "v.a,b,v.a", "(NULL,1),(2,NULL)")
    if i == 57:
        yield query("default", "x", "a=>x", "(1),(NULL),(2::bigint)")
    if i == 66:
        yield query("reorder", "a,b,c,d", "v.a,v.b,d=>v.d,c=>c",
                    "(1,ARRAY[1],NULL,3),(2,NULL,2::bigint,NULL),(NULL,ARRAY[2],2,1)")


def expected_binding(proc, kind, row, index):
    inputs = [cell is None for cell in row]
    if kind == "expanded":
        inputs = inputs[:-2] + [False]
    elif kind == "default":
        inputs += [True, False]
    elif kind in {"strictSkip", "strictPlan", "strictFold"}:
        inputs += [True if kind == "strictFold" else inputs[0]]
    elif kind == "operator":
        inputs *= len(proc["args"])
    action = "enterBody"
    if proc["strict"] and any(inputs):
        action = "returnEmptySet" if proc["setResult"] else "returnNull"
    return dict(index=index, nullInputs=inputs, onCall=action)


def verify(kind, proc, query, result, relation, doc):
    state = result["sqlstate"]
    details = (kind, query, result, doc)
    report = doc["namedCall"]
    require("nullInputs" not in report, details)
    if kind == "category":
        require(report == dict(stage="values-type", index=1, sqlstate="42804", types=["integer", "boolean"])
                and state == relation["sqlstate"] == "42804", details)
        return
    source = report["valuesSource"]
    columns, rows = source["columns"], relation["rows"]
    require(source["rows"] == len(rows) and source["alias"] == "v" and
            [[c["name"], format_name(c["type"])] for c in columns] == relation["fields"], details)
    for k, col in enumerate(columns):
        bits = [row[k] is None for row in rows]
        if len(set(bits)) == 1:
            require(col["isNull"] == bits[0] and "nulls" not in col, details)
        else:
            require(col["nulls"] == bits and "isNull" not in col, details)
    if report["stage"] != "bound":
        require(report["sqlstate"] == state and "rowBindings" not in report and
                kind in {"missing", "qualifier", "family", "untyped"}, details)
        return
    expected = [expected_binding(proc, kind, row, n) for n, row in enumerate(rows)]
    require(report["rowBindings"] == expected, details)
    if kind in {"promote", "alternate"}:
        require(report["inputTypes"] == [c["type"] for c in columns], details)
    if kind == "expanded":
        require(report["variadic"] == "expanded" and report["variadicElements"] == 2, details)
    if kind == "reorder":
        require(report["positions"] == [0, 1, 3, 2], details)
    if kind == "default":
        require(report["defaults"] == [1, 2], details)
    if state != "00000":
        require(state == "42883" and kind in {"operator", "strictPlan"} and
                doc.get("routineBodyPlanning", False) == (kind == "strictPlan"), details)
        return
    skipped = all(row["onCall"] != "enterBody" for row in expected)
    require(doc.get("routineBodySkipped", False) == skipped, details)
    if proc["name"] == "array_to_set":
        require(result["fields"] == [["result", "record"]] and
                doc["recordCall"]["inferredTypes"] == ["integer", columns[0]["type"][:-2]], details)
    else:
        target = doc["selectedCall"]
        require([[target["name"], format_name(target["type"])]] == result["fields"] and
                target["setReturning"] == proc["setResult"], details)
    if proc["strict"] and not proc["setResult"]:
        require(all(value == [None] for entry, value in zip(expected, result["rows"], strict=True)
                    if entry["onCall"] == "returnNull"), details)


def compare(args, db, path, forms, proc, query, kind, seen):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=query)))
    result, other = [observe(db, form, query) for form in forms]
    require(result == other, (kind, query, result, other))
    state = result["sqlstate"]
    relation = observe(db, forms[0], "SELECT * FROM " + query.split(" FROM ", 1)[1])
    if kind in {"strictPlan", "strictFold"}:
        for form in forms:
            plan = observe(db, form, "EXPLAIN " + query)
            require(plan["sqlstate"] == state == ("42883" if kind == "strictPlan" else "00000"),
                    (kind, query, plan, result))
    futures = [args.pool.submit(assurance, args.binary, form, tier, path)
               for form in forms for tier in ("contract", "checked")]
    docs = [f.result() for f in futures]
    doc = docs[0]
    keys = ("namedCall", "recordCall", "selectedCall", "routineBodyPlanning", "routineBodySkipped")
    details = (kind, query, result, doc)
    if args.baseline:
        require(all(d["status"] == "unsupported" and "namedCall" not in d for d in docs), details)
    else:
        expected = ["valid", "checked"] if state == "00000" else ["invalid", "rejected"]
        require([d["status"] for d in docs] == expected * 2 and all(
            d["externalConditions"] and all(d.get(k) == doc.get(k) for k in (*keys, "diagnostic"))
            for d in docs), details)
        if state != "00000":
            require(doc["diagnostic"]["code"] == "postgresql." + state, details)
        verify(kind, proc, query, result, relation, doc)
    if kind not in seen:
        seen.add(kind)
        for form in forms:
            static = typed(args.binary, form, path)["static"]
            body = static.get("bodyAssurance", static)
            require(all(body.get(k) == doc.get(k) for k in (*keys, "status")), (details, body))
    return [state, result.get("fields"), result.get("rows"), relation["sqlstate"],
            relation.get("fields"), relation.get("rows")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    input_pin = LEGACY_PAIRS if args.baseline else PAIRS
    pairs, results, counts, seen = [], [], Counter(), set()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db, ThreadPoolExecutor(max_workers=4) as pool:
        args.pool = pool
        path = Path(tmp) / "schema.json"
        for i, forms, proc in declarations(args.binary, baseline=args.baseline):
            for kind, query in mixed(i, proc):
                pairs.append([i, *forms, kind, query])
                result = compare(args, db, path, forms, proc, query, kind, seen)
                results.append(result)
                counts[result[0]] += 1
    print("Mixed VALUES", len(pairs), len({p[2] for p in pairs}), dict(sorted(counts.items())),
          digest(encoded(pairs)), digest(encoded(results)))
    require(len(pairs) == 193 == len({(p[2], p[4]) for p in pairs}) and len({p[2] for p in pairs}) == 82 and
            digest(encoded(pairs)) == input_pin, "mixed caller inputs changed")
    require(digest(encoded(results)) == OBSERVATIONS, "native mixed caller results changed")


if __name__ == "__main__":
    main()
