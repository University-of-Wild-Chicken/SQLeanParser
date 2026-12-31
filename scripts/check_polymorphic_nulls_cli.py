#!/usr/bin/env python3
"""Test each nonempty subset of untyped NULLs in the SQL and PL/pgSQL family declarations."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_plpgsql_polymorphic_entry_cli import programs
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_source_calls import digest, encoded, population
from check_postgresql_grammar_cli import require
from check_postgresql_cli import sql_identifier
from check_sql_polymorphic_families_cli import (
    COMMON, SIMPLE, REVIEWED, assurance, canonical_pin, definition, observe, vectors,
)


def declarations(binary, *, baseline=False):
    rows = population(json.loads(BASE.read_bytes()), "sql")
    require(digest(encoded([[r["sqlSha256"], r["canonicalSha256"]] for r in rows])) == REVIEWED,
            "unexpected upstream inputs")
    for row in rows:
        sql = definition(row)
        item = typed(binary, sql)
        canonical = item["canonical"]
        require(digest(canonical.encode()) == canonical_pin(row, baseline=baseline), "unreviewed rendering")
        printed = typed(binary, canonical)
        require(item["ast"] == printed["ast"] and printed["canonical"] == canonical, "changed typed tree")
        proc = item["static"]["outputRoutine"]
        other = printed["static"]["outputRoutine"]
        require({**proc, "source": other["source"]} == other and proc["schema"] == "public", proc)
        yield "sql", proc, (sql, canonical)
    for line, forms in programs().items():
        a, b = (typed(binary, text) for text in forms)
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == forms[1] + ";", line)
        proc = a["static"]["outputRoutine"]
        other = b["static"]["outputRoutine"]
        require({**proc, "source": other["source"]} == other and proc["schema"] == "public", proc)
        yield "plpgsql", proc, forms


def command(proc, types, expected):
    name = ".".join(sql_identifier(proc[k]) for k in ("schema", "name"))
    args = ["NULL" if t is None else "NULL::" + t for t in types]
    layout = proc.get("parameterLayout", {})
    if layout.get("variadic"):
        require(layout["modes"][-1] == "v", layout)
        args[-1] = "VARIADIC " + args[-1]
    if proc["kind"] == "p":
        inputs = iter(args)
        all_args = ["NULL" if mode == "o" else next(inputs)
                    for mode in layout.get("modes", ["i"] * len(args))]
        require(next(inputs, None) is None, proc)
        return f"CALL {name}({', '.join(all_args)})"
    suffix = ""
    if expected:
        columns = [sql_identifier(c["name"]) + " " + c["type"] for c in expected]
        suffix = " AS tab(" + ", ".join(columns) + ")"
    return f"SELECT * FROM {name}({', '.join(args)}){suffix}"


def inferred(proc, actual, seed):
    # All known polymorphic positions use the first integer vector here.
    # This oracle uses the observed pg_proc OIDs, independent of body ASTs.
    result = seed.copy()
    for common, family in [(False, SIMPLE), (True, COMMON)]:
        slots = [i for i, oid in enumerate(proc["args"]) if oid in family]
        if not slots:
            continue
        links = [i for i in slots if family[proc["args"][i]] in ("range", "multirange")]
        known = {i for i in slots if actual[i]}
        if (links and known.isdisjoint(links)) or (not common and not known):
            return dict(stage="argument-resolution", sqlstate="42804", family="compatible" if common else "simple")
        if not known:
            for i in slots:
                result[i] = "text[]" if family[proc["args"][i]] == "array" else "text"
    return dict(stage="argument-resolution", sqlstate="00000", resolvedTypes=result)


def scenarios(proc):
    if proc["args"] == [3500]:  # anyenum fails candidate lookup without an enum OID
        yield dict(tables=[], routineInvocationTypes=[None]), dict(
            stage="candidate-lookup", sqlstate="42883", family="enum")
        return
    vector = vectors(proc, False)[0]
    seed = vector["types"]
    for mask in range(1, 1 << len(seed)):
        types = [None if mask & (1 << i) else t for i, t in enumerate(seed)]
        schema = dict(tables=[], routineInvocationTypes=types)
        if vector["expectedRecord"]:
            schema["plpgsqlExpectedRecord"] = vector["expectedRecord"]
        yield schema, inferred(proc, types, seed)


def replay(conn, proc, forms, schema, prediction):
    record = schema.get("plpgsqlExpectedRecord")
    sql = command(proc, schema["routineInvocationTypes"], record)
    pair = [observe(conn, text, sql) for text in forms]
    require(pair[0] == pair[1] and pair[0]["sqlstate"] == prediction["sqlstate"], (sql, pair, prediction))
    if "resolvedTypes" in prediction:
        resolved = command(proc, prediction["resolvedTypes"], record)
        for text in forms:
            require(observe(conn, text, resolved) == pair[0], (sql, resolved, pair[0]))
    else:
        if prediction["sqlstate"] == "42883":
            require("(unknown) does not exist" in pair[0]["primary"], pair)
        else:
            require("could not determine polymorphic type" in pair[0]["primary"], pair)
    return pair[0]


def verify(binary, path, text, schema, prediction, language):
    path.write_text(json.dumps(schema))
    script = typed(binary, text, path)["static"]
    if language == "plpgsql":
        creation = dict(script)
        script = creation.pop("bodyAssurance")
        require(creation["status"] == "unsupported" and script["stage"] == "plpgsql-body", creation)
    for level in ("contract", "checked"):
        doc = assurance(binary, text, level, path)
        if language == "plpgsql":
            registered = doc.pop("creationAssurance")
            require(registered["status"] == "unsupported", registered)
            if level == "contract":
                require(registered == creation, registered)
        require(doc["polymorphicNulls"] == prediction, (text, schema, doc, prediction))
        if level == "contract":
            require(script == doc, (text, script, doc))
        if prediction["sqlstate"] != "00000":
            require(doc["status"] == ("invalid" if level == "contract" else "rejected") and
                    doc["diagnostic"]["code"] == "postgresql." + prediction["sqlstate"] and doc["externalConditions"], doc)
        else:
            require(doc["status"] == ("valid" if level == "contract" else "checked"), (text, schema, doc))
    if "resolvedTypes" in prediction:
        path.write_text(json.dumps(dict(schema, routineInvocationTypes=prediction["resolvedTypes"])))
        known = assurance(binary, text, "contract", path)
        if language == "plpgsql":
            require(known.pop("creationAssurance") == creation, known)
        require(script == dict(known, polymorphicNulls=prediction), (text, script, known))
    return script


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    counts = Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as conn:
        path = Path(tmp) / "schema.json"
        for language, proc, forms in declarations(args.binary):
            counts[language] += 1
            for schema, prediction in scenarios(proc):
                native = replay(conn, proc, forms, schema, prediction)
                results = [verify(args.binary, path, text, schema, prediction, language) for text in forms]
                require(results[0] == results[1], (forms, results))
                counts[language + "/" + native["sqlstate"]] += 1
    require(counts == {"sql": 90, "sql/00000": 112, "sql/42804": 116, "plpgsql": 18,
                       "plpgsql/00000": 25, "plpgsql/42804": 24, "plpgsql/42883": 1}, counts)
    print("Polymorphic NULL subsets in both spellings", dict(counts))


if __name__ == "__main__":
    main()
