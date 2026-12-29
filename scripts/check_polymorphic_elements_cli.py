#!/usr/bin/env python3
"""Infer unknown argument types when the element can itself be a range."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_nulls_cli import command, declarations
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import COMMON, FIXED, SIMPLE, assurance, observe

SHAPES = SIMPLE | COMMON
ELEMENTS = ["int4range", "int4multirange", "varchar", "time", "interval"]


def vectors(proc):
    args = proc["args"]
    if len(args) < 2 or any(oid not in SHAPES and oid not in FIXED for oid in args):
        return
    for elem in ELEMENTS:
        seed = []
        for oid in args:
            if oid in FIXED:
                seed.append(FIXED[oid])
            elif SHAPES[oid] in ("range", "multirange"):
                seed.append("int4" + SHAPES[oid])
            else:
                seed.append(elem + ("[]" if SHAPES[oid] == "array" else ""))
        for i in range(len(args)):
            row = seed.copy()
            row[i] = None
            if elem in row or elem + "[]" in row:
                yield row


def resolved(proc, row):
    """A surviving family has a unique known element or defaults to text."""
    args = proc["args"]
    result = [FIXED.get(oid) for oid in args]
    for family in (SIMPLE, COMMON):
        slots = [j for j, oid in enumerate(args) if oid in family]
        if not slots:
            continue
        elements = set()
        for j in slots:
            if row[j] is None:
                continue
            shape = family[args[j]]
            if shape == "array":
                elements.add(row[j].removesuffix("[]"))
            elif shape in ("range", "multirange"):
                elements.add("integer")
            else:
                elements.add(row[j])
        require(len(elements) == 1 or (not elements and family is COMMON), (args, row, elements))
        elem = next(iter(elements), "text")
        for j in slots:
            shape = family[args[j]]
            if shape in ("range", "multirange"):
                require(elem == "integer", (args, row, elem))
                result[j] = "int4" + shape
            else:
                result[j] = elem + ("[]" if shape == "array" else "")
    return result


def expected(conn, forms, proc, row):
    sql = command(proc, row, None)
    a, b = [observe(conn, q, sql) for q in forms]
    require(a == b, (sql, a, b))
    state = a["sqlstate"]
    message = a.get("primary", "")
    if state == "42804":
        require(message.startswith("could not determine polymorphic type"), (sql, message))
        return state, "argument-resolution", None
    if state == "42883" and message.startswith("function public."):
        require(proc["name"] + "(" in message, (sql, message))
        return state, "candidate-lookup", None
    if state == "42883":
        require(message.startswith("function min("), (sql, message))
    elif state == "42P13":
        require(message.startswith("return type mismatch"), (sql, message))
    else:
        require(state == "00000", (sql, a))
    types = resolved(proc, row)
    explicit = command(proc, types, None)
    require(all(observe(conn, q, explicit) == a for q in forms), (sql, explicit, a))
    return state, "argument-resolution", types


def compare(binary, path, forms, row, expectation):
    state, stage, types = expectation
    path.write_text(json.dumps(dict(tables=[], routineInvocationTypes=row)))
    reports = []
    for q in forms:
        a = assurance(binary, q, "contract", path)
        b = assurance(binary, q, "checked", path)
        report = a.get("polymorphicNulls")
        require(report and report == b.get("polymorphicNulls") and report["stage"] == stage
                and report.get("resolvedTypes") == types
                and report["sqlstate"] == ("00000" if types else state), (q, row, expectation, a, b))
        if state == "00000":
            require((a["status"], b["status"]) == ("valid", "checked"), (q, row, a, b))
        else:
            require((a["status"], b["status"]) == ("invalid", "rejected")
                    and a["diagnostic"] == b["diagnostic"] and a["diagnostic"]["code"] == "postgresql." + state,
                    (q, row, a, b))
        for key in ("routineBodySkipped", "strictOnNullInput", "nonNullBodyDiagnostic"):
            require(a.get(key) == b.get(key), (key, q, row))
        reports.append(a)
    require(reports[0] == reports[1], (row, reports))
    return reports[0]


def strict_controls(conn, binary, path, forms):
    """Compare NULL with an evaluated non-NULL argument in a STRICT addition."""
    values = {"text": "'x'", "varchar": "'x'", "time": "'01:00'", "date": "'2025-01-01'",
              "timestamp": "'2025-01-01'", "timestamptz": "'2025-01-01 00:00+00'",
              "boolean": "true", "uuid": "'00000000-0000-0000-0000-000000000000'",
              "json": "'1'", "jsonb": "'1'"}
    for name, value in values.items():
        args = [value + "::" + name] * 3
        state = "42725" if name == "time" else "42883"
        query = "SELECT public.sum3(" + ", ".join(args) + ")"
        path.write_text(json.dumps(dict(tables=[], routineInvocationTypes=[name]*3)))
        for q in forms:
            require(observe(conn, q, query)["sqlstate"] == state, query)
            for level in ("contract", "checked"):
                body = assurance(binary, q, level, path)
                require(body["diagnostic"]["code"] == "postgresql." + state
                        and "routineBodySkipped" not in body, (query, body))
        for i in range(3):
            actual = args.copy()
            actual[i] = "NULL"
            query = "SELECT public.sum3(" + ", ".join(actual) + ")"
            for q in forms:
                result = observe(conn, q, query)
                require(result["sqlstate"] == "00000" and result["rows"] == [[None]], (query, result))
            row = [name] * 3
            row[i] = None
            call = compare(binary, path, forms, row, ("00000", "argument-resolution", [name] * 3))
            require(call["routineBodySkipped"] and call["strictOnNullInput"]
                    and call["nonNullBodyDiagnostic"]["code"] == "postgresql." + state, call)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    counts = Counter()
    strict = 0
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as conn:
        path = Path(tmp) / "types.json"
        for language, proc, forms in declarations(args.binary):
            if proc["name"] == "sum3":
                strict_controls(conn, args.binary, path, forms)
                strict += 1
            for row in vectors(proc):
                judgment = expected(conn, forms, proc, row)
                compare(args.binary, path, forms, row, judgment)
                counts[language, judgment[0]] += 1
    require(strict == 1 and counts == {("sql", "00000"): 292, ("sql", "42804"): 65,
            ("sql", "42883"): 32, ("sql", "42P13"): 8, ("plpgsql", "00000"): 56,
            ("plpgsql", "42804"): 10, ("plpgsql", "42883"): 10}, (strict, counts))
    print("Checked polymorphic elements on both spellings", sum(counts.values()), dict(counts),
          "plus 40 strict expression controls")


if __name__ == "__main__":
    main()
