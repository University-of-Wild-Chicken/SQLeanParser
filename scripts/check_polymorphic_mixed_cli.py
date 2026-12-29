#!/usr/bin/env python3
"""Check heterogeneous actual types in the pinned SQL and PL/pgSQL declarations."""
import argparse
from collections import Counter
from itertools import permutations
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_nulls_cli import command, declarations
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import (
    COMMON, FIXED, RANGES, SIMPLE, assurance, observe,
)

SHAPES = SIMPLE | COMMON | {5079: "nonarray"}
PAIRS = [("integer", "bigint"), ("smallint", "numeric"), ("date", "timestamp"),
         ("integer", "text"), ("boolean", "integer"), ("json", "date")]


def actual(oid, element):
    if oid in FIXED:
        return FIXED[oid]
    shape = SHAPES[oid]
    if shape in ("range", "multirange"):
        return RANGES[element] + shape if element in RANGES else None
    return element + ("[]" if shape == "array" else "")


def vectors(proc):
    args = proc["args"]
    if 3500 in args or (proc["result"] == 2249 and not proc.get("parameterLayout")):
        return  # anyenum and caller-described record require separate contexts
    base = [actual(oid, "integer") for oid in args]
    if not proc.get("parameterLayout", {}).get("variadic"):
        for i, oid in enumerate(args):
            wrong = {"array": "integer", "range": "integer", "multirange": "integer",
                     "nonarray": "integer[]"}.get(SHAPES.get(oid))
            if wrong:
                row = base.copy()
                row[i] = wrong
                yield "shape", row
                if len(args) > 1:
                    yield "shape", [wrong if j == i else None for j in range(len(args))]
    for family, oids in (("simple", SIMPLE), ("compatible", COMMON)):
        slots = [i for i, oid in enumerate(args) if oid in oids]
        for i, j in permutations(slots, 2):
            for a, b in PAIRS:
                row = base.copy()
                row[i], row[j] = actual(args[i], a), actual(args[j], b)
                if None in row:  # no such built-in range
                    continue
                yield family, row
                for k in range(len(args)):
                    if k not in (i, j):
                        missing = row.copy()
                        missing[k] = None
                        yield family, missing


def resolved_types(proc, row):
    # Successful mixed NULL cases have one of three wider common elements.
    # The other, independent family keeps its integer seed.
    options = [wide for _, wide in PAIRS[:3] if any(
        oid in COMMON and actual(oid, wide) == t for oid, t in zip(proc["args"], row))]
    require(len(options) == 1, (proc, row, options))
    return [actual(oid, options[0] if oid in COMMON else "integer") for oid in proc["args"]]


def replay(conn, forms, proc, row):
    sql = command(proc, row, None)
    pair = [observe(conn, text, sql) for text in forms]
    require(pair[0] == pair[1], (forms, sql, pair))
    state = pair[0]["sqlstate"]
    if state == "42883":
        if (proc["name"], row) in [
                ("anycompatiblearray_anycompatiblerange_func", ["date[]", "tsrange"]),
                ("anycompatiblearray_anycompatiblemultirange_func", ["date[]", "tsmultirange"])
        ]:
            # Two existing SQL-body controls fail after successful widening.
            require(pair[0]["primary"] == "operator does not exist: timestamp without time zone + timestamp without time zone", pair)
            return state
        require(pair[0]["primary"].endswith(" does not exist") and
                "public." + proc["name"] + "(" in pair[0]["primary"], (sql, pair[0]))
    elif state == "42804":
        require("could not determine polymorphic type" in pair[0]["primary"], (sql, pair[0]))
    else:
        require(state == "00000", (sql, pair[0]))
        if None in row:
            explicit = command(proc, resolved_types(proc, row), None)
            for text in forms:
                require(observe(conn, text, explicit) == pair[0], (sql, explicit, pair[0]))
    return state


def verify(binary, path, text, proc, family, row, state):
    contract = assurance(binary, text, "contract", path)
    checked = assurance(binary, text, "checked", path)
    expected = ("valid", "checked") if state == "00000" else ("invalid", "rejected")
    require((contract["status"], checked["status"]) == expected, (text, row, state, contract, checked))
    key = "polymorphicNulls" if None in row else "polymorphicBinding"
    report = contract.get(key)
    require(report == checked.get(key), (text, row, contract, checked))
    if state != "00000":
        require(contract["diagnostic"] == checked["diagnostic"] and
                contract["diagnostic"]["code"] == "postgresql." + state, (text, row, contract))
        if report or None in row:
            stage = "candidate-lookup" if state == "42883" else "argument-resolution"
            require(report == dict(stage=stage, sqlstate=state, family=family), (text, row, report, state))
    elif None in row:
        require(report == dict(stage="argument-resolution", sqlstate=state,
                               resolvedTypes=resolved_types(proc, row)), (text, row, report))
    return contract


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    counts = Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as conn:
        path = Path(tmp) / "schema.json"
        for language, proc, forms in declarations(args.binary):
            seen = set()
            for family, row in vectors(proc):
                if tuple(row) in seen:
                    continue
                seen.add(tuple(row))
                state = replay(conn, forms, proc, row)
                path.write_text(json.dumps(dict(tables=[], routineInvocationTypes=row)))
                pair = [verify(args.binary, path, text, proc, family, row, state) for text in forms]
                require(pair[0] == pair[1], (forms, row, pair))
                kind = ("unknown" if None in row else
                        "conflict" if "polymorphicBinding" in pair[0] else "control")
                counts[language, kind, state] += 1
    require(counts == {
        ("sql", "control", "00000"): 82, ("sql", "control", "42883"): 94,
        ("sql", "conflict", "42883"): 322, ("sql", "unknown", "00000"): 36,
        ("sql", "unknown", "42804"): 12, ("sql", "unknown", "42883"): 201,
        ("plpgsql", "control", "00000"): 18, ("plpgsql", "control", "42883"): 17,
        ("plpgsql", "conflict", "42883"): 67, ("plpgsql", "unknown", "00000"): 18,
        ("plpgsql", "unknown", "42804"): 6, ("plpgsql", "unknown", "42883"): 71,
    }, counts)
    print("Mixed polymorphic actuals in both spellings", sum(counts.values()), dict(counts))


if __name__ == "__main__":
    main()
