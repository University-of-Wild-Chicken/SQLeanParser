#!/usr/bin/env python3
"""PostgreSQL 16.15 candidate lookup with fixed and polymorphic formals."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_nulls_cli import command, declarations
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import FIXED, assurance, observe

TYPES = [
    "smallint", "integer", "bigint", "numeric", "real", "double precision", "boolean", "text",
    "date", "timestamp", "timestamptz", "uuid", "json", "jsonb", "bytea", "name", "varchar",
    "time", "timetz", "interval", "varbit", "numeric(6,2)", "varchar(9)", "character(4)",
    "int4range", "int8multirange",
]


def vectors(proc):
    """Cover every fixed slot of the reviewed declarations and the ANYENUM candidate."""
    args = proc["args"]
    for i, oid in enumerate(args):
        if oid not in FIXED and oid != 3500:
            continue
        seed = [FIXED.get(a, "integer[]" if a == 2277 else "integer") for a in args]
        for suffix in ("", "[]"):
            for source in TYPES:
                row = seed.copy()
                row[i] = source + suffix
                yield oid, row, seed
                if len(args) > 1:
                    row = row.copy()
                    row[(i+1) % len(args)] = None
                    yield oid, row, seed


def native(conn, forms, proc, row, seed):
    query = command(proc, row, None)
    a, b = (observe(conn, q, query) for q in forms)
    require(a == b, (forms, row, a, b))
    state = a["sqlstate"]
    if state == "42883":
        require("public." + proc["name"] + "(" in a["primary"] and
                a["primary"].endswith(" does not exist"), (query, a))
    elif state == "42804":
        require("could not determine polymorphic type" in a["primary"] and None in row, (query, a))
    else:
        require(state == "00000" and all(observe(conn, q, command(proc, seed, None)) == a
                                        for q in forms), (query, seed, a))
    return state


def check(binary, path, text, oid, row, seed, state):
    a = assurance(binary, text, "contract", path)
    b = assurance(binary, text, "checked", path)
    key = "polymorphicNulls" if None in row else "polymorphicBinding"
    report = a.get(key)
    require(report == b.get(key), (text, row, a, b))
    if state == "00000":
        require((a["status"], b["status"]) == ("valid", "checked"), (text, row, a, b))
        if None in row:
            require(report == dict(stage="argument-resolution", sqlstate="00000", resolvedTypes=seed),
                    (text, row, seed, report))
    else:
        require((a["status"], b["status"]) == ("invalid", "rejected")
                and a["diagnostic"] == b["diagnostic"]
                and a["diagnostic"]["code"] == "postgresql." + state, (text, row, state, a, b))
        if state == "42804":
            require(report == dict(stage="argument-resolution", sqlstate=state, family="simple"),
                    (text, row, report))
        elif oid != 3500 or report:
            require(report == dict(stage="candidate-lookup", sqlstate=state,
                                   family="shape" if oid == 3500 else "fixed"), (text, row, report))
    return a


def array_bounds(binary, conn, path, proc, forms):
    # Resolution discards the declared size only after the parser accepts it.
    for element in ("varchar", None):
        for suffix, expected in (("[2147483647]", "00000"), (" ARRAY[2147483647]", "00000"),
                                 ("[2147483648]", "42601"), (" ARRAY[2147483648]", "42601"),
                                 ("[][2147483648]", "42601")):
            row = [element, "varchar(9)" + suffix]
            path.write_text(json.dumps(dict(tables=[], routineInvocationTypes=row)))
            for text in forms:
                result = observe(conn, text, command(proc, row, None))
                require(result["sqlstate"] == expected, (row, result))
                if expected == "00000":
                    check(binary, path, text, None, row, ["varchar", "varchar[]"], "00000")
                else:
                    for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                        a = assurance(binary, text, tier, path)
                        require(a["status"] == status and a["diagnostic"]["code"] ==
                                "environment.routineInvocationTypes", (row, a))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    counts = Counter()
    bounds_checked = 0
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as conn:
        path = Path(tmp) / "schema.json"
        for _, proc, forms in declarations(args.binary):
            if proc["name"] == "formarray" and proc["args"] == [2283, 2277]:
                array_bounds(args.binary, conn, path, proc, forms)
                bounds_checked += 1
            for oid, row, seed in vectors(proc):
                state = native(conn, forms, proc, row, seed)
                path.write_text(json.dumps(dict(tables=[], routineInvocationTypes=row)))
                a, b = [check(args.binary, path, q, oid, row, seed, state) for q in forms]
                require(a == b, (forms, row, a, b))
                counts[None in row, state] += 1
    require(bounds_checked == 1, bounds_checked)
    require(counts == {(False, "42883"): 683, (False, "00000"): 45, (True, "42883"): 631,
                       (True, "42804"): 41, (True, "00000"): 4}, counts)
    print("Fixed positions and ANYENUM lookup in both spellings", sum(counts.values()), dict(counts))


if __name__ == "__main__":
    main()
