#!/usr/bin/env python3
"""Differential checks of exact NUMERIC composite fields in pinned PL/pgSQL bodies."""
import argparse
from collections import Counter
from decimal import Decimal
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_composite_arithmetic_cli import check, snapshot
from check_plpgsql_composite_transfer_cli import PROGRAMS, native, programs
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require


PIN = "4204e5e27b0c4f783f0c594d7ed49ff89a92b893450fc115414afd3d7ae4c257"


def cases(op):
    num = "numeric"
    fixed = "numeric(4,2)"
    if op == "compare":
        for table, fields in [(False, [("f1", num)]), (True, [("flag", "boolean"), ("f1", fixed)])]:
            yield fields, table, [[None]] + [[[False, x] if table else [x]]
                                             for x in (None, -99.99, -0.01, 0, 0.01, 99.99)]
        yield [("f1", "numeric(2,4)")], False, [[[x]] for x in (-0.0099, 0.0001, 0.0099)]
    if op == "narrow":
        values = [None, 0, -0.49, -0.5, 0.5, 0.499, 1.5, -1.5, -2147483648.49, -2147483648.5,
                  2147483647.49, 2147483647.5, 10**32, -(10**32)]
        yield [("total", num)], False, [[None]] + [[[x]] for x in values]
        yield [("count", "integer"), ("total", fixed)], True, [[[1, x]] for x in (None, 0, -0.49, -0.5, 0.49, 0.5, 1.5, -1.5)]
        yield [("total", "numeric(10)")], False, [[[x]] for x in (-2147483649, -2147483648,
                                                                   2147483647, 2147483648)]
    if op == "divide":
        # Ratios just below a half exercise division
        # to a selected decimal scale, followed by a separate int4 cast.
        ratios = [(None, None), (None, 0), (1, None), (0, 0), (1, 0), (0, -1),
                  (7, -3), (7, -2), (-7, -2), (-7, 2), (0.3, 0.2), (1.49, 1),
                  (5, 11), (1, 3), (-2, 3), (10001, 20000), (9999, 20000),
                  (10**24 - 1, 2 * 10**24), (10**24 - 1, -2 * 10**24),
                  (10**18 - 1, 2 * 10**18), (4294967295, 2), (-4294967295, 2),
                  (-4294967297, 2), (10**32, 7), (7, 10**32), (1e-28, 1e-30),
                  (1e-27, -2e-27), (0.01, 2e-12), (3, 0.0004), (0.0002, -1e-8),
                  (9999, 10000), (10000, 9999), (-10000, 10001)]
        yield [("total", num), ("count", num)], False, [[None]] + [[[x, y]] for x, y in ratios]
        for left, right in [("smallint", fixed), (fixed, "bigint")]:
            yield [("count", right), ("total", left)], True, [
                [[y, x]] for x, y in ratios[:10] + [(7, 3), (-1, -2), (1, -3)]]
        # Both operators are integer even when a third field is decimal.
        yield [("total", "smallint"), ("count", "smallint"), ("other", num)], False, [
            [[7, 2, 0.5]], [[-7, 2, 0.5]], [[-32768, -1, 0.5]], [[None, 0, 0.5]]]
    if op == "accumulate":
        rows = [[None, None], [None, 7], [[None, None], 0], [[None, 2], 7], [[0, None], -2],
                [[1.25, 2.5], None], [[1.25, 2.5], -2], [[-0.25, 0], 2147483647],
                [[0.001, None], -2147483648], [[10**21, -1], 1]]
        yield [("total", num), ("count", num)], False, rows
        yield [("count", fixed), ("total", fixed)], True, [
            [None, 100], [None, -99], [[99.01, 0], 1], [[98.99, 0], 1], [[1, -99.01], -1],
            [[1, -98.99], -1], [[99.99, 99.99], None], [[1.5, 99.5], -1]]
        yield [("total", "numeric(2,4)"), ("count", "integer")], False, [
            [None, 1], [None, 0], [[0.0099, 1], 0], [[0.0099, 1], -1]]
        yield [("total", fixed), ("count", "smallint"), ("note", "text")], False, [
            [[None, None, "keep"], 1], [[None, None, None], 1],
            [[-0.5, 32767, "keep"], 1], [[0.5, -32768, "kept"], 1]]
        yield [("count", num), ("total", "smallint")], True, [
            [[0.5, 32767], 1], [[0.5, -32768], -1], [None, 32768], [[1.25, -2], 7]]


def as_exact(args):
    row, *rest = args
    if row is None:
        return args
    return [[Decimal(str(v)) if isinstance(v, float) else v for v in row], *rest]


def exercise(args, db, path, pairs):
    states = Counter()
    observations = []
    for src, line, *pair in pairs:
        fn, op = PROGRAMS[Path(src).name, line]
        typ = "check_con_tbl" if op == "compare" else "avg_state"
        for fields, table, values in cases(op):
            ddl = "CREATE TABLE " + typ if table else "CREATE TYPE " + typ + " AS"
            runs = []
            for sql in pair:
                with db.transaction(force_rollback=True):
                    db.execute(ddl + " (" + ",".join(n + " " + t for n, t in fields) + ")")
                    db.execute(sql)
                    runs.append([native(db, fn, typ, as_exact(row)) for row in values])
            require(runs[0] == runs[1], (pair, fields, runs))
            for row, result in zip(values, runs[0], strict=True):
                want = dict(type=typ, operation=op, columns=list(dict(fields)), **result)
                env = snapshot(typ, fields, row, table)
                check(args, path, pair, env, want)
                observations.append([src, line, pair, env, want])
                states[op, result["sqlstate"]] += 1
    return states, digest(encoded(observations))


def guards(args, path, pairs):
    pair = next(p[2:] for p in pairs if p[1] == 1010)
    fields = [("total", "numeric(4,2)"), ("count", "numeric")]
    bad = [[[0.499, 1], 0], [[100, 0], 1], [[-100, 0], 1], [[1, True], 2],
           [["NaN", 1], 2], [[0, "0"], 2], [[None], 2], [[1, 2], 1.25],
           [[1, 10**40], 0], [[1, 1e-39], 0]]
    envs = [snapshot("avg_state", fields, row, False) for row in bad]
    good = snapshot("avg_state", fields, [[1, 0], 0], False)
    envs.append(dict(good, routineInvocationNulls=[True, False]))
    for env in envs:
        check(args, path, pair, env, None)
    return len(envs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true", help="Require every counted call to be deferred")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(root) / "schema.json"
        pairs = programs(args.binary)
        states, pin = exercise(args, db, path, pairs)
        controls = guards(args, path, pairs)
    require(pin == PIN and controls == 11 and sum(states.values()) == 138, (states, controls, pin))
    print("PL/pgSQL composite numeric", sum(states.values()), dict(states), "guards", controls, pin)


if __name__ == "__main__":
    main()
