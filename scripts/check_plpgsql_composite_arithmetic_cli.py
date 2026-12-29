#!/usr/bin/env python3
"""Replay mixed-width PL/pgSQL composite invocations against PostgreSQL 16.15."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_composite_transfer_cli import PROGRAMS, native, programs, registration
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


LIMIT = {"smallint": 2**15, "integer": 2**31, "bigint": 2**63}
PIN = "e3d7d6f2d8a078b98e63c13ea54876d09e9cf04fa188a1cae0608021e40e24e8"


def layouts(op):
    if op == "compare":
        for width in ("smallint", "bigint"):
            yield [("f1", width)]
            yield [("commentary", "text"), ("f1", width), ("flag", "boolean")]
        return
    # Check the two physical orders. An unrelated non-null column keeps
    # the transition on the update branch even with both counters null.
    for x, y in product(LIMIT, repeat=2):
        if op == "narrow" and x == "bigint" and y != "smallint":
            continue
        if op == "divide" and x == y == "bigint":
            continue
        fields = [("total", x), ("count", y)]
        if x != "bigint" or y != "bigint":
            yield fields
            yield fields[::-1]
        if op == "accumulate":
            yield [("flag", "boolean"), *fields[::-1], ("commentary", "text")]


def arguments(op, fields):
    types = dict(fields)
    if op == "compare":
        lim = LIMIT[types["f1"]]
        yield [None]
        for val in (None, -lim, -1, 0, 1, lim - 1):
            cells = dict(f1=val, flag=True, commentary="seen")
            yield [[cells[k] for k, _ in fields]]
        return
    a, b = LIMIT[types["total"]], LIMIT[types["count"]]
    if op == "accumulate":
        yield [None, 5]
        cases = [(None, None, 5), (None, None, None), (None, 1, -7), (0, None, 1),
                 (1, 2, None), (0, 0, 0), (1, 2, -5), (None, b - 1, 4),
                 (a - 1, 1, 1), (-a, 0, -1), (-a, -b, 1), (a - 1, b - 1, -1),
                 (None, None, 32768), (1, 0, 2**31 - 1), (0, 0, -2**31)]
    elif op == "divide":
        yield [None]
        cases = [(x, y, None) for x, y in [
            (None, None), (None, 0), (0, None), (1, 0), (0, 0), (7, -3),
            (-7, 3), (-a, -1), (-a, 1), (a - 1, 1), (-a, -b), (a - 1, b - 1)]]
    else:
        yield [None]
        cases = [(x, 1, None) for x in (None, -a, -1, 0, 1, a - 1)]
    for x, y, n in cases:
        cells = dict(total=x, count=y, flag=False, commentary="saved")
        yield [[cells[k] for k, _ in fields]] + ([n] if op == "accumulate" else [])
    if "flag" in types:
        yield [[None] * len(fields), 5]


def snapshot(typ, fields, values, table):
    row = dict(name=typ, schema="public", exposeUnqualified=True,
               columns=[dict(name=n, type=t) for n, t in fields])
    env = dict(tables=[row] if table else [], routineInvocationArguments=values,
               routineInvocationNulls=[v is None for v in values])
    if not table:
        env["plpgsqlCompositeTypes"] = [row]
    return env


def check(args, path, pair, env, want):
    left, right = typed(args.binary, path, pair, env)
    require(left["ast"] == right["ast"] and left["static"] == right["static"], (pair, env))
    for sql in pair:
        for tier, good, bad in [("contract", "valid", "invalid"), ("checked", "checked", "rejected")]:
            body = assurance(args.binary, sql, tier, path)
            creation = body.pop("creationAssurance")
            require(body["stage"] == "plpgsql-body", body)
            desc, = env["tables"] or env["plpgsqlCompositeTypes"]
            if want is None or args.baseline or any(c["type"].startswith("numeric") for c in desc["columns"]):
                require(creation["status"] == "unsupported" and "compositeRegistration" not in creation, creation)
            else:
                registration(creation, env, want["operation"], tier)
            if tier == "contract":
                require(left["static"] == dict(creation, bodyAssurance=body), (env, body, left))
            if want is None or args.baseline:
                require(body["status"] == "unsupported" and "compositeInvocation" not in body,
                        (sql, env, body))
                continue
            require(body.get("compositeInvocation") == want and body["externalConditions"],
                    (sql, env, body, want))
            if want["sqlstate"] == "00000":
                require(body["status"] == good, body)
            else:
                require(body["status"] == bad and
                        body["diagnostic"]["code"] == "postgresql." + want["sqlstate"], body)


def exercise(args, db, path, pairs):
    states = Counter()
    observations = []
    for src, line, *pair in pairs:
        fn, op = PROGRAMS[Path(src).name, line]
        typ = "check_con_tbl" if op == "compare" else "avg_state"
        for fields in layouts(op):
            table = fields[0][0] in ("count", "commentary")
            ddl = "CREATE TABLE " + typ if table else "CREATE TYPE " + typ + " AS"
            values = list(arguments(op, fields))
            runs = []
            for sql in pair:
                with db.transaction(force_rollback=True):
                    db.execute(ddl + " (" + ",".join(n + " " + t for n, t in fields) + ")")
                    db.execute(sql)
                    runs.append([native(db, fn, typ, row) for row in values])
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
    columns = [("total", "smallint"), ("count", "integer")]
    bad = [[], [[1, 2]], [[-32769, 1], 0], [[32768, 1], 0], [[1, 2**31], 0],
           [[True, 1], 0], [["1", 2], 0], [[1, 2], True], [[1, 2], 2**31],
           [[0], 1], [[0, 1, 2], 1], [[1, 2], 1, 2]]
    inputs = [snapshot("avg_state", columns, row, False) for row in bad]
    valid = snapshot("avg_state", columns, [[None, None], 0], False)
    inputs.append(dict(valid, routineInvocationNulls=[True, False]))
    for key, value in [("text", 1), ("boolean", 0)]:
        inputs.append(snapshot("avg_state", columns + [("extra", key)], [[1, 2, value], 3], False))
    for env in inputs:
        check(args, path, pair, env, None)
    return len(inputs)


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
    require(pin == PIN and controls == 15 and sum(states.values()) == 743, (states, controls, pin))
    print(sum(states.values()), "PL/pgSQL composite comparisons", dict(states), "guards", controls)


if __name__ == "__main__":
    main()
