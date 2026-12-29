#!/usr/bin/env python3
"""Check cached nextval inside the original rangefuncs.sql row generator."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_row_entry_cli import sources
from check_plpgsql_row_sequence_cli import MAX, MIN, SEQ, TARGET, image, reset
from check_plpgsql_stream_transfer_cli import check, descriptor, environment, invoke
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require


# type, min, max, increment, initial physical value, is_called, cache
SETTINGS = (
    ("smallint", -5, 6, 2, -4, False, 3),
    ("smallint", -5, 6, -2, 6, True, 9),
    ("integer", -100, 100, -25, 51, False, 2),
    ("integer", -1, 4, 6, 1, False, 7),
    ("integer", 1, 10000, 1, 13, True, 32),
    ("bigint", MIN, MAX, 1, MAX-2, False, 4),
    ("bigint", MIN, MAX, -1, MIN+3, True, 2),
    ("bigint", MIN, MAX, MAX, 0, False, 5),
    ("bigint", MIN, MAX, MIN, 0, False, 3),
)
ARGS = ((-2, 6), (3, 2), (0, 0), (None, 1), (2, None), (2**31 - 2, 2**31 - 1))
INPUTS = "ffd3daff149d48f050c5d20c01651c688ba1b6b382dc774f5f03260c24b0cde4"
RESULTS = "b8234de2c57126a900aca47f178ff06111aed1a0cc0d0979ed272156430c3c85"
EXPECTED = {"00000": 159, "22004": 144, "2200H": 24, "42804": 105}


def next_value(db):
    return db.execute("SELECT nextval('rngfunc_rescan_seq2')").fetchone()[0]


def tail(params, returned):
    if returned is None:
        return []
    inc, last = params["increment"], params["last"]
    pending = list(range(returned + inc, last + inc, inc))
    require(len(pending) < params["cache"] and returned + inc * len(pending) == last,
            (params, returned, pending))
    return pending


def drain(db, params, pending):
    # The backend does not expose its reserved suffix. Read each reserved
    # value and verify that the physical high-water mark stays unchanged.
    actual = [next_value(db) for _ in pending]
    require(actual == pending and image(db) == params, (params, pending, actual))


def initialize(db, start, warm):
    reset(db, start)
    prev = next_value(db) if warm else None
    params = image(db)
    return params, tail(params, prev)


def observe(db, form, values, start, warm):
    with db.transaction(force_rollback=True):
        db.execute(form)
        params, pending = initialize(db, start, warm)
        drain(db, params, pending)
        require(initialize(db, start, warm) == (params, pending), params)
        result = invoke(db, "SELECT * FROM rngfunc_mat(%s::integer,%s::integer)", values)
        after = image(db)
        # Independently replay successful evaluations, including the value
        # consumed before the receiver rejected a return tuple.
        initialize(db, start, warm)
        consumed = []
        attempts = 0 if None in values else max(values[1] - values[0] + 1, 0)
        if result["sqlstate"] == "42804":
            attempts = 1
        for _ in range(attempts):
            try:
                with db.transaction():
                    consumed.append(next_value(db))
            except psycopg.Error as exc:
                require(exc.sqlstate == result["sqlstate"] == "2200H", (values, params, result, exc))
                break
        require(after == image(db), (params, values, result, after))
        remaining = tail(after, consumed[-1]) if consumed else pending
        # Drain the actual post-call backend, even after an error.
        initialize(db, start, warm)
        again = invoke(db, "SELECT * FROM rngfunc_mat(%s::integer,%s::integer)", values)
        require(result == again and image(db) == after, (params, values, result, again))
        drain(db, after, remaining)
        result["sequenceEffect"] = dict(nextval=consumed, last=after["last"], called=after["called"],
                                        backendCache=remaining)
        return dict(sequence=SEQ, params=params, backendCache=pending), result


def cases(db, pair):
    for layout in (("integer", "bigint"), ("integer", "integer")):
        with db.transaction(force_rollback=True):
            desc = descriptor(db, TARGET, layout)
            for typ, lo, hi, inc, last, called, cache in SETTINGS:
                for cycle in (False, True):
                    with db.transaction(force_rollback=True):
                        db.execute(f"""CREATE SEQUENCE {SEQ} AS {typ} INCREMENT {inc} MINVALUE {lo}
                            MAXVALUE {hi} START {last} CACHE {cache} {'CYCLE' if cycle else 'NO CYCLE'}""")
                        start = dict(last=last, called=called)
                        for warm in (False, True):
                            for args in ARGS:
                                left, right = [observe(db, q, args, start, warm) for q in pair]
                                require(left == right, (layout, start, args, left, right))
                                src, result = left
                                yield environment(desc, args, src), dict(
                                    type=TARGET, columns=["c0", "c1"], operation="sequence", **result)


def controls(env):
    # Entry after reserving -4,-2,0. The caller already consumed -4.
    src = env["plpgsqlRowSource"]
    require(src["backendCache"] == [-2, 0], src)
    for pending in (None, [-2], [0, -2], [-4, -2, 0], [1, 0], ["-2", 0]):
        yield dict(env, plpgsqlRowSource=dict(src, backendCache=pending))
    # A two-value reservation ending at -2 cannot be a full three-value
    # block and has no upper-limit reason to stop there.
    yield dict(env, plpgsqlRowSource=dict(src, params=dict(src["params"], last=-2), backendCache=[-2]))
    yield dict(env, plpgsqlRowSource=dict(src, params=dict(src["params"], last=-4), backendCache=[-4]))
    absent = deepcopy(env)
    del absent["plpgsqlRowSource"]["backendCache"]
    yield absent
    for edit in (dict(called=False), dict(cache=257), dict(cache=1), dict(last=2), dict(min=-1)):
        yield dict(env, plpgsqlRowSource=dict(src, params=dict(src["params"], **edit)))
    for edit in (dict(sequence="another"), dict(nextval=[]), dict(extra=1)):
        yield dict(env, plpgsqlRowSource=dict(src, **edit))
    yield dict(env, routineInvocationNulls=[True, False])
    yield dict(env, routineInvocationArguments=[0, 4096])
    yield dict(env, routineInvocationArguments=[2**31, 1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    pair = sources(args.binary)[("rangefuncs.sql", 237)]
    counts, inputs, outputs, guards = Counter(), [], [], []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "rows.json"
        for env, expected in cases(db, pair):
            if not guards and env["plpgsqlRowSource"]["backendCache"]:
                guards = list(controls(env))
                for control in guards:
                    check(args, path, pair, control)
            check(args, path, pair, env, expected)
            inputs.append(env)
            outputs.append(expected)
            counts[expected["sqlstate"]] += 1
    source_hash = digest(encoded((pair, inputs, guards)))
    result_hash = digest(encoded(outputs))
    print("PL/pgSQL sequence cache", len(inputs), dict(sorted(counts.items())), len(guards), "guards",
          source_hash, result_hash)
    require(len(set(map(encoded, inputs + guards))) == len(inputs) + len(guards) and source_hash == INPUTS,
            "changed input")
    require(counts == EXPECTED and result_hash == RESULTS, "changed outcomes")


if __name__ == "__main__":
    main()
