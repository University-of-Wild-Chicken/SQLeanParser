#!/usr/bin/env python3
"""Compare PL/pgSQL row loops and nontransactional CACHE 1 sequence effects."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_row_calls_cli import descriptor
from check_plpgsql_row_coercion_cli import check
from check_plpgsql_row_entry_cli import sources
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


SEQ = "rngfunc_rescan_seq2"
TARGET = "rngfunc_rescan_t"
MIN, MAX = -(2**63), 2**63 - 1
CONFIGS = [
    ("smallint", -3, 3, 2, -2),
    ("smallint", -3, 3, -2, 2),
    ("integer", -1, 4, 6, 1),
    ("integer", -100, 100, -25, 51),
    ("bigint", MIN, MAX, 1, MAX-2),
    ("bigint", MIN, MAX, -1, MIN+2),
    ("bigint", MIN, MAX, MAX, 0),
    ("bigint", MIN, MAX, MIN, 0),
]
ARGS = [(-2, 4), (3, 2), (0, 0), (None, 1), (2, None), (2**31 - 2, 2**31 - 1)]


def image(db):
    (params,) = db.execute("""SELECT json_build_object('type',seqtypid::regtype::text,
        'increment',seqincrement, 'min',seqmin, 'max',seqmax, 'start',seqstart,
        'last',last_value,'called',is_called,'cache',seqcache,'cycle',seqcycle)
        FROM pg_sequence, rngfunc_rescan_seq2 WHERE seqrelid='rngfunc_rescan_seq2'::regclass""").fetchone()
    return params


def call(db, args):
    with db.transaction(force_rollback=True):
        try:
            rows = db.execute("SELECT * FROM rngfunc_mat(%s::integer,%s::integer)", args).fetchall()
        except psycopg.Error as exc:
            require(exc.sqlstate in ("2200H", "22004"), (args, exc))
            return dict(sqlstate=exc.sqlstate)
        return dict(sqlstate="00000", rows=[list(row) for row in rows])


def reset(db, params):
    db.execute("SELECT setval('rngfunc_rescan_seq2',%s,%s)", (params["last"], params["called"]))


def native(db, query, args, params):
    with db.transaction(force_rollback=True):
        db.execute(query)
        if params:
            reset(db, params)
        result = call(db, args)
        if params:
            # The failed or rolled-back call can still have consumed sequence
            # values. Check those effects against stock nextval one step at a time.
            after = image(db)
            reset(db, params)
            observed = []
            for _ in range(0 if None in args else args[1] - args[0] + 1):
                with db.transaction(force_rollback=True):
                    try:
                        observed.append(db.execute("SELECT nextval('rngfunc_rescan_seq2')").fetchone()[0])
                    except psycopg.Error as exc:
                        require(exc.sqlstate == result["sqlstate"] == "2200H", exc)
                        break
            require(image(db) == after, (params, args, observed, after))
            result["sequenceEffect"] = dict(nextval=observed, last=after["last"], called=after["called"])
        return result


def environment(args, params):
    env = dict(tables=[], plpgsqlCompositeTypes=[descriptor(TARGET, None)],
               routineInvocationArguments=list(args), routineInvocationNulls=[x is None for x in args])
    if params is not None:
        env["plpgsqlRowSource"] = dict(sequence=SEQ, params=params)
    return env


def compare(binary, path, db, pair, params, args, prior):
    env = environment(args, params)
    left, right = typed(binary, path, pair, env)
    require(left["ast"] == right["ast"] and left["static"] == right["static"], (pair, left, right))
    a, b = [native(db, q, args, params) for q in pair]
    require(a == b, (params, args, a, b))
    doc = left["static"]
    if prior:
        body = doc["bodyAssurance"]
        require(body["status"] == "unsupported" and "rowInvocation" not in body, body)
    else:
        expected = dict(type=TARGET, operation="sequence", columns=["x", "y"], **a)
        for q in pair:
            check(binary, path, q, doc, expected)
    return a["sqlstate"]


def guards(binary, path, pair, params):
    base = environment((1, 3), params)
    cases = [environment((0, 4096), params), environment((1, 3), None)]
    for k, v in [("cache", 2), ("increment", 0), ("min", 9), ("last", 9),
                 ("type", "numeric"), ("cycle", "true"), ("other", False)]:
        bad = deepcopy(base)
        bad["plpgsqlRowSource"]["params"][k] = v
        cases.append(bad)
    for k, v in [("sequence", "wrong"), ("nextval", [4, 5, 6])]:
        bad = deepcopy(base)
        bad["plpgsqlRowSource"][k] = v
        cases.append(bad)
    for env in cases:
        for doc, q in zip(typed(binary, path, pair, env), pair, strict=True):
            for body in (doc["static"]["bodyAssurance"], assurance(binary, q, "checked", path)):
                require(body["status"] == "unsupported" and "rowInvocation" not in body, (env, body))
    print(len(cases), "sequence input guards")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    pair = sources(args.binary)[("rangefuncs.sql", 237)]
    counts = Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.info.server_version == 160015, "expected PG16.15")
        path = Path(tmp) / "schema.json"
        db.execute("CREATE TYPE rngfunc_rescan_t AS (x integer, y bigint)")
        # These loops execute no RETURN NEXT, even in a database with no sequence.
        for values in [(2, 1), (None, 0), (0, None), (None, None)]:
            counts[compare(args.binary, path, db, pair, None, values, args.baseline)] += 1
        for t, lo, hi, increment, first in CONFIGS:
            for cycle in ("CYCLE", "NO CYCLE"):
                with db.transaction(force_rollback=True):
                    db.execute(f"CREATE SEQUENCE {SEQ} AS {t} INCREMENT {increment} MINVALUE {lo} "
                               f"MAXVALUE {hi} START {first} CACHE 1 {cycle}")
                    params = image(db)
                    if not args.baseline and (t, increment, cycle) == ("smallint", 2, "CYCLE"):
                        guards(args.binary, path, pair, params)
                    for called in (False, True):
                        reset(db, dict(params, called=called))
                        state = image(db)
                        for values in ARGS:
                            counts[compare(args.binary, path, db, pair, state, values, args.baseline)] += 1
    require(counts == {"00000": 109, "22004": 67, "2200H": 20}, counts)
    print("Sequence loops", counts)


if __name__ == "__main__":
    main()
