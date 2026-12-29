#!/usr/bin/env python3
"""Compare partial series inputs and early sequence effects with PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_row_entry_cli import sources
from check_plpgsql_row_sequence_cli import SEQ, TARGET, image, reset
from check_plpgsql_stream_transfer_cli import (
    SEQUENCES, descriptor, install, invoke, mapping_call, mappings,
)
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance
from check_transaction_control_cli import ROOT

INPUTS = "4f3770a45153bb548886828074b063a06318e5adba63bdd009fefacf9b575dba"
RESULTS = "f7c45872f965e192ec08def3bcfaf502046e4d2369fab9c7297d05f0938cbef5"
SETUP = "b9c66919ed242b71b47119ec95896a81e13daa50cb8b827259070bbdf5c45866"
MIN, MAX = -(2**31), 2**31 - 1


def check(args, path, pair, env, expected):
    left, right = typed(args.binary, path, pair, env)
    require(left["ast"] == right["ast"] and left["static"] == right["static"], (pair, env))
    base = left["static"]
    require(base["status"] == "unsupported" and base["diagnostic"]["code"] == "plpgsql.creation_catalog"
            and base["bodyAssurance"]["stage"] == "plpgsql-body", base)
    for tier in ("contract", "checked"):
        a, b = [assurance(args.binary, form, tier, path) for form in pair]
        require(encoded(a) == encoded(b), (env, a, b))
        creation = a.pop("creationAssurance")
        require(creation["status"] == "unsupported" and "rowInvocation" not in a, a)
        if tier == "contract":
            require(encoded(dict(creation, bodyAssurance=a)) == encoded(base), (env, base, a))
        if args.baseline or expected is None:
            require(a["status"] == "unsupported" and "seriesBounds" not in a
                    and a["diagnostic"]["code"] == "plpgsql_row_input", (env, a))
            continue
        require(encoded(a.get("seriesBounds")) == encoded(expected) and a["externalConditions"],
                (env, expected, a))
        if expected["sqlstate"] == "00000":
            require(a["status"] == ("valid" if tier == "contract" else "checked"), a)
        else:
            require(a["status"] == ("invalid" if tier == "contract" else "rejected")
                    and a["diagnostic"]["code"] == "postgresql." + expected["sqlstate"], (env, a))


def report(desc, operation, phase, result, **fields):
    return dict(type=desc["name"], columns=[c["name"] for c in desc["columns"]],
                operation=operation, phase=phase, **fields, **result)


def mapped(db, pair):
    for signatures, layout in mappings():
        with db.transaction(force_rollback=True):
            desc = descriptor(db, "record_type", layout)
            inventory = install(db, signatures)
            src = dict(function="fipshash", candidates=inventory)
            env = dict(tables=[], plpgsqlCompositeTypes=[desc], plpgsqlRowSource=src)
            for limit in [None, MIN, -9, 4]:
                a, b = [mapping_call(db, form, limit) for form in pair]
                require(encoded(a) == encoded(b), (layout, signatures, limit, a, b))
                result, calls = a
                actual = dict(env, routineInvocationArguments=[limit])
                if limit in (None, 4):
                    actual["routineInvocationNulls"] = [limit is None]
                expected = None
                if not calls:
                    phase = {"42804": "receiver-startup", "42883": "helper-resolution",
                             "42725": "helper-resolution", "00000": "empty-filter"}[result["sqlstate"]]
                    expected = report(desc, "series-map", phase, result, helperCalls=0)
                yield actual, expected, a
            if calls:
                for limit in [-8, -4, 4]:
                    observations = [mapping_call(db, form, n) for form in pair for n in (limit, limit + 1)]
                    require(len(set(map(encoded, observations))) == 1, (layout, limit, observations))
                    result, trace = observations[0]
                    require(trace and result["sqlstate"] == "00000", observations)
                    actual = dict(env, plpgsqlRowSource=dict(src, calls=trace))
                    if limit == -4:
                        actual["routineInvocationNulls"] = [False]
                    yield actual, report(desc, "series-map", "observed-projection", result,
                                         helperCalls=len(trace)), observations


def stock(db, pair):
    """Both overloads are the upstream declarations, without wrapping either implementation."""
    data = (ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/test_setup.sql").read_bytes()
    require(digest(data) == SETUP, "unreviewed upstream test setup")
    setup = data.decode().splitlines()
    with db.transaction(force_rollback=True):
        desc = descriptor(db, "record_type", ["text", "integer", "boolean"])
        for line in (293, 298):
            db.execute("\n".join(setup[line-1:line+3]))
        sigs = db.execute("""SELECT proargtypes[0], prorettype FROM pg_proc
            WHERE proname='fipshash' AND pg_function_is_visible(oid) ORDER BY oid""").fetchall()
        require(sigs == [(17, 25), (25, 25)], sigs)
        src = dict(function="fipshash", candidates=[dict(argumentOid=x, resultOid=y) for x, y in sigs])
        for lim in (-8, -6, 0, 8):
            samples = []
            for form in pair:
                with db.transaction(force_rollback=True):
                    db.execute(form)
                    for n in (lim, lim + 1):
                        samples.append(invoke(db, "SELECT * FROM ret_query2(%s::int4)", (n,)))
            require(len(set(map(encoded, samples))) == 1 and samples[0]["sqlstate"] == "00000", samples)
            trace = [[str(x), db.execute("SELECT fipshash(%s::text)", (str(x),)).fetchone()[0]]
                     for x in range(-8, lim+1, 2)]
            env = dict(tables=[], plpgsqlCompositeTypes=[desc], plpgsqlRowSource=dict(src, calls=trace))
            yield env, report(desc, "series-map", "observed-projection", samples[0], helperCalls=len(trace)), samples


def loop_call(db, form, bounds, params):
    with db.transaction(force_rollback=True):
        db.execute(form)
        if params:
            reset(db, params)
        result = invoke(db, "SELECT * FROM rngfunc_mat(%s::integer,%s::integer)", bounds)
        require(result["sqlstate"] in {"42P01", "42809", "2200H", "42804"}, (bounds, result))
        if not params:
            return result
        # Sequence writes survive both the statement failure and the rollback.
        after = image(db)
        reset(db, params)
        consumed = []
        for _ in range(8):
            try:
                with db.transaction():
                    consumed.append(db.execute("SELECT nextval('rngfunc_rescan_seq2')").fetchone()[0])
            except psycopg.Error as exc:
                require(exc.sqlstate == result["sqlstate"] == "2200H", (exc, result))
                break
            if result["sqlstate"] == "42804":
                break
        else:
            raise AssertionError(("expected a short failure prefix", params))
        require(after == image(db), (params, bounds, result, after))
        result["sequenceEffect"] = dict(nextval=consumed, last=after["last"], called=after["called"])
        return result


def sequences(db, pair):
    for layout in [("integer", "bigint"), *SEQUENCES]:
        with db.transaction(force_rollback=True):
            desc = descriptor(db, TARGET, layout)
            for kind in ("absent", "table", "fresh", "exhausted"):
                with db.transaction(force_rollback=True):
                    src = dict(sequence=SEQ)
                    if kind in ("absent", "table"):
                        if kind == "table":
                            db.execute("CREATE TABLE rngfunc_rescan_seq2(i int)")
                        src["lookup"] = kind
                    else:
                        db.execute("CREATE SEQUENCE rngfunc_rescan_seq2 AS integer INCREMENT 2 "
                                   "MINVALUE -2 MAXVALUE 8 START -2")
                        if kind == "exhausted":
                            db.execute("SELECT setval('rngfunc_rescan_seq2',8,true)")
                        src["params"] = image(db)
                    for bounds in [[0, 4096], [MIN, MAX]]:
                        a, b = [loop_call(db, form, bounds, src.get("params")) for form in pair]
                        require(a == b, (kind, bounds, a, b))
                        env = dict(tables=[], plpgsqlCompositeTypes=[desc],
                                   routineInvocationArguments=bounds, plpgsqlRowSource=src)
                        if bounds[0] == MIN:
                            env["routineInvocationNulls"] = [False, False]
                        if "params" in src:
                            expected = report(desc, "sequence", "sequence-prefix", a)
                        else:
                            expected = report(desc, "sequence", "sequence-lookup", a, nextvalCalls=0)
                        yield env, expected, a


def guards(args, path, pair, good):
    def change(calls, **kwargs):
        return dict(good, plpgsqlRowSource=dict(good["plpgsqlRowSource"], calls=calls), **kwargs)
    trace = good["plpgsqlRowSource"]["calls"]
    for edited in [change(trace[1:]), change(trace[::-1]), change(trace + trace),
                   change(trace, routineInvocationNulls=[True]), change([["-08", "x"]]),
                   change([["-8", True]]), change([["2147483648", "x"]]),
                   change([["-8", "x"], ["-5", "x"]]), dict(good, extra=1)]:
        check(args, path, pair, edited, None)
    missing = deepcopy(good)
    del missing["plpgsqlRowSource"]["calls"]
    for values in [[True], [MIN - 1], [MAX + 1], [0, 0]]:
        check(args, path, pair, dict(missing, routineInvocationArguments=values), None)
    check(args, path, pair, dict(missing, routineInvocationArguments=[None],
                                 routineInvocationNulls=[False]), None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    programs = sources(args.binary)
    mapper = programs[("plpgsql.sql", 2876)]
    loop = programs[("rangefuncs.sql", 237)]
    inputs, observations, counts = [], [], Counter()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        path = Path(root) / "input.json"
        for group, pair in [(stock, mapper), (mapped, mapper), (sequences, loop)]:
            for env, result, sample in group(db, pair):
                check(args, path, pair, env, result)
                inputs.append((pair, env))
                observations.append((result, sample))
                if result:
                    counts[result["sqlstate"]] += 1
            if group is stock:
                guards(args, path, pair, env)
    print("PL/pgSQL series bounds", len(inputs), dict(sorted(counts.items())),
          "guards", len(inputs) - sum(counts.values()), digest(encoded(inputs)), digest(encoded(observations)))
    require(len(inputs) == len(set(map(encoded, inputs))) and digest(encoded(inputs)) == INPUTS
            and digest(encoded(observations)) == RESULTS, "changed partial series comparison")


if __name__ == "__main__":
    main()
