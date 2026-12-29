#!/usr/bin/env python3
"""Check pre-execution PL/pgSQL series decisions without argument values or traces."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_row_entry_cli import registration, sources
from check_plpgsql_stream_transfer_cli import (
    LIMITS, SEQUENCES, TARGET, descriptor, install, mapping_call, mappings,
)
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance
from plpgsql_composite_context import composite_caller

INPUTS = "1324f248f88f72bfd0ab966cc4f8ee83f966e8edbd9855dd0eca7f9379e1a8c1"
RESULTS = "ca830b7e6921066d41a43e53542c377f12da92ea79ad7c4f21d6fb6e22de6aab"
COUNTS = {"00000": 24, "22004": 36, "42725": 6, "42804": 80, "42883": 18}
MAP = ("plpgsql.sql", 2876)
LOOP = ("rangefuncs.sql", 237)


def check(args, path, pair, env, expected=None):
    require("routineInvocationArguments" not in env, env)
    left, right = typed(args.binary, path, pair, env)
    require(left["ast"] == right["ast"] and left["static"] == right["static"], (pair, env))
    doc = left["static"]
    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "plpgsql.creation_catalog"
            and doc["bodyAssurance"]["stage"] == "plpgsql-body", doc)
    for tier in ("contract", "checked"):
        a, b = [assurance(args.binary, text, tier, path) for text in pair]
        require(encoded(a) == encoded(b), (pair, env, a, b))
        creation = a.pop("creationAssurance")
        require(creation["status"] == "unsupported" and "rowInvocation" not in a, a)
        if tier == "contract":
            require(encoded(dict(creation, bodyAssurance=a)) == encoded(doc), (env, a, doc))
        if args.baseline or expected is None:
            code = "plpgsql_row_input" if "plpgsqlRowSource" in env else "function_signature"
            if not env["plpgsqlCompositeTypes"] and "plpgsqlRowSource" not in env:
                code = "routine_plpgsql_arguments"
            require(a["status"] == "unsupported" and "seriesPlanning" not in a and
                    a["diagnostic"]["code"] == code, (env, a))
            continue
        require(encoded(a.get("seriesPlanning")) == encoded(expected) and a["externalConditions"],
                (env, expected, a))
        if expected["sqlstate"] == "00000":
            require(a["status"] == ("valid" if tier == "contract" else "checked"), a)
        else:
            require(a["status"] == ("invalid" if tier == "contract" else "rejected")
                    and a["diagnostic"]["code"] == "postgresql." + expected["sqlstate"], (env, a))


def mapped(db, pair):
    for signatures, layout in mappings():
        with db.transaction(force_rollback=True):
            desc = descriptor(db, "record_type", layout)
            inventory = install(db, signatures)
            env = dict(tables=[], plpgsqlCompositeTypes=[desc],
                       plpgsqlRowSource=dict(function="fipshash", candidates=inventory))
            observations = []
            for limit in LIMITS:
                a, b = [mapping_call(db, form, limit) for form in pair]
                require(encoded(a) == encoded(b), (layout, signatures, limit, a, b))
                observations.append((limit, *a))
            state = observations[0][1]["sqlstate"]
            phase = {"42804": "receiver-startup", "42883": "helper-resolution",
                     "42725": "helper-resolution", "00000": "null-limit"}[state]
            expected = dict(type=desc["name"], columns=[c["name"] for c in desc["columns"]],
                            operation="series-map", phase=phase, helperCalls=0, **observations[0][1])
            require(observations[0][0] is None and observations[0][2] == [], observations[0])
            if state == "00000":
                require(expected["rows"] == [] and any(calls for _, _, calls in observations),
                        (layout, signatures, observations))
                # Non-NULL completions need actual helper effects. Do not
                # report body success from a matching descriptor alone.
                yield env, None, observations
            else:
                require(all(row == observations[0][1] and calls == [] for _, row, calls in observations),
                        (layout, signatures, observations))
                yield env, expected, observations
            yield dict(env, routineInvocationNulls=[True]), expected, observations[:1]


def bound_call(db, form, values):
    with db.transaction(force_rollback=True):
        db.execute(form)
        try:
            with db.transaction():
                db.execute("SELECT * FROM rngfunc_mat(%s::int4,%s::int4)", values)
        except psycopg.Error as exc:
            require(exc.sqlstate == "22004" and "FOR" in exc.diag.message_primary, (values, exc))
            position = 1 if "lower bound" in exc.diag.message_primary else 2
            require(("lower bound" if position == 1 else "upper bound") in exc.diag.message_primary, exc)
            return dict(position=position, sqlstate=exc.sqlstate)
        raise AssertionError(("accepted NULL loop bound", form, values))


def loops(db, pair):
    for layout in SEQUENCES:
        with db.transaction(force_rollback=True):
            desc = descriptor(db, TARGET, layout)
            for nulls in ([True, False], [False, True], [True, True]):
                env = dict(tables=[], plpgsqlCompositeTypes=[desc], routineInvocationNulls=nulls)
                observations = []
                for setup in ("absent", "table", "fresh", "exhausted"):
                    with db.transaction(force_rollback=True):
                        sequence = setup in ("fresh", "exhausted")
                        if sequence:
                            db.execute("CREATE SEQUENCE rngfunc_rescan_seq2 START 1 MAXVALUE 2")
                            if setup == "exhausted":
                                db.execute("SELECT setval('rngfunc_rescan_seq2',2,true)")
                        elif setup == "table":
                            db.execute("CREATE TABLE rngfunc_rescan_seq2(i integer)")
                        for num in ([0] if all(nulls) else [-(2**31), 0, 2**31-1]):
                            values = [None if missing else num for missing in nulls]
                            a, b = [bound_call(db, form, values) for form in pair]
                            require(a == b and a["position"] == 1 + nulls.index(True), (values, a, b))
                            if sequence:
                                image = db.execute("SELECT last_value,is_called FROM rngfunc_rescan_seq2").fetchone()
                                require(image == ((2, True) if setup == "exhausted" else (1, False)), image)
                            observations.append((setup, values, a))
                yield env, dict(type=TARGET, columns=[c["name"] for c in desc["columns"]],
                                operation="sequence", phase="loop-bound", nextvalCalls=0,
                                **observations[0][2]), observations


def guards(args, path, pair, env):
    if "plpgsqlRowSource" in env:
        bad = dict(argumentOid=25, resultOid=9999)
        ok = dict(argumentOid=25, resultOid=25)
        for changes in [dict(function="other"), dict(candidates=[bad]), dict(candidates=[ok, ok]),
                        dict(candidates=[dict(ok, extra=1)]), dict(calls=[]), dict(extra=42)]:
            edited = deepcopy(env)
            edited["plpgsqlRowSource"].update(changes)
            check(args, path, pair, edited)
        check(args, path, pair, dict(env, routineInvocationNulls=[True, True]))
    else:
        for flags in ([], [True], [False, False], [False, True, True]):
            check(args, path, pair, dict(env, routineInvocationNulls=flags))
    check(args, path, pair, dict(env, plpgsqlCompositeTypes=[]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    forms = sources(args.binary)
    inputs, results, counts = [], [], Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "series.json"
        for key, target, scenarios in [(MAP, "record_type", mapped), (LOOP, TARGET, loops)]:
            pair = forms[key]
            for text, item in zip(pair, typed(args.binary, path, pair, None), strict=True):
                initial = item["static"]
                judgment = initial["bodyAssurance"]
                if not args.baseline:
                    state = "42883" if key == MAP else "42P01"
                    require(judgment["status"] == "invalid" and judgment["compositeReturn"]["sqlstate"] == state
                            and judgment["diagnostic"]["code"] == "postgresql." + state
                            and "seriesPlanning" not in judgment, ("standalone composite", key, judgment))
                body = composite_caller(judgment)
                require(initial["status"] == "invalid" and initial["diagnostic"]["code"] == "postgresql.42704"
                        and body["status"] == "unsupported" and body["staticContract"]["kind"] == "row-entry"
                        and "seriesPlanning" not in body, (key, initial))
                require(registration(db, text, target) == "42704", key)
            for i, (env, expected, observed) in enumerate(scenarios(db, pair)):
                if i == 0:
                    guards(args, path, pair, env)
                check(args, path, pair, env, expected)
                if expected:
                    counts[expected["sqlstate"]] += 1
                inputs.append((key, pair, env))
                results.append((expected, observed))
    print("PL/pgSQL series planning", len(inputs), dict(sorted(counts.items())),
          digest(encoded(inputs)), digest(encoded(results)))
    require(len(set(map(encoded, inputs))) == len(inputs) == 188 and counts == COUNTS, counts)
    require(digest(encoded(inputs)) == INPUTS and digest(encoded(results)) == RESULTS, "changed evidence")


if __name__ == "__main__":
    main()
