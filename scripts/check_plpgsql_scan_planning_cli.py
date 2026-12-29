#!/usr/bin/env python3
"""Verify PL/pgSQL outcomes with omitted parameters, order or row values on PG16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_row_entry_cli import TARGETS, sources
from check_plpgsql_scan_transfer_cli import CONFLICTS, SCANS, TYPES, observe, value, want
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

INPUTS = "8be3414834887bcff98753b9a83a2d7e2f5dc7c641a8fc8aab8c59d5c77cd8be"
RESULTS = "bf3c07a811cb64f23d6dbdecac460a215d7aa0cb22e6c65362b14e26d1b5cd32"
MIN, MAX = -(2**31), 2**31 - 1


def conflicts():
    """Only a reached RETURN NEXT can report a conversion error."""
    layouts = [
        [("q1", "bigint"), ("q2", t)] for t in TYPES
    ] + [
        [("q1", t), ("q2", "bigint")] for t in TYPES if t != "bigint"
    ] + [
        [("q2", "integer"), ("q1", "text")], [("q2", "bigint"), ("q1", "bigint")],
        [("q2", "text")], [("q1", "integer")], [("other", "boolean")],
        [("other", "bigint"), ("q2", "text")], [("other", "integer"), ("q2", "text")],
        [("q1", "bigint"), ("q2", "bigint"), ("z", "text")],
    ]
    for layout in layouts:
        x, y = ([value(t, i) for _, t in layout] for i in (0, 1))
        yield layout, "scanEmpty", True, [[]], {}, [None]
        yield layout, "scanEmpty", False, [[x], [y, x]], {}, [None]
        if len(layout) == 2 and layout[0][1] == "bigint" and layout[1][0] == "q2":
            # Only the first SQL expression can ignore a difference in the table.
            yield layout, "bags", [x, [None, x[1]]], [[x, [None, x[1]]], [[None, x[1]], x]], {}, [None]


def copies():
    for t in TYPES + ["char(3)"]:
        layout = [("id", "integer"), ("payload", t)]
        x, y = [1, value(t, 0)], [2, value(t, 1)]
        for rows in [[x], [x, x], [x, y]]:
            yield layout, "bags", rows, [rows, rows[::-1]], {}, [None]
    layout = [("v", "text[]")]
    x = [[["one", None], ["two", "three"]]]
    yield layout, "bags", [x, x], [[x, x]], {}, [None]
    yield layout, "scanEmpty", True, [[]], {}, [None]


def into():
    """Unknown integer input, unordered duplicate hits and type bounds."""
    for t in ["smallint", "integer", "bigint"]:
        for data in ["text", "integer[]", "boolean", "varchar(3)"]:
            layout = [("value", data), ("rngfuncid", t)]
            x, y = value(data, 0), value(data, 1)
            nulls = [[x, None], [y, None]]
            hits = [[x, 1], [y, 1], [x, 2]]
            for rows in [[], nulls, hits]:
                yield layout, "scans", rows, [rows], {}, [None, MIN, 1, MAX]
            yield layout, "scans", hits, [hits], dict(routineInvocationNulls=[True]), [None]
            yield layout, "scans", nulls, [nulls], dict(routineInvocationNulls=[False]), [MIN, 1, MAX]
            if t == "bigint":
                rows = [[x, MIN - 1], [y, MAX + 1], [None, None]]
                yield layout, "scans", rows, [rows], {}, [None, MIN, 1, MAX]
            for rows, key in [(hits, 1), (hits, 2), (hits, 3), (hits, None),
                              ([[x, 1], [y, 2], [x, 1], [None, None]], 1)]:
                yield layout, "bags", rows, [rows, rows[::-1]], dict(routineInvocationArguments=[key]), [key]
            yield layout, "scanEmpty", True, [[]], {}, [None, 1]
            for key in ([None, -32769, -32768, 32767, 32768] if t == "smallint" else [None]):
                stored = -32768 if key in (-32769, 32768) else key
                yield layout, "scanEmpty", False, [hits, [[x, stored]]], dict(routineInvocationArguments=[key]), [key]
    for key, t in [("other", "integer")] + [
            ("rngfuncid", t) for t in ["text", "boolean", "varchar(3)", "char(3)", "integer[]", "text[]"]]:
        for rows in [[], [[value(t, 0)]]]:
            yield [(key, t)], "scans", rows, [rows], {}, [None, MIN, 1, MAX]


def table(name, layout):
    return dict(name=name, schema="public", exposeUnqualified=True,
                columns=[dict(name=k, type=t) for k, t in layout])


def examples(binary):
    for key, forms in sources(binary).items():
        n = key[1]
        if n not in SCANS + CONFLICTS + [185]:
            continue
        name = TARGETS[key][0]
        op, cases = (("variable-conflict", conflicts()) if n in CONFLICTS else
                     ("table-scan", copies()) if n in SCANS else ("select-into", into()))
        count = 2 if n == 3054 else 1
        for layout, kind, sample, completions, supplied, keys in cases:
            env = dict(tables=[table(name, layout)], plpgsqlRowSource={kind: [sample] * count}, **supplied)
            full = [dict(tables=env["tables"], plpgsqlRowSource=dict(scans=[rows] * count),
                         routineInvocationArguments=[k] if n == 185 else []) for rows in completions for k in keys]
            yield n, forms, op, kind, env, full


def check(args, path, forms, env, expected):
    left, right = typed(args.binary, path, forms, env)
    require(left["ast"] == right["ast"] and left["static"] == right["static"], (env, forms))
    base = left["static"]
    require(base["status"] == "unsupported" and base["diagnostic"]["code"] == "plpgsql.creation_catalog"
            and base["bodyAssurance"]["stage"] == "plpgsql-body", base)
    for tier in ("contract", "checked"):
        a, b = [assurance(args.binary, form, tier, path) for form in forms]
        require(encoded(a) == encoded(b), (env, a, b))
        creation = a.pop("creationAssurance")
        require(creation["status"] == "unsupported" and "rowInvocation" not in a, a)
        if tier == "contract":
            require(encoded(dict(creation, bodyAssurance=a)) == encoded(base), (env, base, a))
        if args.baseline or expected is None:
            require(a["status"] == "unsupported" and "scanPlanning" not in a
                    and a["diagnostic"]["code"] == "plpgsql_row_input", (forms[1], env, a))
            continue
        require(encoded(a.get("scanPlanning")) == encoded(expected) and a["externalConditions"],
                (forms[1], env, expected, a))
        if expected["sqlstate"] == "00000":
            require(a["status"] == ("valid" if tier == "contract" else "checked"), a)
        else:
            require(a["status"] == ("invalid" if tier == "contract" else "rejected")
                    and a["diagnostic"]["code"] == "postgresql." + expected["sqlstate"], a)


def guards(args, path, forms):
    cols = [table("rngfunc", [("rngfuncid", "smallint")])]
    for src in [dict(bags=[]), dict(bags=[[[1]], []]), dict(bags=[[[1, 2]]]), dict(bags=[[[32768]]]),
                dict(scanEmpty=[0]), dict(scanEmpty=[]), dict(scanEmpty=[True, False]),
                dict(scanEmpty=[True], bags=[[]]), dict(bags=[[]], extra=1)]:
        check(args, path, forms, dict(tables=cols, plpgsqlRowSource=src), None)
    env = dict(tables=cols, plpgsqlRowSource=dict(scanEmpty=[True]))
    for values in [[True], [MIN - 1], [MAX + 1], [], [1, 2]]:
        check(args, path, forms, dict(env, routineInvocationArguments=values), None)
    check(args, path, forms, dict(env, routineInvocationArguments=[None], routineInvocationNulls=[False]), None)
    check(args, path, forms, dict(env, routineInvocationNulls=[1]), None)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    cases, results, seen, counts, kinds = [], [], set(), Counter(), Counter()
    with TemporaryDirectory() as directory, local_cluster(args.local_bin) as db:
        path = Path(directory) / "schema.json"
        for n, forms, op, kind, env, full in examples(args.binary):
            if n == 185 and n not in seen:
                guards(args, path, forms)
            seen.add(n)
            observed = [[observe(db, n, form, data) for data in full] for form in forms]
            require(encoded(observed[0]) == encoded(observed[1]), (n, env, observed))
            single = len(set(map(encoded, observed[0]))) == 1
            expected = want(op, env, observed[0][0])
            if not single:
                # A pair of distinct native results rules out a fixed result.
                # For validity over every completion we rely on the Lean proof.
                require(all(r["sqlstate"] == "00000" for r in observed[0]), (n, env, observed))
                expected.pop("rows")
                expected["rowValues"] = "undetermined"
                sizes = {len(r["rows"]) for r in observed[0]}
                if len(sizes) == 1:
                    expected["rowCount"], = sizes
            check(args, path, forms, env, expected)
            cases.append([forms[1], env])
            results.append(observed[0])
            counts[op, expected["sqlstate"]] += 1
            kinds[kind, "fixed" if single else "variable"] += 1
    require(seen == set(SCANS + CONFLICTS + [185]) and len(cases) == len(set(map(encoded, cases))),
            "scan corpus drift")
    inputs, replay = digest(encoded(cases)), digest(encoded(results))
    print("PL/pgSQL scan planning", len(cases), dict(sorted(counts.items())), dict(sorted(kinds.items())),
          inputs, replay)
    require((inputs, replay) == (INPUTS, RESULTS), "changed scan inputs or results")


if __name__ == "__main__":
    main()
