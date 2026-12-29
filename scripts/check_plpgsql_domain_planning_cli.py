#!/usr/bin/env python3
"""Check PL/pgSQL domain outcomes before arguments are known on PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_domain_calls_cli import HI, LO, PROGRAMS, TYPES, programs
from check_plpgsql_domain_choices_cli import helper
from check_plpgsql_domain_expressions_cli import native
from check_plpgsql_domain_layers_cli import EMPTY, PRESENT, REQUIRED, install
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

INPUTS = "03708e3685698639abdfcf4839ab1fd510eaa64d608421511596b4608e6d8ba5"
RESULTS = "d71eaea70be0efb17d0e7117ad017fb38ed2c5d5a123e7916310f47ce95e1633"
VALUES = [None, LO, LO+1, LO+2, LO+3, -3, -2, -1, 0, 1, 2, 3, 4, 5, HI-2, HI-1, HI]


def bindings(oid):
    yield [EMPTY]
    yield [REQUIRED]
    if oid == 25:
        yield [(False, ["VALUE <> ''"])]
        yield [(False, ["length(VALUE) < 3"])]
    if oid == 1007:
        yield [PRESENT]
        yield [(False, ["VALUE[1] < VALUE[2]"])]
        yield [(False, ["VALUE[1] > 0"]), REQUIRED]
        yield [(False, [helper(1007, "val[1] IS NOT NULL")])]
    if oid == 23:
        yield [PRESENT]
        for expr in [
            "VALUE IS NULL", "VALUE > 0", "VALUE BETWEEN 1 AND 2", "VALUE = 1",
            "VALUE <= 2147483647", "VALUE < 2147483647", "VALUE > -2147483648",
            "VALUE < 0 OR VALUE >= 0", "VALUE <> 0 AND VALUE <> 2", "VALUE IS DISTINCT FROM 1",
            "COALESCE(VALUE,0) > 0", "LEAST(1,VALUE) = 1", "GREATEST(2,VALUE) >= 2",
            "NULLIF(VALUE,1) IS NULL", "CASE WHEN VALUE IS NULL THEN TRUE ELSE VALUE = 1 END",
            "(VALUE > 0) IS NOT FALSE", "COALESCE(VALUE > 0,TRUE)", "NULLIF(VALUE > 0, TRUE)",
        ]:
            yield [(False, [expr])]
        yield [(True, ["VALUE > 0"])]
        yield [(True, ["VALUE >= 1"]), (False, ["VALUE <= 2"])]
        yield [(False, ["VALUE < 1"]), REQUIRED]
        yield [(False, ["VALUE >= 0"]), (False, ["VALUE <> 0"]), (False, ["VALUE < 3"])]
        yield [(False, [helper(23, "val BETWEEN 1 AND 2").replace("IMMUTABLE", "IMMUTABLE STRICT")])]
        yield [(True, [helper(23, "COALESCE(NULLIF(val,1),$1) = 1")])]


def samples(op, oid):
    if oid == 23:
        return [[v] for v in VALUES]
    if oid == 25:
        return [[v] for v in (None, "", "a", "abc", "雪雪雪")]
    if op == "array-equality":
        return [[a, b] for a in (None, [], [1, 2], [None, 2]) for b in (None, [], [1, 2], [2, 1])]
    width = 3 if op == "overwrite-cell" else 2
    return [[None] * width, [1, 2, 3][:width], [2, 1, 3][:width], [0, 2, 1][:width]]


def replay(db, text, fn, name, oid, op, layers):
    with db.transaction(force_rollback=True):
        desc = install(db, name, oid, layers)
        if len(desc["layers"]) == 1:
            only, = desc["layers"]
            desc = dict(desc, layers=[name], notNull=only["notNull"], checks=only["checks"], default=None)
        db.execute(text, prepare=False)
        domain = name == "pos_int" or op == "array-equality"
        ty = (TYPES[oid] + "::" + name) if domain else ("text" if oid == 25 else "integer")
        rows = []
        for values in samples(op, oid):
            query = f"SELECT to_json({fn}(" + ",".join(["%s::" + ty] * len(values)) + "))"
            # An input cast may fail with the same SQLSTATE as the body.
            enters = not domain or all(native(db, f"SELECT %s::{ty}", [v])["sqlstate"] == "00000"
                                       for v in values)
            result = native(db, query, values)
            require(enters or result["sqlstate"] in ("23502", "23514"), (result, values))
            rows.append([values, enters, result])
        return desc, rows


def cases(binary, db):
    for src, line, *forms in programs(binary):
        fn, name, oid, operation = PROGRAMS[Path(src).name, line]
        for layers in bindings(oid):
            a, b = [replay(db, form, fn, name, oid, operation, layers) for form in forms]
            require(encoded(a) == encoded(b), (line, layers, a, b))
            desc, rows = a
            size = len(rows[0][0])
            flags = [None, [False] * size, [True] * size]
            if operation == "array-equality":
                flags += [[True, False], [False, True]]
            for mask in flags:
                visible = [r for r in rows if mask is None or [v is None for v in r[0]] == mask]
                states = {result["sqlstate"] for _, enters, result in visible if enters}
                if not states:
                    continue
                env = dict(tables=[], plpgsqlLocalBinding=desc)
                if mask is not None:
                    env["routineInvocationNulls"] = mask
                expected = None
                if len(states) == 1:
                    expected = dict(domain=name, baseOid=oid, operation=operation,
                                    scope="every-admitted-input", sqlstate=next(iter(states)))
                yield line, forms, env, expected, visible


def check(args, path, forms, env, expected):
    left, right = typed(args.binary, path, forms, env)
    require(left["ast"] == right["ast"] and left["static"] == right["static"], (forms, env))
    static = left["static"]
    require(static["status"] == "unsupported" and static["bodyAssurance"]["stage"] == "plpgsql-body", static)
    for level in ("contract", "checked"):
        a, b = [assurance(args.binary, sql, level, path) for sql in forms]
        require(encoded(a) == encoded(b), (env, a, b))
        creation = a.pop("creationAssurance")
        require(creation["status"] == "unsupported" and "domainInvocation" not in a, a)
        if level == "contract":
            require(encoded(dict(creation, bodyAssurance=a)) == encoded(static), (env, static, a))
        if args.baseline or expected is None:
            require(a["status"] == "unsupported" and "domainPlanning" not in a
                    and a["diagnostic"]["code"] in ("routine_signature", "routine_plpgsql_arguments"),
                    (forms[1], env, a))
            continue
        require(a.get("domainPlanning") == expected and a["externalConditions"], (forms[1], env, expected, a))
        code = expected["sqlstate"]
        if code == "00000":
            require(a["status"] == ("valid" if level == "contract" else "checked"), a)
        else:
            require(a["status"] == ("invalid" if level == "contract" else "rejected")
                    and a["diagnostic"]["code"] == "postgresql." + code, a)


def guards(args, db, path, pair):
    # Test non-vacuity separately. No integer can be passed into FALSE,
    # and a NOT NULL parameter excludes the alleged NULL invocation.
    for layers, flags in [([(False, ["FALSE"])], {}), ([REQUIRED], dict(routineInvocationNulls=[True]))]:
        a, b = [replay(db, sql, "doubledecrement", "pos_int", 23, "decrement", layers) for sql in pair]
        require(a == b and all(not enters for values, enters, _ in a[1] if not flags or values == [None]), a)
        check(args, path, pair, dict(tables=[], plpgsqlLocalBinding=a[0], **flags), None)
    binding = dict(schema="public", layers=["pos_int"], baseOid=23, typmod=-1, notNull=True,
                   checks=["VALUE = 1"], default=None)
    base = dict(tables=[], plpgsqlLocalBinding=binding)
    for change in [dict(baseOid=25), dict(typmod=1), dict(checks=["CURRENT_USER IS NOT NULL"]),
                   dict(default=1), dict(schema="elsewhere"), dict(layers=[]), dict(notNull="true")]:
        check(args, path, pair, dict(base, plpgsqlLocalBinding=dict(binding, **change)), None)
    for change in [dict(routineInvocationNulls=[]), dict(routineInvocationNulls=[0]),
                   dict(routineInvocationNulls=[False, False]), dict(routineInvocationArguments=[]), dict(extra=1)]:
        check(args, path, pair, dict(base, **change), None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    inputs, results, seen, counts, programs_seen = [], [], set(), Counter(), Counter()
    with TemporaryDirectory() as directory, local_cluster(args.local_bin) as db:
        path = Path(directory) / "input.json"
        for line, forms, env, expected, observed in cases(args.binary, db):
            if line == 580 and line not in seen:
                guards(args, db, path, forms)
            seen.add(line)
            check(args, path, forms, env, expected)
            inputs.append([forms[1], env])
            results.append(observed)
            counts[expected["sqlstate"] if expected else "mixed"] += 1
            if expected:
                programs_seen[line] += 1
    require(len(seen) == len(programs_seen) == len(PROGRAMS) and
            len(inputs) == len(set(map(encoded, inputs))), "domain planning drift")
    pairs, outcomes = digest(encoded(inputs)), digest(encoded(results))
    print("PL/pgSQL domain planning", len(inputs), dict(sorted(counts.items())), dict(sorted(programs_seen.items())),
          pairs, outcomes)
    require((pairs, outcomes) == (INPUTS, RESULTS), "changed domains or observations")


if __name__ == "__main__":
    main()
