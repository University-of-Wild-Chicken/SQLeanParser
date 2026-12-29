#!/usr/bin/env python3
"""Bind PL/pgSQL negation to installed comparison bodies in PostgreSQL 16.15."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import typed as parse
from check_plpgsql_scalar_calls_cli import EXP, SETUP, VALUES, sources
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


PIN = "022d006d9295c83bc8db7a66508f75301c658ebb7a7f23e393ba2bee4545d506"


def programs(binary):
    pairs = sources(binary)
    wrapper = pairs[EXP, 165]
    for line, both, fallback in [(155, True, None), (228, False, None), (265, False, 0)]:
        yield line, wrapper, pairs[EXP, line], "myintne", "myinteq", both, fallback, False
    # Controls for a nonzero replacement, different identifiers and strictness.
    # A strict helper can skip even the branch handling two NULL inputs.
    def pair(sql):
        left = parse(binary, sql)
        right = parse(binary, left["canonical"])
        require(left["ast"] == right["ast"] and left["canonical"] == right["canonical"], sql)
        return sql, left["canonical"]

    changed = pair(wrapper[0].replace("myintne", "differs").replace("myinteq", "same_value"))
    altered = pairs[EXP, 265][0].replace("myinteq", "public.same_value").replace(",0)", ",1)").replace(", 0)", ", 1)")
    for strict in (False, True):
        fn = pair(altered.replace("immutable", "immutable strict") if strict else altered)
        yield "variant", changed, fn, "differs", "same_value", False, 1, strict


def schema(definition, args):
    return dict(tables=[], routineInvocationArguments=args, routineInvocationNulls=[v is None for v in args],
                plpgsqlScalarInput=dict(type="myint", representation="binary-int4", definition=definition))


def check(args, path, sql, env, want):
    item, = typed(args.binary, path, [sql], env)
    for level, status in (("contract", "valid"), ("checked", "checked")):
        body = assurance(args.binary, sql, level, path)
        creation = body.pop("creationAssurance")
        require(creation["status"] == "unsupported" and body["stage"] == "plpgsql-body", body)
        if level == "contract":
            require(item["static"] == dict(creation, bodyAssurance=body), (env, body, item))
        if args.baseline or want is None:
            require(body["status"] == "unsupported" and "scalarInvocation" not in body and
                    body["diagnostic"]["code"] == "plpgsql_scalar_input", (sql, env, body))
        else:
            require(body["status"] == status and body["externalConditions"] and
                    encoded(body["scalarInvocation"]) == encoded(want), (sql, env, want, body))
    return item["ast"], item["static"]


def exercise(args, db, path, cases):
    states = Counter()
    observations = []
    db.execute(SETUP)
    inputs = list(product(VALUES, repeat=2))
    for line, wrapper, helper, fn, callee, both, fallback, strict in cases:
        runs = []
        for sql, definition in zip(wrapper, helper, strict=True):
            with db.transaction(force_rollback=True):
                db.execute(definition)
                db.execute(sql)
                q = (f"SELECT {fn}(a,b), {callee}(a,b) "
                     "FROM (VALUES (%s::int::myint,%s::int::myint)) AS s(a,b)")
                runs.append([db.execute(q, values).fetchone() for values in inputs])
        require(runs[0] == runs[1], (line, runs))
        for values, (answer, inner) in zip(inputs, runs[0], strict=True):
            info = dict(function=callee, strict=strict, bothNull=both, fallback=fallback, value=inner)
            want = dict(type="myint", rule="negate", helper=info, value=answer)
            results = [check(args, path, sql, schema(definition, values), want)
                       for sql, definition in zip(wrapper, helper, strict=True)]
            require(results[0] == results[1], (line, values, results))
            observations.append([line, wrapper, helper, values, want])
            states[line, strict, answer] += 1
    return states, digest(encoded(observations))


def guards(args, path, cases):
    _, pair, helper, *_ = cases[0]
    defn = helper[0]
    original = schema(defn, [0, None])
    invalid = [schema(defn, v) for v in ([], [1], [0, 1, None], [True, 1], ["2", 2],
                                         [2**31, 1], [None, -2**31 - 1])]
    invalid.append(dict(original, routineInvocationNulls=[False, False]))
    invalid.extend(dict(original, plpgsqlScalarInput=dict(original["plpgsqlScalarInput"], **extra))
                   for extra in (dict(result=False), dict(arguments=[0, None]), dict(type="other"),
                                 dict(representation="enum")))
    invalid.extend(schema(v, [0, None]) for v in (
        None, "", defn + " SELECT 1;", defn.replace("myinteq", "absent"),
        defn.replace("myinteq", "elsewhere.myinteq"), defn.replace("myint,", "other,"),
        defn.replace("myint, myint", "other, other"), defn.replace("returns bool", "returns int"),
        defn.replace("immutable", "stable"), defn.replace("immutable", "immutable strict strict"),
        defn.replace("immutable", "immutable security definer"), defn.replace("$1::int", "$2::int"),
        defn.replace("return true", "return null"), defn.replace(" = ", " <> "),
        defn.replace("myint)", "myint default null)")))
    invalid.append(schema(cases[2][2][0].replace(",0)", ",1)"), [0, None]))
    for env, sql in product(invalid, pair):
        check(args, path, sql, env, None)
    return len(invalid)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true", help="Require every counted call to be deferred")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    cases = list(programs(args.binary))
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(root) / "schema.json"
        states, pin = exercise(args, db, path, cases)
        controls = guards(args, path, cases)
    require(pin == PIN and sum(states.values()) == 180 and controls == 28, (pin, states, controls))
    print(sum(states.values()), "PL/pgSQL comparison helper calls", dict(states), "guards", controls)


if __name__ == "__main__":
    main()
