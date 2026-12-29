#!/usr/bin/env python3
"""Check possible PL/pgSQL scalar results when caller values are unknown."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import typed as parse
from check_plpgsql_scalar_calls_cli import CUSTOM, ENUM, EXP, SETUP, TARGETS, VALUES, sources
from check_plpgsql_scalar_helper_cli import programs
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance

PIN = "e6ff032aa9c8e4aaee290118a1f86e5ffca022c51f0b45a5cfd7821805418b5d"


def snapshot(meta, flags):
    env = dict(tables=[], plpgsqlScalarInput=meta)
    if flags is not None:
        env["routineInvocationNulls"] = flags
    return env


def check(args, path, sql, env, want):
    item, = typed(args.binary, path, [sql], env)
    for level, status in (("contract", "valid"), ("checked", "checked")):
        body = assurance(args.binary, sql, level, path)
        creation = body.pop("creationAssurance")
        require(creation["status"] == "unsupported" and body["stage"] == "plpgsql-body"
                and "scalarInvocation" not in body, (sql, env, body))
        if level == "contract":
            require(item["static"] == dict(creation, bodyAssurance=body), (env, body, item))
        if args.baseline or want is None:
            require(body["status"] == "unsupported" and "scalarPlanning" not in body and
                    body["diagnostic"]["code"] == "plpgsql_scalar_input", (sql, env, body))
        else:
            require(body["status"] == status and body["externalConditions"] and
                    encoded(body["scalarPlanning"]) == encoded(want), (sql, env, want, body))
    return item["ast"], item["static"]


def changed(binary, source):
    left = parse(binary, source)
    right = parse(binary, left["canonical"])
    require(left["ast"] == right["ast"] and left["canonical"] == right["canonical"], source)
    return source, left["canonical"]


def helpers(binary, pairs):
    # The three installed comparisons differ on the two-NULL branch and
    # the fallback. Check each with ordinary and STRICT dispatch.
    for line, pair, helper, fn, callee, _, _, strict in programs(binary):
        yield line, pair, helper, fn, callee, strict
        if line != "variant":
            updated = changed(binary, helper[0].replace("immutable", "immutable strict"))
            yield line, pair, updated, fn, callee, True
    large = pairs[EXP, 265][0].replace(",0)", ",2147483647)").replace(", 0)", ", 2147483647)")
    yield "boundary", pairs[EXP, 165], changed(binary, large), "myintne", "myinteq", False


def workloads(binary, pairs):
    binary_meta = dict(type="myint", representation="binary-int4")
    yield "identity", pairs[CUSTOM, 26], "func_int_custom", "identity", [
        dict(type="int_custom", representation="binary-int4")] * 2, None
    for labels in (["red", "orange", "yellow", "green", "blue", "purple"], ["only"],
                   ["", "ç", "one two", "a" * 63], []):
        yield "enum", pairs[ENUM, 238], "echo_me", "enum", [
            dict(type="rainbow", representation="enum", labels=labels)] * 2, None
    for line in (155, 228, 265):
        key = EXP, line
        fn, _, rule = TARGETS[key]
        yield line, pairs[key], fn, rule, [binary_meta] * 2, None
    for line, pair, helper, fn, callee, strict in helpers(binary, pairs):
        metadata = [dict(binary_meta, definition=definition) for definition in helper]
        yield line, pair, fn, "negate", metadata, dict(function=callee, strict=strict)


def concrete(db, sql, fn, rule, meta):
    if rule == "enum":
        # All the labels are fixed test literals without apostrophes.
        labels = meta["labels"]
        db.execute("DROP TYPE rainbow")
        db.execute("CREATE TYPE rainbow AS ENUM (" + ",".join("'" + s + "'" for s in labels) + ")")
    if rule == "negate":
        db.execute(meta["definition"])
    db.execute(sql)
    if rule == "identity":
        for n in VALUES:
            raw, = db.execute("SELECT func_int_custom(%s::text::int_custom)::text", [n]).fetchone()
            yield [n], None if raw is None else int(raw)
    elif rule == "enum":
        for label in [None, *meta["labels"]]:
            yield [label], db.execute("SELECT echo_me(%s::rainbow)", [label]).fetchone()[0]
    else:
        for x, y in product(VALUES, repeat=2):
            query = f"SELECT {fn}(%s::int::myint,%s::int::myint)"
            yield [x, y], db.execute(query, [x, y]).fetchone()[0]


def expected(rule, name, info, matches):
    out = dict(type=name, rule=rule, sqlstate="00000")
    unique = list(dict.fromkeys(answer for _, answer in matches))
    if rule == "identity":
        require(all(values[0] == result for values, result in matches), matches)
        endpoints = [n for n in unique if n is not None]
        out["allowsNull"] = None in unique
        out["integerRange"] = [min(endpoints), max(endpoints)] if endpoints else []
    elif rule == "enum":
        out["values"] = unique
    else:
        out["values"] = [v for v in (None, False, True) if v in unique]
        if info is not None:
            out["helper"] = info
    return out


def exercise(args, db, path, pairs):
    counts = Counter()
    observations = []
    db.execute(SETUP)
    for label, pair, fn, rule, metadata, info in workloads(args.binary, pairs):
        runs = []
        for sql, meta in zip(pair, metadata, strict=True):
            with db.transaction(force_rollback=True):
                runs.append(list(concrete(db, sql, fn, rule, meta)))
        require(runs[0] == runs[1], (pair, metadata, runs))
        arity = len(runs[0][0][0])
        for flags in [None, *product((False, True), repeat=arity)]:
            matches = [(v, result) for v, result in runs[0]
                       if flags is None or tuple(x is None for x in v) == flags]
            want = expected(rule, metadata[0]["type"], info, matches) if matches else None
            results = [check(args, path, sql, snapshot(meta, flags), want)
                       for sql, meta in zip(pair, metadata, strict=True)]
            require(results[0] == results[1], (pair, metadata, flags, results))
            if want is None:
                require(rule == "enum" and metadata[0]["labels"] == [] and flags == (False,), metadata)
                counts["guard"] += 1
            else:
                counts[rule] += 1
                observations.append([label, pair, metadata, flags, matches, want])
    return counts, digest(encoded(observations))


def guards(args, path, pairs):
    meta = dict(type="myint", representation="binary-int4")
    helper = pairs[EXP, 155][0]
    compare = pairs[EXP, 155]
    wrapper = pairs[EXP, 165]
    enum = pairs[ENUM, 238]
    bad = [(compare, snapshot(meta, flags)) for flags in ([], [True], [False, 1], [None, False], [False] * 3)]
    bad.extend((compare, dict(snapshot(meta, None), **extra)) for extra in (
        dict(routineInvocationArguments=[]), dict(routineInvocationArguments=[1]), dict(extra=True)))
    bad.extend((compare, snapshot(dict(meta, **extra), None)) for extra in (
        dict(type="wrong"), dict(representation="enum"), dict(function="myinteq")))
    bad.extend((wrapper, snapshot(dict(meta, **extra), None)) for extra in (
        {}, dict(definition=helper, result=False), dict(function="myinteq", arguments=[None, 0], result=True),
        dict(definition=helper.replace("myinteq", "absent")), dict(definition=helper + " SELECT 1;"),
        dict(definition=helper.replace("immutable", "stable"))))
    bad.extend((enum, snapshot(dict(type="rainbow", representation="enum", labels=labels), None))
               for labels in (["red", "red"], ["é" * 32], [1]))
    for pair, env in bad:
        for sql in pair:
            check(args, path, sql, env, None)
    return len(bad)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true", help="Require the old unsupported decisions")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        pairs = sources(args.binary)
        path = Path(root) / "schema.json"
        counts, pin = exercise(args, db, path, pairs)
        counts["guard"] += guards(args, path, pairs)
    require(pin == PIN and counts == {"identity": 3, "enum": 11, "integer-equality": 15,
                                      "negate": 45, "guard": 21}, (pin, counts))
    print("PL/pgSQL scalar planning", dict(counts), pin)


if __name__ == "__main__":
    main()
