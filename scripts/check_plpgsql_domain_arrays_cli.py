#!/usr/bin/env python3
"""Check array-valued domain predicates in PostgreSQL 16.15 programs and calls."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import typed as render
from check_plpgsql_domain_calls_cli import HI, LO, PROGRAMS, TYPES, programs
from check_plpgsql_domain_choices_cli import binding, check, helper
from check_plpgsql_domain_expressions_cli import native
from check_plpgsql_resolved_locals_cli import sources
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require


ARRAY_CHECKS = [
    "1 = ANY(VALUE)", "0 < ALL(VALUE)", "VALUE[1] <= ALL(VALUE)", "1 <> ALL(VALUE)",
    "2 >= SOME(VALUE)", "(0 = ANY(VALUE)) IS UNKNOWN", "NULL::integer > ALL(VALUE)",
    "VALUE = ARRAY[1,NULL::integer]", "VALUE <> ARRAY[1,2]", "VALUE < ARRAY[1,NULL::integer]",
    "VALUE > ARRAY[1]", "VALUE >= ARRAY[1,1]", "VALUE <= ARRAY[-2147483648,2147483647]",
    "VALUE IS NOT DISTINCT FROM ARRAY[1,2]", "VALUE IS DISTINCT FROM ARRAY[1,2]",
    "VALUE @> VALUE", "VALUE @> ARRAY[1,1]", "VALUE <@ ARRAY[-1,0,1,2]",
    "VALUE && ARRAY[0,-1,NULL]", "VALUE && ARRAY[NULL::integer]",
    "array_position(VALUE,NULL) IS NULL", "array_position(VALUE,VALUE[1]) = 1",
    "array_position(VALUE,1,2) IS NOT NULL", "array_position(VALUE,1,-1) = 1",
    "array_positions(VALUE,NULL) = ARRAY[]::integer[]",
    "array_positions(VALUE,1) && ARRAY[2]", "array_remove(VALUE,NULL) = VALUE",
    "array_replace(VALUE,NULL,0) <@ ARRAY[0,1,2]",
    "array_append(VALUE,VALUE[1]) = array_prepend(VALUE[2],VALUE)",
    helper(1007, "val && ARRAY[1,NULL] OR $1 = ARRAY[]::integer[]"),
    helper(1007, "array_position(val,NULL,2) IS NULL AND val[2] >= ALL($1)"),
    helper(1007, "array_remove(val,NULL) @> $1").replace("IMMUTABLE", "IMMUTABLE STRICT"),
    helper(1007, "array_positions($1,val[1]) @> ARRAY[1]"),
]
SCALAR_CHECKS = [
    "ARRAY[VALUE] @> ARRAY[VALUE]", "ARRAY[VALUE,1] < ARRAY[1,2]",
    "ARRAY[VALUE,VALUE] && ARRAY[1,2]", "ARRAY[VALUE] IS DISTINCT FROM ARRAY[0]",
    "ARRAY[VALUE] = ARRAY[NULL::integer]", "ARRAY[VALUE] <@ ARRAY[1,0]",
    "VALUE = ALL(ARRAY[]::integer[])",
    helper(23, "ARRAY[val] <> ARRAY[NULL::integer] OR ARRAY[$1] <@ ARRAY[1,2]"),
]
TRIPLES = [
    (1, 2, 0), (1, 1, 2), (0, 0, 0), (1, 2, 1), (-1, 2, 1), (2, 1, -1), (1, None, 0),
    (None, 1, 2), (None, None, None), (1, 2, None), (LO, HI, 1), (HI, LO, 0),
]
INTEGERS = [None, LO, -1, 0, 1, 2, HI]
PAIRS = [[None, []], [None, None], [[], []], [[], [None]], [[None], [None]],
         [[1, None], [1, None]], [[1, None], [1, 2]], [[LO], [HI]], [[1], [1, 2]]]
# Local writes are indexed from zero for implicit initialization and from
# one for explicit initialization. Run each conversion on the native domain
# separately to locate the first failure independently of the Lean trace.
INLINE = {
    4350: (23, 0, [None, 1]), 4357: (23, 1, [1, 0]),
    4372: (1007, 0, [None, [1], [1, 2]]), 4380: (1007, 1, [[1], [0, 1]]),
}
PIN = "1cb10f6c116ea08bb8500ef6243c6a24b3c8d6be7a09f99b1b356bb2faf942b7"


def local_result(db, name, oid, result, start, writes, inline):
    state = None
    failed = None
    for slot, value in enumerate(writes, start):
        probe = native(db, f"SELECT %s::{TYPES[oid]}::{name}", [value])
        if probe["sqlstate"] != "00000":
            state, failed = probe["sqlstate"], slot
            break
    require(result["sqlstate"] == (state or "00000"), (name, writes, result, state, failed))
    value = result.get("result")
    return dict(stage="inline-entry" if inline else "function-invocation", type=name,
                rule="domain-expressions" if inline else "ordered-cell",
                sqlstate=state, value=str(value) if value is not None else None, failedWrite=failed)


def contexts(op):
    if op == "array-equality":
        return PAIRS
    if op == "array-local":
        return [list(x) for x in dict.fromkeys(v[:2] for v in TRIPLES)]
    if op == "overwrite-cell":
        return [list(v) for v in TRIPLES]
    return [[v] for v in INTEGERS]


def native_run(db, text, name, oid, expr, op, fn, line):
    desc = binding(db, name, oid, expr)
    if op == "inline":
        actual = native(db, text, None, inline=True)
        _, start, writes = INLINE[line]
        return desc, [(None, local_result(db, name, oid, actual, start, writes, True))]
    db.execute(text)
    rows = []
    for values in contexts(op):
        # A call taking domains is not reached if either argument cannot
        # be cast. Such cases control the input guard and are not decisions.
        typ = name if op == "array-equality" else "integer"
        sql = f"SELECT to_json({fn}(" + ",".join("%s::" + typ for _ in values) + "))"
        actual = native(db, sql, values)
        if op == "array-equality" and actual["sqlstate"] != "00000":
            require(actual["sqlstate"] == "23514" and any(
                native(db, f"SELECT %s::integer[]::{name}", [v])["sqlstate"] == "23514"
                for v in values), (values, desc, actual))
            expected = None
        elif op == "ordered-cell":
            expected = local_result(db, name, oid, actual, 1, [[1, 2], [1, values[0]]], False)
        else:
            expected = dict(domain=name, baseOid=oid, operation=op, **actual)
        rows.append((values, expected))
    return desc, rows


def blocks(binary):
    for src, line, *pair in programs(binary):
        fn, name, oid, op = PROGRAMS[Path(src).name, line]
        if op in ("array-local", "overwrite-cell", "integer-local", "array-equality"):
            yield line, pair, name, oid, op, fn
    pinned = sources()
    for line in [709, *INLINE]:
        pair = [pinned[line], render(binary, pinned[line])["canonical"]]
        if line == 709:
            yield line, pair, "orderedpair", 1007, "ordered-cell", "array_elem_check"
        else:
            oid = INLINE[line][0]
            name = "plpgsql_arr_domain" if oid == 1007 else "plpgsql_domain"
            yield line, pair, name, oid, "inline", None


def replay(args, db, path):
    states = Counter()
    observations = []
    unreachable = 0
    for line, pair, name, oid, op, fn in blocks(args.binary):
        for expr in ARRAY_CHECKS if oid == 1007 else SCALAR_CHECKS:
            runs = []
            for text in pair:
                with db.transaction(force_rollback=True):
                    runs.append(native_run(db, text, name, oid, expr, op, fn, line))
            require(runs[0] == runs[1], (pair, expr, runs))
            desc, rows = runs[0]
            for vals, expected in rows:
                env = dict(tables=[], plpgsqlLocalBinding=desc)
                if vals is not None:
                    env["routineInvocationArguments"] = vals
                check(args, path, pair, env, expected, inline=op == "inline", local=op == "ordered-cell")
                observations.append([line, pair, env, expected])
                if expected is None:
                    unreachable += 1
                else:
                    states[op, expected["sqlstate"] or "00000"] += 1
    return states, unreachable, digest(encoded(observations))


def guards(args, path):
    _, pair, name, oid, _, _ = next(b for b in blocks(args.binary) if b[0] == 226)
    bad = ["VALUE && ARRAY[NULL]", "VALUE @> ARRAY[]", "VALUE && ARRAY[bad(VALUE)]",
           "VALUE = ARRAY[ARRAY[1]]", "VALUE = ANY(ARRAY[ARRAY[1]])", "VALUE < ARRAY[2147483648]",
           "ARRAY[NULL::text] @> VALUE", "VALUE = val", "unknown.array_position(VALUE,1) = 1",
           "array_position(VALUE,1,NULL::integer) IS NULL", "array_position(VALUE, VALUE) IS NULL",
           "array_remove(VALUE,bad(VALUE)) = VALUE", "VALUE[1] > ALL(unbound)",
           helper(23, "ARRAY[val] && ARRAY[1]"), helper(1007, "ARRAY[1] && $2")]
    for text in bad:
        desc = dict(schema="public", layers=[name], baseOid=oid, typmod=-1, checks=[text],
                    notNull=False, default=None)
        check(args, path, pair, dict(tables=[], plpgsqlLocalBinding=desc, routineInvocationArguments=[1, 2]), None)
    return len(bad)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true", help="Require every counted case to be deferred")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "schema.json"
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        states, unreachable, pin = replay(args, db, path)
        controls = guards(args, path)
    require(pin == PIN and unreachable == 135 and controls == 15 and sum(states.values()) == 1313,
            (states, unreachable, controls, pin))
    print(sum(states.values()), "PL/pgSQL domain array comparisons", dict(states),
          "input guard refusals", unreachable, "other guards", controls)


if __name__ == "__main__":
    main()
