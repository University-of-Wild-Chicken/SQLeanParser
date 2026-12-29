#!/usr/bin/env python3
"""Replay catalog CHECK expressions on installed PL/pgSQL domains in PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_domain_calls_cli import PROGRAMS, TYPES, LO, HI, programs, check
from check_plpgsql_resolved_locals_cli import domain as description, sources, verify
from check_postgresql_grammar_cli import require
from check_procedure_call_cli import canonical


def contexts(op, name, oid):
    if op == "array-equality":
        return [name, name], [
            (False, ["cardinality(VALUE) <= 2", "VALUE[3] IS NULL"], [
                [None, []], [[], []], [[None], [None]], [[1, None], [1, 2]], [[LO, HI], [LO, HI]]]),
            (True, ["array_length(VALUE,1) = 2"], [
                [[], []], [[None, 2], [None, 2]], [[1, 2], [1, 3]]]),
        ]
    if name == "pos_int":
        # Only domain-admitted arguments enter the body. The initial value,
        # assignment, subtraction and return can each fail independently.
        return [name], [
            (False, ["VALUE >= -2", "VALUE <= 10"], [[None], [-2], [-1], [0], [1], [3], [10]]),
            (True, ["VALUE > 1"], [[2], [3], [HI]]),
            (False, ["VALUE <> 3"], [[None], [LO], [LO+1], [0], [4], [5], [6]]),
            (True, ["VALUE >= 0", "VALUE <> 2"], [[0], [1], [3], [4], [HI]]),
        ]
    if oid == 25:
        vals = [[v] for v in [None, "", "a", "abc", "forbidden", "à雪", "雪雪", "a'b"]]
        return ["text"], [
            (False, ["VALUE <> 'a''b'", "length(VALUE) BETWEEN 1 AND 3"], vals),
            (False, ["VALUE IS NULL OR octet_length(VALUE) <= 5"], vals),
            (True, ["'forbidden' <> VALUE", "char_length(VALUE) <> 1"], vals),
            (False, ["VALUE = 'a' OR VALUE = 'abc'"], vals),
            (False, ["VALUE NOT IN ('forbidden','abc')"], vals),
        ]
    if oid == 23:
        vals = [[v] for v in [None, LO, -2, -1, 0, 1, 2, HI]]
        return ["integer"], [
            (False, ["VALUE BETWEEN -1 AND 1", "VALUE <> 0"], vals),
            (False, ["VALUE IN (-1,1,2)"], vals),
            (False, ["VALUE NOT IN (0,1,NULL::integer)"], vals),
            (False, ["VALUE IS NULL OR NOT (VALUE > 1 AND 10 >= VALUE)"], vals),
            (False, ["VALUE IS DISTINCT FROM 1", "VALUE IS DISTINCT FROM 2"], vals),
            (False, ["VALUE IS NOT NULL"], vals[:2]),
            (True, ["VALUE > 0 OR VALUE IS NULL"], vals[:2]),
        ]
    n = 2 if op == "array-local" else 3
    cases = [[1, 2, 3], [1, 1, 3], [1, 2, 0], [2, 1, 3], [3, 2, 1], [None, 1, 2],
             [2, None, 1], [1, 2, None], [None, None, None], [LO, HI, 1]]
    vals = [list(row) for row in dict.fromkeys(tuple(v[:n]) for v in cases)]
    return ["integer"] * n, [
        (False, ["VALUE[1] <= VALUE[2]", "cardinality(VALUE) = 2"], vals),
        (False, ["VALUE[1] IS DISTINCT FROM VALUE[2]"], vals),
        (False, ["VALUE[2] = ANY (ARRAY[1,2,3])"], vals),
        (False, ["VALUE IS NULL OR (VALUE[2] IS NOT NULL AND VALUE[2] >= 1)"], vals),
        (False, ["VALUE[0] IS NULL AND VALUE[3] IS NULL", "VALUE[2] NOT BETWEEN 0 AND 1"], vals),
        (True, ["VALUE[1] <> VALUE[2]"], vals[:2]),
    ]


def install(db, name, oid, nn, checks):
    ddl = f"CREATE DOMAIN {name} AS {TYPES[oid]}" + (" NOT NULL" if nn else "")
    db.execute(ddl + "".join(f" CHECK ({predicate})" for predicate in checks))
    observed = db.execute("""
        SELECT t.typbasetype, t.typnotnull, array_agg(pg_get_expr(c.conbin, 0) ORDER BY c.conname)
        FROM pg_type t JOIN pg_constraint c ON t.oid = c.contypid
        WHERE t.oid = %s::regtype AND c.contype = 'c'
        GROUP BY t.typbasetype, t.typnotnull
    """, (name,)).fetchone()
    base, not_null, forms = observed
    require((base, not_null, len(forms)) == (oid, nn, len(checks)), (observed, checks))
    return dict(description([name], oid, checks=forms), notNull=nn)


def native(db, sql, args, *, inline=False):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            cursor = db.execute(sql, args)
            value = None if inline else cursor.fetchone()[0]
        except psycopg.Error as exc:
            require(exc.sqlstate in {"23502", "23514", "22003"}, (sql, args, exc))
            return dict(sqlstate=exc.sqlstate)
    return dict(sqlstate="00000", result=value)


def calls(db, path, pairs, validate=check):
    totals = Counter()
    for src, line, *forms in pairs:
        fn, name, oid, op = PROGRAMS[Path(src).name, line]
        types, rows = contexts(op, name, oid)
        query = "SELECT to_json(" + fn + "(" + ",".join("%s::" + t for t in types) + "))"
        for nn, checks, inputs in rows:
            observations = []
            for text in forms:
                with db.transaction(force_rollback=True):
                    binding = install(db, name, oid, nn, checks)
                    db.execute(text)
                    runs = []
                    for args in inputs:
                        actual = native(db, query, args)
                        env = dict(tables=[], plpgsqlLocalBinding=binding, routineInvocationArguments=args)
                        expected = dict(domain=name, baseOid=oid, operation=op, **actual)
                        runs.append((actual, validate(text, path, env, op, "call", expected)))
                    observations.append(runs)
            require(observations[0] == observations[1], (name, line, checks))
            totals.update(actual["sqlstate"] for actual, _ in observations[0])
    return totals


def local_cases():
    # The inline bodies assign 1, overwrite 1 with 0, append 2 to [1],
    # and prepend 0 to [1]. Implicit initialization has position zero.
    for line, name, oid in [(4350, "plpgsql_domain", 23), (4357, "plpgsql_domain", 23),
                            (4372, "plpgsql_arr_domain", 1007), (4380, "plpgsql_arr_domain", 1007)]:
        implicit = line in (4350, 4372)
        body = "VALUE" if oid == 23 else "VALUE[1]"
        for nn, checks, failure in [
            (False, [body + " > 0"], None if implicit else 2),
            (False, [body + " <= 0"], 1),
            (False, ["VALUE IS NOT NULL"], 0 if implicit else None),
            (True, [body + " >= 0"], 0 if implicit else None),
        ]:
            yield line, name, oid, nn, checks, None, failure
        if oid == 1007:
            yield line, name, oid, False, ["cardinality(VALUE) < 2"], None, 2
            yield line, name, oid, False, ["VALUE[2] <> 2"], None, 2 if implicit else None
    for checks, first in [(["VALUE[1] < VALUE[2]", "VALUE[2] < 4"], False),
                          (["VALUE[2] > 2"], True)]:
        for arg in (None, 0, 1, 2, 3, 4):
            failed = 1 if first else 2 if arg is not None and not 1 < arg < 4 else None
            yield 709, "orderedpair", 1007, False, checks, [arg], failed


def locals_replay(db, path, src, validate=verify):
    totals = Counter()
    for line, name, oid, nn, checks, args, failed in local_cases():
        inline = args is None
        state = ("23502" if nn else "23514") if failed is not None else None
        for text in (src[line], canonical(src[line])):
            with db.transaction(force_rollback=True):
                env = dict(tables=[], plpgsqlLocalBinding=install(db, name, oid, nn, checks))
                if inline:
                    actual = native(db, text, None, inline=True)
                else:
                    env["routineInvocationArguments"] = args
                    db.execute(text)
                    actual = native(db, "SELECT array_elem_check(%s::integer)", args)
                require(actual["sqlstate"] == (state or "00000"), (text, env, actual, failed))
                value = actual.get("result")
                expected = dict(stage="inline-entry" if inline else "function-invocation",
                                type=name, rule="domain-expressions" if inline else "ordered-cell",
                                sqlstate=state, value=None if value is None else str(value), failedWrite=failed)
                validate(path, text, env, expected)
        totals[state or "00000"] += 1
    return totals


def helpers(db, path, src, validate=verify):
    totals = Counter()
    for line in (4350, 4357, 4372, 4380):
        array = line >= 4372
        name = "plpgsql_arr_domain" if array else "plpgsql_domain"
        oid = 1007 if array else 23
        typ = TYPES[oid]
        cases = [
            ("val IS NOT NULL", 0 if line in (4350, 4372) else None),
            ("(val IS NULL OR $1 BETWEEN 1 AND 2)", 2 if line == 4357 else None),
            ("NOT (val >= 0 AND val < 2)", 1),
            ("$1 IS DISTINCT FROM 1", 1),
        ] if not array else [
            ("val IS NULL OR cardinality($1) = 1", 2),
            ("$1[2] IS NULL OR $1[2] <= val[1]", 2),
            ("array_length(val, 1) IS NULL OR array_length($1, 1) <= 2", None),
            ("$1[1] BETWEEN 1 AND 2", 2 if line == 4380 else None),
        ]
        for expression, failed in cases:
            helper = (f"CREATE FUNCTION admit_local(val {typ}) RETURNS boolean LANGUAGE plpgsql "
                      f"IMMUTABLE AS $$ BEGIN RETURN {expression}; END; $$;")
            for text in (src[line], canonical(src[line])):
                with db.transaction(force_rollback=True):
                    db.execute(helper)
                    image = install(db, name, oid, False, ["admit_local(VALUE)", "VALUE IS DISTINCT FROM NULL OR VALUE IS NULL"])
                    # The supplied definition certifies the sole helper call.
                    require(image["checks"][0] == "admit_local(VALUE)", image)
                    image["checks"][0] = helper
                    state = "23514" if failed is not None else None
                    actual = native(db, text, None, inline=True)
                    require(actual["sqlstate"] == (state or "00000"), (expression, text, actual))
                    expected = dict(stage="inline-entry", type=name, rule="domain-expressions",
                                    sqlstate=state, value=None, failedWrite=failed)
                    validate(path, text, dict(tables=[], plpgsqlLocalBinding=image), expected)
            totals[state or "00000"] += 1
    return totals


def helper_guards(path, sql):
    helper = ("CREATE FUNCTION admit_local(val integer) RETURNS boolean LANGUAGE plpgsql "
              "IMMUTABLE AS $$ BEGIN RETURN val BETWEEN 1 AND 2; END; $$;")
    for checks in [[helper, helper], [helper.replace("IMMUTABLE", "VOLATILE")],
                   [helper.replace("val BETWEEN", "$2 BETWEEN")],
                   [helper.replace("integer", "integer[]")],
                   [helper.replace("val BETWEEN", "VALUE BETWEEN")]]:
        binding = description(["plpgsql_domain"], 23, checks=checks)
        for text in (sql, canonical(sql)):
            verify(path, text, dict(tables=[], plpgsqlLocalBinding=binding), None)


def guards(path, pairs):
    for src, line, *forms in pairs:
        _, name, oid, op = PROGRAMS[Path(src).name, line]
        types, rows = contexts(op, name, oid)
        nn, checks, args = rows[0]
        image = dict(description([name], oid, checks=checks), notNull=nn)
        other = "length(VALUE) > 0" if oid != 25 else "cardinality(VALUE) > 0"
        bad = [dict(tables=[], plpgsqlLocalBinding=dict(image, checks=checks + [extra]),
                    routineInvocationArguments=args[0])
               for extra in (other, "VALUE IS NULL OR unknown(VALUE)", "VALUE IS NULL trailing")]
        # A domain parameter has to be admitted before the call starts.
        if types[0] == name:
            inputs = [[1, 2, 3], []] if oid == 1007 else [11]
            bad.append(dict(tables=[], plpgsqlLocalBinding=image, routineInvocationArguments=inputs))
        for text in forms:
            for env in bad:
                check(text, path, env, op, "guard")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "domain.json"
        pairs = programs()
        by_function = calls(db, path, pairs)
        src = sources()
        by_local = locals_replay(db, path, src)
        by_helper = helpers(db, path, src)
        helper_guards(path, src[4350])
        guards(path, pairs)
    require(by_function == {"00000": 174, "23514": 103, "23502": 17, "22003": 2}, by_function)
    require(by_local == {"00000": 10, "23514": 20, "23502": 2}, by_local)
    require(by_helper == {"00000": 5, "23514": 11}, by_helper)
    print("Domain expression calls", dict(by_function), "locals", dict(by_local), "helpers", dict(by_helper))


if __name__ == "__main__":
    main()
