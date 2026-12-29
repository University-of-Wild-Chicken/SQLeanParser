#!/usr/bin/env python3
"""Replay inherited PL/pgSQL domain constraints against PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import typed as render
from check_plpgsql_domain_arrays_cli import INLINE, contexts, local_result
from check_plpgsql_domain_calls_cli import PROGRAMS, TYPES, HI, LO, programs
from check_plpgsql_domain_choices_cli import check, helper
from check_plpgsql_domain_expressions_cli import native
from check_plpgsql_resolved_locals_cli import sources
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require


PIN = "f6c60e316763b60fbb1956de9ecc6cf30ef941de1be6f585e5b3b50b7a513bed"
# Stock base first. Test NULL priority in both directions, including
# CHECKs that would otherwise reject a NULL with a different SQLSTATE.
EMPTY = (False, [])
REQUIRED = (True, [])
PRESENT = (False, ["VALUE IS NOT NULL"])
TESTS = {
    23: ("VALUE > 0", "VALUE < 3", "VALUE <> 2", "val >= 0"),
    25: ("VALUE <> ''", "length(VALUE) <= 2", "VALUE <> 'à'", "octet_length(val) < 4"),
    1007: ("VALUE[1] > 0", "0 < ALL(VALUE)", "VALUE[2] <> 2", "cardinality(val) <= 2"),
}


def profiles(oid):
    a, b, c, predicate = TESTS[oid]
    return [
        [EMPTY, EMPTY], [PRESENT, REQUIRED], [REQUIRED, PRESENT],
        [(False, [a]), (False, [b])], [(False, [c]), EMPTY, (False, [a])],
        [(False, [helper(oid, predicate)]), (False, [a, b]), (False, [c])],
        [(False, [a]), REQUIRED, (False, [b])],
    ]


def install(db, target, oid, layers):
    base, parent = TYPES[oid], oid
    desc = []
    for i, (nn, checks) in enumerate(layers):
        name = target if i == len(layers) - 1 else f"sqlean_base_{i}"
        sql = f"CREATE DOMAIN {name} AS {base}" + (" NOT NULL" if nn else "")
        for expr in checks:
            if expr.startswith("CREATE FUNCTION"):
                db.execute(expr)
                expr = "admit_domain(VALUE)"
            sql += f" CHECK ({expr})"
        db.execute(sql)
        current, base_oid, required, default, mod, forms = db.execute("""
            SELECT t.oid, t.typbasetype, t.typnotnull, t.typdefault, t.typtypmod,
                   ARRAY(SELECT pg_get_expr(c.conbin, 0) FROM pg_constraint c
                         WHERE c.contypid = t.oid AND c.contype = 'c' ORDER BY c.conname)
            FROM pg_type t WHERE t.oid = %s::regtype""", [name]).fetchone()
        require((base_oid, required, default, mod, len(forms)) == (parent, nn, None, -1, len(checks)), sql)
        if checks and checks[0].startswith("CREATE FUNCTION"):
            require(forms == ["admit_domain(VALUE)"], forms)
            forms = checks
        desc.append(dict(name=name, notNull=required, checks=forms, default=default))
        base, parent = name, current
    return dict(schema="public", layers=desc[::-1], baseOid=oid, typmod=-1)


def blocks(binary):
    for src, line, *pair in programs(binary):
        fn, name, oid, op = PROGRAMS[Path(src).name, line]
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


def native_run(db, text, line, name, oid, op, fn):
    if op == "inline":
        actual = native(db, text, None, inline=True)
        _, start, writes = INLINE[line]
        return [(None, local_result(db, name, oid, actual, start, writes, True))]
    db.execute(text)
    values = contexts(op)
    if oid == 25:
        values = [[v] for v in (None, "", "a", "à", "à雪", "abc")]
    if name == "pos_int":
        values = [[v] for v in (None, LO, LO + 1, 0, 1, 2, 3, HI)]
    takes_domain = name == "pos_int" or op == "array-equality"
    typ = TYPES[oid] + "::" + name if takes_domain else ("text" if oid == 25 else "integer")
    rows = []
    for args in values:
        sql = f"SELECT to_json({fn}(" + ",".join("%s::" + typ for _ in args) + "))"
        actual = native(db, sql, args)
        # Reject non-domain inputs before the function is entered. A failure
        # inside the function can have the same code, so test the casts too.
        if takes_domain and any(native(db, f"SELECT %s::{typ}", [v])["sqlstate"] != "00000" for v in args):
            require(actual["sqlstate"] in ["23502", "23514"], actual)
            expected = None
        elif op == "ordered-cell":
            expected = local_result(db, name, oid, actual, 1, [[1, 2], [1, args[0]]], False)
        else:
            expected = dict(domain=name, baseOid=oid, operation=op, **actual)
        rows.append((args, expected))
    return rows


def replay(args, db, path):
    states = Counter()
    observations = []
    unreachable = 0
    for line, pair, name, oid, op, fn in blocks(args.binary):
        for layers in profiles(oid):
            runs = []
            for text in pair:
                with db.transaction(force_rollback=True):
                    desc = install(db, name, oid, layers)
                    runs.append((desc, native_run(db, text, line, name, oid, op, fn)))
            require(runs[0] == runs[1], (pair, layers, runs))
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
                    states[expected["sqlstate"] or "00000"] += 1
    return states, unreachable, digest(encoded(observations))


def guards(args, path):
    _, pair, name, oid, _, _ = next(b for b in blocks(args.binary) if b[0] == 728)
    child = dict(name=name, notNull=False, checks=["VALUE > 0"], default=None)
    parent = dict(child, name="sqlean_parent")
    desc = dict(schema="public", layers=[child, parent], baseOid=oid, typmod=-1)
    fn = helper(oid, "val > 0")
    bad = [dict(desc, layers=ls) for ls in [
        [], [parent, child], [child, parent, child], [child, dict(parent, name="int4")],
        [child, dict(parent, default=1)], [child, dict(parent, checks=["CURRENT_USER IS NULL"])],
        [child, dict(parent, checks=["VALUE::text = '1'"])], [child, dict(parent, schema="public")],
        [dict(child, checks=[fn]), dict(parent, checks=[fn])], [child, name],
        [child, {k: v for k, v in parent.items() if k != "checks"}],
    ]]
    bad += [dict(desc, schema="other"), dict(desc, baseOid=25), dict(desc, typmod=1),
            dict(desc, checks=[])]
    for binding in bad:
        check(args, path, pair, dict(tables=[], plpgsqlLocalBinding=binding, routineInvocationArguments=[1]), None)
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
    require(pin == PIN and controls == 15 and unreachable == 83 and sum(states.values()) == 519,
            (states, unreachable, controls, pin))
    print(sum(states.values()), "PL/pgSQL inherited domain inputs", dict(states),
          "input guard refusals", unreachable, "other guards", controls, "sha256", pin)


if __name__ == "__main__":
    main()
