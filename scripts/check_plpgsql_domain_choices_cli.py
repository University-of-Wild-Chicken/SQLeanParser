#!/usr/bin/env python3
"""Replay domain choices and installed PL/pgSQL CHECK helpers against PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import typed as render
from check_plpgsql_domain_calls_cli import PROGRAMS, TYPES, LO, HI, programs
from check_plpgsql_domain_expressions_cli import install, native
from check_plpgsql_resolved_locals_cli import sources
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


def helper(oid, expr):
    return (f"CREATE FUNCTION admit_domain(val {TYPES[oid]}) RETURNS boolean "
            f"LANGUAGE plpgsql IMMUTABLE AS $$ BEGIN RETURN {expr}; END; $$;")


def examples(domain, oid, op, src):
    """Only domain-admitted values enter functions with domain parameters."""
    if op == "array-equality":
        vals = [[None, []], [[], []], [[None], [None]], [[1, None], [1, 2]], [[1], [1, None]]]
        return [domain, domain], [
            ("COALESCE(array_upper(VALUE,1),0) <= 2", vals),
            ("array_ndims(VALUE) IS NOT DISTINCT FROM 1", vals[2:]),
            (src[4366], vals),
        ]
    if domain == "pos_int":
        admitted = [[None], [1], [2], [3], [HI]]
        return [domain], [
            ("COALESCE(NULLIF(VALUE,0),1) > 0", [*admitted, [0]]),
            ("LEAST(VALUE,2) > 0", admitted),
            ("(VALUE > 0) IS TRUE", admitted[1:]),
            ("GREATEST(NULLIF(VALUE,1),2) <> 3", [[None], [LO], [LO+1], [0], [1], [4], [5], [HI]]),
            (src[4344], admitted),
            (helper(23, "(val > 0) IS TRUE").replace("IMMUTABLE", "STRICT IMMUTABLE"), admitted),
        ]
    if oid == 25:
        rows = [[v] for v in (None, "", "a", "a'b", "à", "à雪", "abc")]
        return ["text"], [(expr, rows) for expr in [
            "VALUE IS DISTINCT FROM 'a''b'", "'à' IS NOT DISTINCT FROM VALUE",
            "CASE WHEN VALUE IS NULL THEN FALSE ELSE length(VALUE) > 1 END",
            "VALUE IS DISTINCT FROM NULL::text", "LEAST(length(VALUE),octet_length(VALUE)) = 1",
            "(length(VALUE) > 1) IS NOT FALSE", "COALESCE(NULLIF(length(VALUE),1),2) BETWEEN 1 AND 2",
            helper(25, "val IS DISTINCT FROM 'à' AND (length($1) > 0) IS NOT FALSE"),
            helper(25, "val IS NOT NULL").replace("IMMUTABLE", "IMMUTABLE RETURNS NULL ON NULL INPUT"),
        ]]
    if oid == 23:
        rows = [[v] for v in (None, LO, -1, 0, 1, 2, HI)]
        return ["integer"], [(expr, rows) for expr in [
            "COALESCE(NULLIF(VALUE, 0), 1, 2) > 0", "NULLIF(VALUE, NULL::integer) IS DISTINCT FROM 2",
            "GREATEST(VALUE, NULL::integer, -1) <= 1", "LEAST(2,VALUE) <> 0",
            "(VALUE = 0) IS NOT TRUE", "(VALUE = 0) IS UNKNOWN", "(VALUE = 0) IS NULL",
            "FALSE", "COALESCE(VALUE > 0, TRUE)", "NULLIF(VALUE = 0, FALSE)",
            "CASE WHEN VALUE = 0 THEN NULL::boolean WHEN VALUE < 1 THEN FALSE ELSE TRUE END",
            "CASE WHEN VALUE = 0 THEN FALSE END", src[4344],
            helper(23, "COALESCE(NULLIF($1,1),val,2) >= 1"),
            helper(23, "val IS NOT NULL").replace("IMMUTABLE", "IMMUTABLE CALLED ON NULL INPUT"),
        ]]
    n = 2 if op == "array-local" else 3
    cases = [(1, 2, 0), (3, 1, 2), (None, 1, 3), (1, None, 2), (1, 2, None),
             (0, None, -1), (None, None, None), (HI, LO, 1)]
    rows = [list(row) for row in dict.fromkeys(values[:n] for values in cases)]
    return ["integer"] * n, [(expr, rows) for expr in [
        "GREATEST(VALUE[1], VALUE[2]) <= 2", "COALESCE(VALUE[2], VALUE[1], 1) > 0",
        "NULLIF(VALUE[2], VALUE[1]) IS DISTINCT FROM 1", "array_ndims(VALUE) = 1",
        "array_lower(VALUE,1) = 1 AND array_upper(VALUE,1) = 2 AND array_length(VALUE,2) IS NULL",
        "(VALUE[1] > VALUE[2]) IS FALSE", src[4366],
        "CASE WHEN VALUE[1] IS NULL THEN TRUE ELSE COALESCE(VALUE[2] > VALUE[1], FALSE) END",
        helper(1007, "COALESCE(val[2], $1[1], 1) > 0"),
        helper(1007, "val[1] IS NOT NULL").replace("IMMUTABLE", "IMMUTABLE STRICT"),
    ]]


def binding(db, name, oid, expr):
    # Install the exact predicate before substituting its declaration for
    # the deparsed CHECK call. Keep a separate direct check in the snapshot.
    if not expr.lower().startswith("create function"):
        return install(db, name, oid, False, [expr])
    db.execute(expr)
    fn = expr.split("(", 1)[0].split()[-1]
    desc = install(db, name, oid, False, [fn + "(VALUE)", "VALUE IS NULL OR VALUE IS NOT NULL"])
    require(desc["checks"][0] == fn + "(VALUE)", desc)
    desc["checks"][0] = expr
    return desc


def check(args, path, pair, env, expected, inline=False, *, local=False):
    left, right = typed(args.binary, path, pair, env)
    if inline:
        # The typed endpoint also carries the original body spelling.
        for doc in (left, right):
            require(doc["static"]["inlineCompilation"].pop("source"), doc)
    require(left["ast"] == right["ast"] and left["static"] == right["static"], (pair, env))
    want = None if args.baseline else expected
    for sql in pair:
        for tier, ok, bad in [("contract", "valid", "invalid"), ("checked", "checked", "rejected")]:
            body = assurance(args.binary, sql, tier, path)
            if not inline:
                registration = body.pop("creationAssurance")
                require(registration["status"] == "unsupported" and body["stage"] == "plpgsql-body", body)
            if want is None:
                require(body["status"] == "unsupported" and
                        not {"domainInvocation", "resolvedLocal"}.intersection(body), (sql, env, body))
            else:
                state = want["sqlstate"]
                failed = state not in ("00000", None)
                field = "resolvedLocal" if inline or local else "domainInvocation"
                require(body["status"] == (bad if failed else ok) and body["externalConditions"] and
                        body.get(field) == want, (sql, env, want, body))
                if failed:
                    require(body["diagnostic"]["code"] == "postgresql." + state, body)
            if tier == "contract":
                if inline:
                    compilation = left["static"]["inlineCompilation"]
                    require(compilation["status"] == "unsupported" and
                            left["static"] == dict(body, inlineCompilation=compilation), body)
                else:
                    require(left["static"] == dict(registration, bodyAssurance=body), body)


def call_replay(args, path, db, src):
    totals = Counter()
    for file, line, *pair in programs(args.binary):
        fn, name, oid, op = PROGRAMS[Path(file).name, line]
        types, rows = examples(name, oid, op, src)
        query = "SELECT to_json(" + fn + "(" + ",".join("%s::" + t for t in types) + "))"
        for expr, inputs in rows:
            outcomes = []
            for text in pair:
                with db.transaction(force_rollback=True):
                    desc = binding(db, name, oid, expr)
                    db.execute(text)
                    outcomes.append((desc, [native(db, query, vals) for vals in inputs]))
            require(outcomes[0] == outcomes[1], (name, line, expr))
            image, observations = outcomes[0]
            for vals, result in zip(inputs, observations, strict=True):
                env = dict(tables=[], plpgsqlLocalBinding=image, routineInvocationArguments=vals)
                check(args, path, pair, env, dict(domain=name, baseOid=oid, operation=op, **result))
                group = "helper" if expr.lower().startswith("create function") else "direct"
                totals[group, result["sqlstate"]] += 1
    return totals


def inline_replay(args, path, db, src):
    totals = Counter()
    for line in (4350, 4357, 4372, 4380):
        array = line >= 4372
        name = "plpgsql_arr_domain" if array else "plpgsql_domain"
        oid = 1007 if array else 23
        pair = [src[line], render(args.binary, src[line])["canonical"]]
        # Implicit NULL initialization is position zero. Explicit
        # initializers and assignments count from one.
        cases = [
            ("COALESCE(VALUE,0) > 0", 0 if line == 4350 else 2),
            ("LEAST(VALUE,2) <= 1", 0 if line == 4350 else None),
            ("(VALUE = 1) IS NOT FALSE", None if line == 4350 else 2),
            (helper(23, "COALESCE(NULLIF($1,1),val,1) = 1"), None if line == 4350 else 2),
            (helper(23, "(val = 1) IS TRUE").replace("IMMUTABLE", "IMMUTABLE STRICT"), None if line == 4350 else 2),
        ] if not array else [
            ("COALESCE(array_upper(VALUE,1),1) = 1", 2),
            ("array_lower(VALUE,1) IS NOT DISTINCT FROM 1", 0 if line == 4372 else None),
            ("GREATEST(VALUE[1],VALUE[2]) <= 1", 2 if line == 4372 else None),
            (helper(1007, "LEAST(val[1], $1[2]) > 0"), None if line == 4372 else 2),
            (helper(1007, "val[1] IS NOT NULL").replace("IMMUTABLE", "IMMUTABLE STRICT"), None),
        ]
        for expr, write in cases:
            state = "23514" if write is not None else None
            for text in pair:
                with db.transaction(force_rollback=True):
                    desc = binding(db, name, oid, expr)
                    actual = native(db, text, None, inline=True)
                    require(actual["sqlstate"] == (state or "00000"), (text, expr, actual))
            expected = dict(stage="inline-entry", type=name, rule="domain-expressions",
                            sqlstate=state, value=None, failedWrite=write)
            check(args, path, pair, dict(tables=[], plpgsqlLocalBinding=desc), expected, inline=True)
            totals[state or "00000"] += 1
    return totals


def guards(args, path):
    _, _, *pair = next(p for p in programs(args.binary) if p[1] == 728)
    pred = helper(23, "COALESCE(val,1) > 0")
    bad = [[pred, pred], [pred.replace("IMMUTABLE", "IMMUTABLE STRICT STRICT")],
           [pred.replace("IMMUTABLE", "VOLATILE")], [pred.replace("integer", "text")],
           [pred.replace("val,1", "$2,1")], [pred.replace("val,1", "VALUE,1")],
           ["COALESCE(1, unknown(VALUE)) = 1"], ["array_lower(VALUE, 2) IS NULL"],
           ["LEAST(VALUE,NULL::text) = 1"], ["(bad(VALUE)) IS NOT FALSE"],
           ["CASE WHEN TRUE THEN FALSE ELSE unbound(VALUE) END"], ["COALESCE(TRUE, VALUE)"]]
    for checks in bad:
        desc = dict(schema="public", layers=["di"], baseOid=23, typmod=-1, checks=checks,
                    notNull=False, default=None)
        check(args, path, pair, dict(tables=[], plpgsqlLocalBinding=desc, routineInvocationArguments=[1]), None)
    return len(bad)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true", help="Expect the previous parser to defer the decisions")
    args = parser.parse_args()
    src = sources()
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "domain.json"
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        calls = call_replay(args, path, db, src)
        inline = inline_replay(args, path, db, src)
        controls = guards(args, path)
    require(calls == {("direct", "00000"): 250, ("direct", "23514"): 147, ("direct", "22003"): 2,
                      ("helper", "00000"): 83, ("helper", "23514"): 53}, calls)
    require(inline == {"00000": 9, "23514": 11} and controls == 12, (inline, controls))
    print("PL/pgSQL domain choices", dict(calls), "inline", dict(inline), "guards", controls)


if __name__ == "__main__":
    main()
