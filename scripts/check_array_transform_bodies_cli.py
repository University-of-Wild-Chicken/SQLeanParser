#!/usr/bin/env python3
"""Check array_cat and array_replace against PostgreSQL 16.15.

Each expression has eight contexts. Parse/Describe is the independent
expression oracle. Check execution separately, including cases where
preparation succeeds and invocation fails. Both source and rendered SQL
are pinned before running them in a disposable cluster.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

import audit_array_json_bodies as audit
import check_array_dimensions_cli as arrays
import check_range_literal_bodies_cli as bodies
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

PRIOR = "916f4c61d8927fe8322fb5ba1f0b6b5ecd6cd903f3f2afe2f6716305f6a58cff"
OK = "00000"
COMPACT = "sqlean-pg16-stock-call-inputs-v0.1"


class Probe(NamedTuple):
    family: str
    target: str
    expression: str
    state: str = OK
    runtime: str = OK


def expressions():
    for target, expr in audit.expressions():
        if expr.startswith(("array_cat(", "array_replace(")):
            yield Probe("audit", target, expr)

    # Equal element types, including modifiers erased by polymorphic calls.
    for t, a, b in (
        ("smallint", "1", "2"), ("numeric", "1", "2"), ("real", "1", "2"),
        ("double precision", "1", "2"), ("numeric(5,2)", "3", "2"),
        ("char", "'a'", "'b'"), ("varchar", "'a'", "'b'"), ("varchar(3)", "'a'", "'b'"),
        ("timestamp", "'2024-02-01'", "'2024-02-02'"),
        ("timestamptz", "'2024-01-01 UTC'", "'2024-01-02 UTC'"),
        ("time", "'12:00'", "'13:00'"), ("timetz", "'12:00+02'", "'13:00+02'"),
        ("interval", "'2 days'", "'1 hour'"), ("bytea", "'a'", "'b'"),
        ("uuid", "'00000000-0000-0000-0000-000000000000'", "'00000000-0000-0000-0000-000000000001'"),
        ("int4range", "'[1,3)'", "'[2,3)'"), ("jsonb", "'{}'", "'[]'"), ("json", "'{}'", "'[]'"),
    ):
        x, y, target = f"{a}::{t}", f"{b}::{t}", t.partition("(")[0] + "[]"
        yield Probe("same", target, f"array_cat(ARRAY[{x}],ARRAY[{y}])")
        # Plain json has no equality operator. The signature is still legal.
        yield Probe("same", target, f"array_replace(ARRAY[{x}],{x},{y})", runtime="42883" if t == "json" else OK)

    for x, y, target in (
        ("1::smallint", "2::integer", "integer[]"), ("1::integer", "2::bigint", "bigint[]"),
        ("1::bigint", "2::smallint", "bigint[]"), ("1::bigint", "2::numeric", "numeric[]"),
        ("1::integer", "2::real", "real[]"), ("1::real", "2::double precision", "double precision[]"),
        ("'2024-02-01'::date", "'2024-02-01'::timestamp", "timestamp[]"),
        ("'a'::text", "'b'::varchar", "text[]"), ("'a'::varchar", "'b'::text", "varchar[]"),
    ):
        yield Probe("promotion", target, f"array_cat(ARRAY[{x}],ARRAY[{y}])")
        yield Probe("promotion", target, f"array_replace(ARRAY[{x}],{x},{y})")

    for expr in (
        "array_cat(NULL::smallint[],NULL::bigint[])",
        "array_replace(ARRAY[1],1::bigint,2::smallint)",
        "array_replace(ARRAY[1],NULL::bigint,'2147483648')",
    ):
        yield Probe("promotion", "bigint[]", expr)
    for expr in (
        "array_cat(ARRAY[1],NULL::integer[])", "array_cat(NULL::integer[],NULL::integer[])",
        "array_cat(NULL::integer[],ARRAY[1])", "array_cat(ARRAY[NULL::int],ARRAY[1])",
        "array_replace(ARRAY[NULL::integer],NULL::integer,1)", "array_replace(NULL::integer[],1,2)",
        "array_replace(ARRAY[1],1,NULL::integer)",
    ):
        yield Probe("typed-null", "integer[]", expr)
    for expr in (
        "array_cat(ARRAY[]::int[],ARRAY[1])", "array_cat('[2:3]={1,2}'::int[],ARRAY[3])",
        "array_cat(ARRAY[[1,2]],ARRAY[3,4])", "array_cat(ARRAY[1,2],ARRAY[[3,4]])",
        "array_replace(ARRAY[[1,2]],1,2)",
    ):
        yield Probe("shape", "integer[]", expr)
    for expr in ("array_cat(ARRAY[[1,2]],ARRAY[3])", "array_cat(ARRAY[3],ARRAY[[[1,2]]])"):
        yield Probe("shape", "integer[]", expr, runtime="2202E")
    for expr in ("pg_catalog.array_cat(ARRAY[1],ARRAY[2])", "pg_catalog.array_replace(ARRAY[1],1,2)"):
        yield Probe("qualified", "integer[]", expr)
    for expr in ("array_replace(array_cat(ARRAY[1],ARRAY[2]),1,3)", "array_cat(array_replace(ARRAY[1],1,2),ARRAY[3])"):
        yield Probe("nested", "integer[]", expr)
    for target, expr in (
        ("integer[]", "array_cat(ARRAY[1],NULL)"), ("integer[]", "array_cat(ARRAY[1],'{2}')"),
        ("integer[]", "array_replace(ARRAY[1],1,NULL)"), ("integer[]", "array_replace(ARRAY[1],'1','2')"),
        ("integer[]", "array_replace(ARRAY[1],NULL,NULL)"), ("bool[]", "array_replace(ARRAY[true],NULL,NULL)"),
        ("text[]", "array_replace(ARRAY['x','y'],'x',NULL)"),
        ("date[]", "array_replace(ARRAY[date '2024-01-01'],'2024-01-01','2024-01-02')"),
    ):
        yield Probe("unknown-tail", target, expr)
    for expr in ("array_cat('{1}',ARRAY[2])", "array_replace(NULL,1,2)", "array_replace('{1,2}',1,2)"):
        yield Probe("unknown-first", "integer[]", expr)
    for expr in ("array_cat(NULL,NULL)", "array_cat('{x}','{y}')",
                 "array_replace(NULL,NULL,NULL)", "array_replace('{x}','x','y')"):
        yield Probe("all-unknown", "text[]", expr)

    # Error controls separate explicit input before resolution, unknown
    # input after resolution, no common type, and no array type for arrays.
    for expr in (
        "array_cat(ARRAY[1],'{x}'::int[])", "array_cat('{x}'::int[],ARRAY['a'])",
        "array_cat(ARRAY[1],'{1,}'::integer[])", "array_cat(ARRAY[1],ARRAY['bad'::integer])",
        "array_replace(ARRAY[1],'bad'::int,2)", "array_replace(ARRAY[1],true,'bad'::integer)",
    ):
        yield Probe("explicit-error", "integer[]", expr, "22P02")
    yield Probe("explicit-error", "integer[]", "array_replace(ARRAY[1],1,'2147483648'::integer)", "22003")
    for expr in (
        "array_cat(ARRAY[1],'{x}')", "array_cat('{x}',ARRAY[1])", "array_replace('{1,x}',1,2)",
        "array_replace(ARRAY[1],'bad',2)", "array_replace(ARRAY[1],1,'bad')",
    ):
        yield Probe("implicit-error", "integer[]", expr, "22P02")
    yield Probe("implicit-error", "bigint[]", "array_replace(ARRAY[1],NULL::bigint,'9223372036854775808')", "22003")
    yield Probe("catalog-error", "integer[]", "array_cat(ARRAY[1],ARRAY['a'])", "42883")
    for expr in (
        "array_cat(ARRAY[1],1)", "array_cat(1,2)", "array_cat(ARRAY[true::boolean],ARRAY[2::integer])",
        "array_cat(ARRAY[1::integer],ARRAY['a'::text])", "array_replace(ARRAY[1],true,2)",
        "array_replace(ARRAY[1::integer],1::integer,'a'::text)", "array_replace(1,2,3)",
        "array_replace(ARRAY[1],NULL,NULL::boolean)", "array_replace(ARRAY[1],true,'bad')",
        "array_replace(ARRAY[1],'bad',true)", "array_replace(ARRAY[1],ARRAY[1],ARRAY[1])",
        "array_replace(ARRAY[1],ARRAY[1],2)", "array_replace(ARRAY[1],1,ARRAY[1])",
        "array_replace(NULL,ARRAY[1],2)", "array_replace(1,ARRAY[1],ARRAY[1])",
    ):
        yield Probe("mismatch", "integer[]", expr, "42883")
    for expr in ("array_cat(ARRAY[1])", "array_replace(ARRAY[1],2)",
                 "array_cat(ARRAY[1],ARRAY[2],ARRAY[3])", "array_replace(ARRAY[1],2,3,4)"):
        yield Probe("arity", "integer[]", expr, "42883")
    for expr in (
        "array_replace(NULL,ARRAY[1],ARRAY[1])", "array_replace('{1}',ARRAY[1],ARRAY[1])",
        "array_replace(NULL,ARRAY[1],NULL)", "array_replace(NULL,NULL,ARRAY[1])",
    ):
        yield Probe("array-element", "integer[]", expr, "42704")


def cases():
    for p in expressions():
        for kind, sql in arrays.programs(p.target, p.expression):
            yield p, kind, sql


def history(p, kind):
    if p.family == "explicit-error":
        return "unchanged"
    if kind == "select" and p.family in {
        "audit", "same", "typed-null", "shape", "qualified", "unknown-tail", "catalog-error"
    }:
        return "catalog"
    return "deferred"


def preserved(items, reports):
    # Bind each retained report to its original program. The compact
    # schema's 29 stock call certificates are part of this fingerprint.
    result = []
    for (p, kind, sql), doc in zip(items, reports, strict=True):
        if history(p, kind) == "unchanged" or doc["profile"] == COMPACT:
            result.append((sql, doc))
        elif kind.startswith("plpgsql"):
            result.append((sql, {k: v for k, v in doc.items() if k != "bodyAssurance"}))
        elif kind == "do":
            result.append((sql, doc["inlineCompilation"]))
    return fingerprint(result)


def native(db, p, kind, sql, oid):
    import psycopg
    if kind == "select":
        state, fields = describe(db, sql)
        require(state == p.state and fields == ([("v", oid)] if state == OK else []), (sql, state, fields))
        if state != OK:
            return state, None
        try:
            with db.transaction(force_rollback=True):
                db.execute(sql)
                run = OK
        except psycopg.Error as exc:
            run = exc.sqlstate
        require(run == p.runtime, (sql, run))
        return state, run

    observation = bodies.native(db, kind, sql)
    evaluation = p.runtime if p.state == OK else p.state
    if kind == "do":
        expected = evaluation, None
    elif kind.startswith("plpgsql"):
        expected = OK, evaluation
    else:
        expected = p.state, p.runtime if p.state == OK else None
    require(observation == expected, (sql, observation, expected))
    return observation


def oracle(bins, items, rendered):
    with local_cluster(bins) as db:
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body validation disabled")
        targets = sorted({p.target for p, _, _ in items})
        oids = {t: db.execute("SELECT %s::regtype::oid", (t,)).fetchone()[0] for t in targets}
        results = []
        for (p, kind, sql), other in zip(items, rendered, strict=True):
            observed = native(db, p, kind, sql, oids[p.target])
            require(native(db, p, kind, other, oids[p.target]) == observed, sql)
            results.append(observed)
        return oids, results


SOURCES = "4ade7f8bed44a9cc1630501f819e0ae712a270b0ff5e22a16557d08c138855cb"
RENDERED = "d6843e28898cf0493f27e06d164ed0106c4a6a53c09c9d18cb468cdf0b5b0b6f"
SYNTAX = "6469e5346e46a9414c9149c4e76b570b65fcc76543acbb1eb40c32802e09d385"
NATIVE = "2805d93d2c3375514f13d8af5e359ba6844e398b45e43f478befbe7a37cf95cd"
PRIOR_CHECKED = {
    "fresh": "5cf3c2f824dac59b1a6ba1a8ca6b83dd42251f049681f704efa35ee9e7296e28",
    "explicit": "5446045c0def457b8bc785639dfb9f8d55f2778a0f2285c835e68df9db30aefe",
}
# Whole prior reports and retained components (registrations, inline
# compilations, and every prior explicit-cast diagnostic).
BEFORE = {
    ("fresh", "source"): (
        "6789c5032a542dcfa18809afe1218dd37d61881beb610716553ff860ae048c98",
        "0a0b9f8a469b219a5ce15a4bf142d8662c370a5d8e34240af2c0d662bee79a8d",
    ),
    ("fresh", "canonical"): (
        "731883ef48115f48f4a957e401bfc39c3785e3401fba1dbbba890c3b1b7fa9f6",
        "e84cf30693b0decb29608331fe4cdfc8f74fc474d5043a0ada00e215ce8e7529",
    ),
    ("explicit", "source"): (
        "35fa9c62854bcba071f5a9b36cd0b174079aba2c621c24062221adb79b0c6906",
        "bf414ebea6d33ee5d2a2e7f6a7366e85de1cf32d5fd61f429fc472c6f0d8aae9",
    ),
    ("explicit", "canonical"): (
        "2e4fe1cb8be5249f9f6ff68000e4c04615f577f5a9c7c5bc040256a645d96471",
        "2047678904837858ceacabcf74f78a75a638fc3272441b1df37b3a695441f33c",
    ),
}


def verify_prior(prior, path, mode, rows, items, expected):
    reports = [row["static"] for row in rows]
    require(fingerprint(reports) == expected[0] and preserved(items, reports) == expected[1],
            "prior array transform reports changed")
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "prior syntax changed")
    executable = []
    for (p, kind, sql), row, doc in zip(items, rows, reports, strict=True):
        if history(p, kind) == "deferred":
            decision = doc["bodyAssurance"] if kind.startswith("plpgsql") else doc
            require(decision["status"] == "unsupported" and decision["diagnostic"]["code"] == "function_signature",
                    (sql, decision))
        elif history(p, kind) == "catalog":
            require(doc.get("externalConditions"), (sql, doc))
            projection(doc, p, sql)
        if kind == "select":
            if history(p, kind) == "catalog":
                old = arrays.executable(prior, path, row, p.state)
            else:
                old = assurance(prior, row["source"], "checked", path)
                require(old["status"] == "rejected" and old["diagnostic"]["code"] == "expanded.rejected",
                        (sql, old))
            executable.append(old)
    require(fingerprint(executable) == PRIOR_CHECKED[mode], "prior checked array results changed")


def projection(doc, p, sql):
    bodies.decision(doc, p.state, sql)
    if p.state == OK:
        t = {"bool[]": "boolean[]", "char[]": "bpchar[]", "timetz[]": "time with time zone[]",
             "timestamptz[]": "timestamp with time zone[]"}.get(p.target, p.target)
        collation = "default" if t in ("text[]", "varchar[]", "bpchar[]") else None
        require(doc["outputColumns"] == [dict(name="v", type=t, nullable=True)]
                and doc["typePrecision"] == "exact" and doc["outputCollations"] == [collation]
                and doc["catalogUnchanged"], (sql, doc))


def check(p, kind, row, obs, mode):
    sql, doc = row["source"], row["static"]
    if kind == "select":
        projection(doc, p, sql)
        require(not doc.get("externalConditions") or doc["profile"] == COMPACT, (sql, doc))
    elif p.runtime == OK:
        bodies.check(kind, row, obs, mode)
    else:
        # Native invocation fails after expression preparation. Use the
        # Parse/Describe decision verified for this expression in oracle().
        bodies.decision(doc, p.state, sql)
        if kind.startswith("plpgsql"):
            require(doc["stage"] == "plpgsql-creation" and doc["bodyAssurance"]["stage"] == "plpgsql-body", sql)
            bodies.decision(doc["bodyAssurance"], p.state, sql)
        if kind == "do":
            require(doc["inlineCompilation"]["status"] == "valid", sql)


def executable_projection(binary, path, p, row):
    # These three supplied-schema calls fit the expanded checker's family
    # ABI directly. Their exact types are independently checked in projection().
    if path is None or p.expression not in {
        "array_cat(NULL::smallint[],NULL::bigint[])",
        "array_replace(NULL,1,2)",
        "array_replace('{1,2}',1,2)",
    }:
        return arrays.executable(binary, path, row, p.state)
    result = assurance(binary, row["source"], "checked", path)
    require(result["profile"] == "sqlean-expanded-v0" and result["typePrecision"] == "family"
            and result["assurance"] == "executable" and result["status"] == "checked"
            and result["evidence"] == "checker-acceptance" and result["catalogUnchanged"]
            and result["outputColumns"] == [dict(name="v", type="int[]", nullable=True)], (row["source"], result))
    return result


def profile(binary, prior, path, schema, mode, items, sources, rows, rendered, observations):
    alternate = typed(binary, path, rendered, schema)
    hashes = {}
    for spelling, forms, batch in (("source", sources, rows), ("canonical", rendered, alternate)):
        require(fingerprint([(r["ast"], r["canonical"]) for r in batch]) == SYNTAX, (mode, spelling))
        reports = [r["static"] for r in batch]
        expected = BEFORE[mode, spelling]
        require(preserved(items, reports) == expected[1], ("retained array reports changed", mode, spelling))
        if prior:
            verify_prior(prior, path if schema else None, mode, typed(prior, path, forms, schema), items, expected)
        hashes[spelling] = dict(priorReportsSha256=expected[0], reportsSha256=fingerprint(reports),
                                retainedSha256=expected[1])

    stages, transitions = Counter(), Counter()
    executable = []
    for (p, kind, sql), a, b, obs in zip(items, rows, alternate, observations, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
        for row in (a, b):
            check(p, kind, row, obs, mode)
            if kind == "select":
                executable.append(executable_projection(binary, path if schema else None, p, row))
        stages[kind + "/" + p.state] += 1
        stage = history(p, kind)
        result = a["static"]["bodyAssurance"] if kind.startswith("plpgsql") else a["static"]
        if result["profile"] == COMPACT:
            stage = "retained-compact"
        elif stage == "deferred":
            stage = "body/unsupported" if kind.startswith("plpgsql") else "statement/unsupported"
        transitions[stage + "/" + result["status"]] += 1
    retained = 29 if mode == "explicit" else 0
    expected = {"unchanged/invalid": 56, "catalog/valid": 70 - retained, "catalog/invalid": 1,
                "statement/unsupported/valid": 530, "statement/unsupported/invalid": 179,
                "body/unsupported/valid": 200, "body/unsupported/invalid": 60}
    if retained:
        expected["retained-compact/valid"] = retained
    require(transitions == expected, transitions)
    require(len(executable) == 274, (mode, len(executable)))
    return dict(spellings=hashes, stages=stages, transitions=transitions, executableChecks=len(executable),
                priorExecutableSha256PerSpelling=PRIOR_CHECKED[mode], executableSha256=fingerprint(executable))


def run(args, path):
    binary, bins, prior = args.binary.resolve(), args.local_bin.resolve(), args.prior_binary
    start = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "wrong prior executable")
    items = list(cases())
    sources = [sql for _, _, sql in items]
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items), "array transform programs changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [row["canonical"] for row in rows]
        require(fingerprint(rendered) == RENDERED and len(set(rendered)) == len(items), "rendered programs changed")
        if mode == "fresh":
            oids, observations = oracle(bins, items, rendered)
            require(fingerprint((oids, observations)) == NATIVE, "native array transform results changed")
        profiles[mode] = profile(binary, prior, path, schema, mode, items, sources, rows, rendered, observations)
    require(start == digest(binary) and (not prior or digest(prior) == PRIOR), "parser changed during replay")
    calls = sum(kind != "select" and obs[1] is not None
                for (_, kind, _), obs in zip(items, observations, strict=True))
    require(calls == 674, calls)
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (audit, arrays, bodies)},
                postgresSha256=digest(bins / "postgres"), serverVersion=160015, pairs=len(items),
                sourcesSha256=SOURCES, canonicalSha256=RENDERED, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                nativeTypeOids=oids, callsPerSpelling=calls, profiles=profiles,
                expressionFamilies=Counter(p.family for p in expressions()),
                staticStates=Counter(p.state for p in expressions()),
                executionStates=Counter(p.runtime for p in expressions() if p.state == OK))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as temp:
        report = run(opts, Path(temp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["pairs"], "array transform programs,", report["callsPerSpelling"], "calls per spelling,",
          report["profiles"]["fresh"]["transitions"])
