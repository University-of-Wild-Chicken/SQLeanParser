#!/usr/bin/env python3
"""Check system-column calls on joined inputs in SQL and PL/pgSQL routine bodies.

Each of 16 queries is evaluated in nine wrappers with the same search
path and installed routines. The inner query supplies the descriptor and
expected SQLSTATE. PL/pgSQL installation and first use are separate checks.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_visible_system_joins as survey
import check_visible_system_application_bodies_cli as bodies
import check_visible_system_application_expressions_cli as expr
import check_visible_system_grouping_bodies_cli as grouped
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_nominal_bodies_cli import body_contract
from check_visible_table_expressions_cli import table_snapshot

PRIOR = "41d62d4db97c8418b1dca03f9eb137b359b01bc6c604240190cbb92b7b777c43"
SOURCES = "739afecaf47b6e8ced9254db3eaf8d6b7bae47101d9ba409c7bdd59ff7be0730"
SYNTAX = "552aac2f8181e66194df5687f3247e23bf42db7ad7c8956c0e2c58939799ce82"
BEFORE = "1e7bd2e3d13bba6fb0c57251b1b78f74676ec13f44b1c7f09b25a1af82c84308"
NATIVE = "50cac4cdfeeea9699cae33924d9114d0821cc8be15c51f84214032481480d001"
BINDINGS = "8bc033e5c775dbf79502981c5ba60307aabfb80af3d61af511a6ebfaa85efb6c"
REASONS = {"whole_row_function": 1944, "system_column": 324, "relation_source": 216, "plpgsql_query_shape": 108}
STATES = {"00000": 1350, "42702": 162, "42703": 324, "42883": 594, "42P01": 162}
SIGNATURES = ("tid", "xid", "cid", "regclass", "xid, integer DEFAULT 1", "anyelement")
PATHS = (["public"], ["public", "pg_catalog"], ["pg_catalog"])
SCOPE_ERRORS = {"ambiguousOn": "42702", "unqualified": "42703", "joinAlias": "42703", "hidden": "42P01"}


def queries(sig):
    # JOIN ON, targets, WHERE and ORDER BY are analyzed in that order.
    # A hidden or ambiguous column fails before lookup of its callee.
    src = ("sys_score", "src")
    ref = ("sys_score", "ref")
    traces = {
        "inner": [src], "cross": [("public.sys_score", "ref")],
        "left": [ref], "right": [src], "full": [src, ref], "natural": [ref],
        "on": [ref], "where": [src], "order": [ref], "nested": [("sys_score", "sample")],
        "using": [ref], "clauses": [ref, src, ("public.sys_score", "src"), ref],
    }
    for label, sql in survey.programs(expr.SIGNATURES[sig]):
        target, sep, tail = sql.partition(" AS v FROM ")
        require(sep and target.startswith("SELECT "), sql)
        if label == "full":
            left, divider, right = target.removeprefix("SELECT ").partition(" AS src_score, ")
            require(divider, sql)
            target = f"SELECT COALESCE({left}, {right})"
        names = [] if label in SCOPE_ERRORS else traces[label]
        yield label, names, target + "::text" + sep + tail


def expected(label, names, bindings, state):
    if label in SCOPE_ERRORS:
        require(not names and state == SCOPE_ERRORS[label], (label, state))
        return {}
    seen = []
    for name, alias in names:
        witness = bindings[name]
        if "visibleMissing" in witness:
            require(state == "42883", (label, state, witness))
            missing = dict(visibleMissing=dict(witness["visibleMissing"], relationAlias=alias))
            return dict(missing, visibleSystemCalls=seen) if seen else missing
        call, = witness["visibleSystemCalls"]
        seen.append(dict(call, relationAlias=alias))
    require(state == "00000" and seen, (label, state, seen))
    return dict(visibleSystemCalls=seen)


def inventory(table):
    for sig in SIGNATURES:
        programs = [(label, names, kind, sql) for label, names, query in queries(sig)
                    for kind, sql in bodies.wrappers(query, True)]
        for search in PATHS:
            registry = dict(searchPath=search, definitions=bodies.matrix.definitions(sig))
            relation = dict(table, exposeUnqualified="public" in search)
            yield dict(tables=[relation], routineRegistry=registry), programs


def identities(table):
    for context, items in inventory(table):
        for item in items:
            yield context, item[-1]


def replay(binary, tmp, batches):
    contexts, syntax = [], []
    for i, (context, items) in enumerate(batches):
        path = tmp / f"context-{i}.json"
        rows = typed(binary, path, [item[-1] for item in items], context)
        printed = typed(binary, path, [row["canonical"] for row in rows], context)
        for item, a, b in zip(items, rows, printed, strict=True):
            require(a["source"] == item[-1] and b["source"] == a["canonical"].removesuffix(";")
                    and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                    and body_contract(a["static"]) == body_contract(b["static"]), ("round trip", item))
            syntax.append((a["ast"], a["canonical"]))
        contexts.append((path, list(zip(rows, printed, strict=True))))
    require(fingerprint(syntax) == SYNTAX, "join body syntax changed")
    return contexts


def run(binary, bins, tmp, prior, jobs):
    exe, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    native, tasks, traces = [], [], []
    stages, native_stages, states = Counter(), Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("""
            SELECT current_setting('check_function_bodies'), count(*)
              FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == ("on", 0), "expected fresh PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        batches = list(inventory(table_snapshot(db)))
        require(fingerprint(batches) == SOURCES and len(batches) == 18
                and all(len(items) == len({i[-1] for i in items}) == 144 for _, items in batches)
                and db.execute("SELECT count(*) FROM public.measurements").fetchone() == (0,),
                "unexpected join body inputs")
        if prior:
            before = [(a["static"], b["static"]) for _, batch in replay(prior, tmp, batches) for a, b in batch]
            old = [body_contract(a) for a, _ in before]
            require(fingerprint(before) == BEFORE and all(r["status"] == "unsupported" for r in old)
                    and Counter(r["diagnostic"]["code"] for r in old) == REASONS, "prior body decisions changed")
        rows = replay(binary, tmp, batches)
        signatures = [sig for sig in SIGNATURES for _ in PATHS]
        for sig, (context, items), (path, batch) in zip(signatures, batches, rows, strict=True):
            registry = context["routineRegistry"]
            search = registry["searchPath"]
            with db.transaction(force_rollback=True):
                apps = bodies.matrix.install(db, sig, registry["definitions"])
                db.execute("SET LOCAL search_path TO " + ", ".join(search))
                effective, = db.execute("SELECT current_schemas(true)").fetchone()
                require(effective == (search if "pg_catalog" in search else ["pg_catalog"] + search), effective)
                require([table_snapshot(db)] == context["tables"], context)
                programs = list(queries(sig))
                probes = [([name for name, _ in names], q) for _, names, q in programs]
                bindings = expr.inner_calls(db, apps, sig, search, probes)
                groups = groupby(zip(items, batch, strict=True), key=lambda x: x[0][0])
                for (name, names, query), (label, group) in zip(programs, groups, strict=True):
                    raw = bodies.observe(db, query)
                    native.append(raw)
                    state, fields = raw
                    require(label == name and fields == ([("v", 25)] if state == "00000" else []), (query, raw))
                    calls = expected(label, names, bindings, state)
                    traces.append(calls)
                    for (_, _, kind, source), (a, b) in group:
                        target = ("00000", state) if kind.startswith("plpgsql") else (state, None)
                        for row, sql in ((a, source), (b, a["canonical"])):
                            result = bodies.observe_program(db, kind, sql)
                            require(result == target, (sig, search, sql, target, result))
                            native.append(result)
                            stage = "do" if kind == "do" else "plpgsql-creation" if result[1] else "sql-creation"
                            native_stages[stage + "/" + result[0]] += 1
                            if result[1]:
                                native_stages["plpgsql-first-use/" + result[1]] += 1
                            tasks.append((path, row, sql, kind, state, calls))
                        states[state] += 1
                        stages[kind + "/" + state] += 1
    total = sum(states.values())
    require(fingerprint(native) == NATIVE and states == STATES and len(native) == 2 * total + 288
            and len(tasks) == 2 * total and len(stages) == 9 * len(STATES), (states, stages, native_stages))
    require(fingerprint(traces) == BINDINGS, "changed joined system call traces")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        reports = list(pool.map(lambda item: grouped.verify(binary, item), tasks))
    require(digest(binary) == exe and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "executable changed during replay")
    return dict(serverVersion=160015, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                matrixDriverSha256=digest(Path(bodies.matrix.__file__)), bodyDriverSha256=digest(Path(bodies.__file__)),
                expressionDriverSha256=digest(Path(expr.__file__)), stockBodyDriverSha256=digest(Path(bodies.stock.__file__)),
                groupingBodyDriverSha256=digest(Path(grouped.__file__)), joinSurveySha256=digest(Path(survey.__file__)),
                binarySha256=exe, priorBinarySha256=PRIOR, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=NATIVE, priorReportsSha256=BEFORE, reportsSha256=fingerprint(reports),
                bindingsSha256=BINDINGS, contexts=total, distinctSources=len({i[-1] for _, items in batches for i in items}),
                priorReasons=REASONS, resolvedStates=states, stages=stages, deferred=0, nativeStages=native_stages,
                typedChecks=2 * total, nativeChecks=2 * total, descriptorChecks=288, assuranceChecks=4 * total)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "join bodies", report["resolvedStates"])
