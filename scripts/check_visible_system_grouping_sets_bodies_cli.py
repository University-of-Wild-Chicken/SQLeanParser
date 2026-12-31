#!/usr/bin/env python3
"""Check GROUPING and DISTINCT in SQL and PL/pgSQL routine bodies.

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

PRIOR = "a2879c570e2ebf1403833614c357bba1e238b3ca5681ad00a878605b556697fb"
SOURCES = "5f7726eb7dd1d06039a6b27cc1f9f67bd9e60bb44e71a6e9878233cd0c1c27cd"
SYNTAX = "34ac1a469c8c0801542e1bdc14ff2924eb7d92026be00c1c010ad929515ceb13"
BEFORE = "f65ac23611a3132beabfb573ec769c793b664a6082331924b3a72c809ee06a8f"
NATIVE = "87ed71d74d2e00583bff32e78e86fc0abb103ad5d423c5dae50c3121fb661b69"
REASONS = {"group_by": 1728, "plpgsql_query_shape": 864}
STATES = {"00000": 1782, "42P10": 486, "42803": 324}


# The explicit calls are in native analysis order. GROUPING's argument
# appears separately from calls written as keys or DISTINCT ON terms.
def queries(sig):
    col = "m." + expr.SIGNATURES[sig]
    f = f"sys_score({col})"
    q = "public." + f
    g = f"grouping({f})"
    sets = f"GROUPING SETS (({f}), ())"
    for label, prefix, target, keys, trace in (
        ("rollup", "", f, f"ROLLUP ({q})", "sys_score public.sys_score"),
        ("cube", "", f, f"CUBE ({col})", "sys_score"),
        ("sets", "", f, sets, "sys_score sys_score"),
        ("empty", "", f, "()", "sys_score"),
        ("grouping", "", g, f, "sys_score sys_score"),
        ("mask", "", g, f"ROLLUP ({q})", "sys_score public.sys_score"),
        ("free", "", f, f"ROLLUP ({f}) HAVING grouping({col}) = 0", "sys_score sys_score"),
        ("aggregate", "", f, f"CUBE ({col}) HAVING count(*) > 0", "sys_score"),
        ("maskHaving", "", f, f"{sets} HAVING {g} = 0", "sys_score sys_score sys_score"),
        ("maskOrder", "", f, f"{sets} ORDER BY {g}", "sys_score sys_score sys_score"),
        ("distinct", "DISTINCT ", f, "1", "sys_score"),
        ("distinctOrder", "DISTINCT ", f, "1, m.i ORDER BY m.i", "sys_score"),
        ("distinctOn", f"DISTINCT ON ({q}) ", f, f"{f} ORDER BY {f}", "sys_score sys_score sys_score public.sys_score"),
        ("mismatch", f"DISTINCT ON ({q}) ", f, "1, m.i ORDER BY m.i", "sys_score public.sys_score"),
        ("alias", "DISTINCT ON (v) ", f, "1 ORDER BY v", "sys_score"),
        ("position", "DISTINCT ON (2) ", f, "1", "sys_score"),
    ):
        yield label, trace.split(), f"SELECT {prefix}{target}::text AS v FROM public.measurements AS m GROUP BY {keys}"


def inventory(table):
    for sig in expr.SIGNATURES:
        programs = [(label, names, kind, sql) for label, names, query in queries(sig)
                    for kind, sql in bodies.wrappers(query, True)]
        for search in bodies.PATHS:
            registry = dict(searchPath=search, definitions=bodies.matrix.definitions(sig))
            yield dict(tables=[table], routineRegistry=registry), programs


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
    require(fingerprint(syntax) == SYNTAX, "grouping sets body syntax changed")
    return contexts


def run(binary, bins, tmp, prior, jobs):
    exe, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    native, tasks = [], []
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
                "unexpected grouping sets body inputs")
        if prior:
            before = [(a["static"], b["static"]) for _, batch in replay(prior, tmp, batches) for a, b in batch]
            old = [body_contract(a) for a, _ in before]
            require(fingerprint(before) == BEFORE and all(r["status"] == "unsupported" for r in old)
                    and Counter(r["diagnostic"]["code"] for r in old) == REASONS, "prior body decisions changed")
        rows = replay(binary, tmp, batches)
        signatures = [sig for sig in expr.SIGNATURES for _ in bodies.PATHS]
        for sig, (context, items), (path, batch) in zip(signatures, batches, rows, strict=True):
            registry = context["routineRegistry"]
            search = registry["searchPath"]
            with db.transaction(force_rollback=True):
                apps = bodies.matrix.install(db, sig, registry["definitions"])
                db.execute("SET LOCAL search_path TO " + ", ".join(search))
                effective, = db.execute("SELECT current_schemas(true)").fetchone()
                require(effective == (search if "pg_catalog" in search else ["pg_catalog"] + search), effective)
                programs = list(queries(sig))
                bindings = expr.inner_calls(db, apps, sig, search, [(n, q) for _, n, q in programs])
                groups = groupby(zip(items, batch, strict=True), key=lambda x: x[0][0])
                for (name, names, query), (label, group) in zip(programs, groups, strict=True):
                    raw = bodies.observe(db, query)
                    native.append(raw)
                    state, fields = raw
                    require(label == name and fields == ([("v", 25)] if state == "00000" else []), (query, raw))
                    calls = grouped.expected(names, bindings, state)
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
            and len(tasks) == 2 * total and len(stages) == 27, (states, stages, native_stages))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        reports = list(pool.map(lambda item: grouped.verify(binary, item), tasks))
    require(digest(binary) == exe and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "executable changed during replay")
    return dict(serverVersion=160015, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                matrixDriverSha256=digest(Path(bodies.matrix.__file__)), bodyDriverSha256=digest(Path(bodies.__file__)),
                expressionDriverSha256=digest(Path(expr.__file__)), stockBodyDriverSha256=digest(Path(bodies.stock.__file__)),
                groupingBodyDriverSha256=digest(Path(grouped.__file__)),
                binarySha256=exe, priorBinarySha256=PRIOR, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=NATIVE, priorReportsSha256=BEFORE, reportsSha256=fingerprint(reports),
                contexts=total, distinctSources=len({i[-1] for _, items in batches for i in items}),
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
    print(report["contexts"], "grouping sets and DISTINCT bodies", report["resolvedStates"])
