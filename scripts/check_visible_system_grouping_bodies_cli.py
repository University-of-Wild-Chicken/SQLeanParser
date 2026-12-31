#!/usr/bin/env python3
"""Check explicit grouping in SQL, PL/pgSQL and DO on PostgreSQL 16.15.

Compare the inner SELECT with all nine wrappers. SQL definitions undergo
validation at registration. PL/pgSQL definitions are invoked on an empty
table after successful creation. Every native program rolls back.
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
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_nominal_bodies_cli import body_contract
from check_visible_table_expressions_cli import table_snapshot

PRIOR = "32e27fc4686c6cb2ada81c3ced2c5b7a4bede0fceac552972cdcc2fa5872694d"
SOURCES = "2b9a2dc873c009b60a4288a787d1a11e810b49e349660e61f750b0eb0d239bbd"
SYNTAX = "421f0ea7be12dad1dc3ddd5cdec47f9da26c2360580ccb1cde86b8f7e518dbd1"
BEFORE = "0a3d2e379e26488490f5317f5113d1447641ef3e22b8280ff60a2638e024bd88"
NATIVE = "9c546b1652bcd05f50004804a9bf45acfcb5ed3272d6f625fbc2931b8999b2bf"
REASONS = {"group_by": 1296, "plpgsql_query_shape": 648, "function_signature": 324}
STATES = {"00000": 1134, "42803": 603, "42P10": 162, "42703": 162, "42883": 162, "42725": 36, "42804": 9}


# Calls appear in parse-analysis order: target, HAVING, ORDER BY, GROUP BY.
def queries(sig):
    col = "m." + expr.SIGNATURES[sig]
    fn = f"sys_score({col})"
    count = f"count({col})"
    for name, target, clause, calls in (
        ("qualified", fn, f"public.{fn}", "sys_score public.sys_score"),
        ("raw", fn, col, "sys_score"),
        ("alias", fn, "v", "sys_score"),
        ("ordinal", fn, "1", "sys_score"),
        ("position", fn, "2", "sys_score"),
        ("missing", fn, "no_field", "sys_score"),
        ("count", count, fn, "count sys_score"),
        ("aggregate", fn, count, "sys_score count"),
        ("other", fn, f"abs({col})", "sys_score abs"),
        ("ordered", fn, f"{fn} ORDER BY m.i", "sys_score sys_score"),
        ("having", fn, f"{fn} HAVING {count} > 0", "sys_score count sys_score"),
        ("predicate", fn, f"{fn} HAVING quote_literal({col})", "sys_score quote_literal sys_score"),
        ("nested", f"coalesce({fn},false)", f"{fn} ORDER BY v", "sys_score sys_score"),
        ("miss", f"no_score({col})", fn, "no_score")
    ):
        yield name, calls.split(), f"SELECT {target}::text AS v FROM public.measurements AS m GROUP BY {clause}"


def inventory(table):
    for sig in expr.SIGNATURES:
        programs = [(name, calls, kind, sql) for name, calls, query in queries(sig)
                    for kind, sql in bodies.wrappers(query, True)]
        for search in bodies.PATHS:
            registry = dict(searchPath=search, definitions=bodies.matrix.definitions(sig))
            yield dict(tables=[table], routineRegistry=registry), programs


def identities(table):
    for context, items in inventory(table):
        for item in items:
            yield context, item[-1]


def replay(binary, tmp, batches):
    result, syntax = [], []
    for i, (context, items) in enumerate(batches):
        path = tmp / f"context-{i}.json"
        rows = typed(binary, path, [item[-1] for item in items], context)
        printed = typed(binary, path, [r["canonical"] for r in rows], context)
        syntax.extend((r["ast"], r["canonical"]) for r in rows)
        for item, a, b in zip(items, rows, printed, strict=True):
            require(a["source"] == item[-1] and b["source"] == a["canonical"].removesuffix(";")
                    and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                    and body_contract(a["static"]) == body_contract(b["static"]), ("round trip", item))
        result.append((path, list(zip(rows, printed, strict=True))))
    require(fingerprint(syntax) == SYNTAX, "grouped body syntax changed")
    return result


def expected(names, bindings, state):
    # An ill-typed HAVING stops analysis before its GROUP BY expression.
    calls = []
    for name in names:
        entry = bindings[name]
        if "visibleSystemCalls" not in entry:
            require((state == "42725" and "visibleAmbiguity" in entry)
                    or (state == "42883" and "visibleMissing" in entry), (state, entry))
            return dict(entry, visibleSystemCalls=calls) if calls else entry
        call, = entry["visibleSystemCalls"]
        calls.append(call)
        if name == "quote_literal" and call["resultOid"] != 16:
            require(state == "42804", (state, call))
            break
    return dict(visibleSystemCalls=calls)


def verify(binary, task):
    path, row, sql, kind, state, calls = task
    doc = direct(binary, path, sql, "contract")
    checked = direct(binary, path, sql, "checked")
    bodies.stock.verify(row, doc, checked, kind, state, calls, None)
    return row["static"], doc, checked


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
                and all(len(items) == len({i[-1] for i in items}) == 126 for _, items in batches)
                and db.execute("SELECT count(*) FROM public.measurements").fetchone() == (0,),
                "unexpected grouped body inputs")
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
                    calls = expected(names, bindings, state)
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
    require(fingerprint(native) == NATIVE and states == STATES and len(native) == 2 * total + 252
            and len(tasks) == 2 * total and len(stages) == 63, (states, stages, native_stages))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        reports = list(pool.map(lambda item: verify(binary, item), tasks))
    require(digest(binary) == exe and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "executable changed during replay")
    return dict(serverVersion=160015, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                matrixDriverSha256=digest(Path(bodies.matrix.__file__)), bodyDriverSha256=digest(Path(bodies.__file__)),
                expressionDriverSha256=digest(Path(expr.__file__)), stockBodyDriverSha256=digest(Path(bodies.stock.__file__)),
                binarySha256=exe, priorBinarySha256=PRIOR, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=NATIVE, priorReportsSha256=BEFORE, reportsSha256=fingerprint(reports),
                contexts=total, distinctSources=len({i[-1] for _, items in batches for i in items}),
                priorReasons=REASONS, resolvedStates=states, stages=stages, deferred=0, nativeStages=native_stages,
                typedChecks=2 * total, nativeChecks=2 * total, descriptorChecks=252, assuranceChecks=4 * total)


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
    print(report["contexts"], "grouped system application bodies", report["resolvedStates"])
