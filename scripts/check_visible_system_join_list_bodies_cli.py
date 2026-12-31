#!/usr/bin/env python3
"""Check comma lists and CROSS JOIN in SQL and PL/pgSQL routine bodies.

A bare system column can belong to an unjoined sibling. A join's output
does not expose that column. Record the predecessor's printing changes
separately and require the new spelling to preserve registration and use.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_visible_system_join_lists as survey
import check_visible_system_grouping_bodies_cli as grouped
import check_visible_system_join_bodies_cli as joined
import check_visible_system_joins_cli as joins
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_nominal_bodies_cli import body_contract
from check_visible_system_application_population import key

PRIOR = "02952f5096a34131f3d30a2822237280ab0661c75ae4796a37f0239b2bd3bf70"
SOURCES = "962459e67c3b25ddaca381ef926e6dda27f854e1480cca04d6da00fad7e27f53"
PRIOR_SYNTAX = "ae289a65606e83d024fbbae9346463cc9f00a12e5880d38e14674ea674a7176e"
SYNTAX = "3f6a8aac2485c763870f9d7569b9b266e59f67287e49db6362fd8a0ad2b2f998"
BEFORE = "951ad373c6de5831044e0e7f9cb0366d8c58d6514d1dfacb7dbabe6fbe8e8b2e"
PRIOR_NATIVE = "d760ceb02e7f671430c823ab47532522925ffd4293e0c62429dbfb21aa189a70"
NATIVE = "7d83f976f9ae1a5eeb240af02a4d393af5d288117a1576d20b4e4a6c3e009fab"
BINDINGS = "e5b0bb478aecc4e075607b411be51bd9f50015f39d2344e4d27244e7c5b4d7a6"
VIEWS = "5de88b5e60c2167cd8f32775ede57560143090b90de02302b4e5dbce9d7baa5b"
REASONS = {"system_column": 1188, "relation_source": 72, "plpgsql_query_expression": 36}
STATES = {"00000": 324, "42702": 324, "42703": 324, "42883": 324}
SHIFTS = {"42702->42703": 324, "00000->42703": 324, "42883->42703": 324}
PATHS = (["public"], ["pg_catalog"])
ALIASES = {"crossLeft": "sample", "crossRight": "src", "mixed": "src",
           "left": "src", "full": "sample", "aliased": "src"}
AMBIGUOUS = {"comma", "triple", "twoBare"}
HIDDEN = {"cross", "crossBoth", "twoJoins"}


def queries(attr):
    for label, query in survey.programs(attr):
        if label in ALIASES or label in AMBIGUOUS or label in HIDDEN:
            yield label, query
    a, b, c, d = (f"public.measurements AS {name}" for name in ("src", "ref", "sample", "extra"))
    for label, source in (
        ("left", f"{a}, {b} LEFT JOIN {c} ON ref.i = sample.i"),
        ("full", f"{a} FULL JOIN {b} USING (i), {c}"),
        ("aliased", f"{a}, ({b} JOIN {c} USING (i)) AS pair"),
        ("twoBare", f"{a}, {b} CROSS JOIN {c}, {d}"),
        ("twoJoins", f"{a} CROSS JOIN {b}, {c} CROSS JOIN {d}"),
    ):
        yield label, f"SELECT sys_score({attr}) AS v FROM {source}"


def wrappers(query):
    # Keep the direct SELECT unchanged, including the bare argument.
    for kind, sql in joined.bodies.wrappers(query, True):
        yield kind, sql.replace("RETURNS text LANGUAGE", "RETURNS boolean LANGUAGE")


def inventory(table):
    programs = [(attr, label, kind, sql) for attr in joins.calls.TYPES for label, query in queries(attr)
                for kind, sql in wrappers(query)]
    for path in PATHS:
        registry = dict(searchPath=path, definitions=joins.matrix.definitions("anyelement"))
        relation = dict(table, exposeUnqualified="public" in path)
        yield dict(tables=[relation], routineRegistry=registry), programs


def identities(table):
    for ctx, items in inventory(table):
        for _, _, _, sql in items:
            yield ctx, sql


def replay(binary, path, ctx, items):
    rows = typed(binary, path, [item[-1] for item in items], ctx)
    printed = typed(binary, path, [row["canonical"] for row in rows], ctx)
    for item, a, b in zip(items, rows, printed, strict=True):
        require(a["source"] == item[-1] and b["source"] == a["canonical"].removesuffix(";")
                and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                and body_contract(a["static"]) == body_contract(b["static"]), ("round trip", item))
    return list(zip(rows, printed, strict=True))


def evidence(db, apps, attr, label, query, raw, bindings, views):
    state, fields = raw
    require(fields == ([("v", 16)] if state == "00000" else []), (query, raw))
    if label in AMBIGUOUS or label in HIDDEN:
        require(state == ("42702" if label in AMBIGUOUS else "42703"), (query, raw))
        return {}
    alias = ALIASES[label]
    binding = bindings[attr]
    require(state in ("00000", "42883"), (query, raw))
    if state == "42883":
        # Qualify only the hidden routine so PostgreSQL can still show
        # which physical input supplies the unqualified system column.
        query = query.replace("sys_score(", "public.sys_score(", 1)
    # Inspect the actual Var selected by PostgreSQL before accepting the
    # sibling alias. The join itself occupies an entry in the range table.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + query)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
    target = tree.partition(":targetList ")[2].partition(" :override")[0]
    refs = re.findall(r":varno (\d+) :varattno (-?\d+) :vartype (\d+)", target)
    expected = ("1" if alias == "src" else "4", str(joins.calls.SYSTEM[attr]),
                str(joins.matrix.ATTR_TYPES[joins.calls.TYPES[attr]]))
    require(refs == [expected] and re.findall(r":funcid (\d+)", target) == [str(apps["sys_score"])],
            (query, refs, expected))
    views.append((query, alias, refs))
    if state == "42883":
        return dict(visibleMissing=dict(binding["visibleMissing"], relationAlias=alias))
    call, = binding["visibleSystemCalls"]
    return dict(visibleSystemCalls=[dict(call, relationAlias=alias)])


def stage_result(kind, state):
    return ("00000", state) if kind.startswith("plpgsql") else (state, None)


def run(binary, bins, tmp, prior, jobs):
    exe, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    native, tasks, traces, syntax, views = [], [], [], [], []
    old_syntax, before, old_native = [], [], []
    old_groups, groups = defaultdict(set), defaultdict(set)
    shifts, by_wrapper, by_form = Counter(), Counter(), Counter()
    stages, native_stages, states = Counter(), Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("""
            SELECT current_setting('check_function_bodies'), count(*)
              FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == ("on", 0), "expected fresh PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = joins.calls.table_snapshot(db)
        batches = list(inventory(table))
        ids = {key(ctx, sql) for ctx, sql in identities(table)}
        sources = {q for _, q in identities(table)}
        require(len(ids) == 1296 and len(sources) == 648 and fingerprint(batches) == SOURCES,
                "changed join-list body inputs")
        programs = [(a, label, sql) for a in joins.calls.TYPES for label, sql in queries(a)]
        for i, (ctx, items) in enumerate(batches):
            reg = ctx["routineRegistry"]
            search = reg["searchPath"]
            path = tmp / f"catalog-{i}.json"
            with db.transaction(force_rollback=True):
                apps = joins.matrix.install(db, "anyelement", reg["definitions"])
                db.execute("SET LOCAL search_path TO " + ", ".join(search))
                effective, = db.execute("SELECT current_schemas(true)").fetchone()
                require(effective == (search if "pg_catalog" in search else ["pg_catalog"] + search)
                        and [joins.calls.table_snapshot(db)] == ctx["tables"], ctx)
                bindings = {attr: joins.inner_call(db, apps, "anyelement", search, attr, None)
                            for attr in joins.calls.TYPES}
                rows = replay(binary, path, ctx, items)
                old = replay(prior, path, ctx, items) if prior else [None] * len(rows)
                chunks = groupby(zip(items, rows, old, strict=True), key=lambda item: item[0][:2])
                for (attr, label, query), (pair, group) in zip(programs, chunks, strict=True):
                    require(pair == (attr, label), pair)
                    raw = joined.bodies.observe(db, query)
                    native.append(raw)
                    state, _ = raw
                    calls = evidence(db, apps, attr, label, query, raw, bindings, views)
                    traces.append(calls)
                    for (_, _, kind, source), (a, b), previous in group:
                        printed = a["canonical"]
                        require(printed.count(",") == source.count(",")
                                and printed.count(" CROSS JOIN ") == source.count(" CROSS JOIN "),
                                ("changed embedded join operators", source, printed))
                        syntax.append((a["ast"], printed))
                        groups[i, fingerprint(a["ast"])].add(state)
                        target = stage_result(kind, state)
                        for row, sql in ((a, source), (b, a["canonical"])):
                            result = joined.bodies.observe_program(db, kind, sql)
                            require(result == target, (search, source, sql, target, result))
                            native.append(result)
                            stage = "do" if kind == "do" else "plpgsql-creation" if result[1] else "sql-creation"
                            native_stages[stage + "/" + result[0]] += 1
                            if result[1]:
                                native_stages["plpgsql-first-use/" + result[1]] += 1
                            tasks.append((path, row, sql, kind, state, calls))
                        states[state] += 1
                        stages[kind + "/" + state] += 1
                        if previous:
                            left, right = previous
                            before.append((left["static"], right["static"]))
                            old_syntax.append((left["ast"], left["canonical"]))
                            old_groups[i, fingerprint(left["ast"])].add(state)
                            # The previous printer exposed only a joined row in
                            # every form, including places with bare siblings.
                            printed = joined.bodies.observe_program(db, kind, left["canonical"])
                            require(printed == stage_result(kind, "42703"), (source, target, printed))
                            old_native.append((target, printed))
                            if target != printed:
                                shifts[state + "->42703"] += 1
                                by_wrapper[kind] += 1
                                by_form[label] += 1
    total = sum(states.values())
    require(total == len(ids) and states == STATES and fingerprint(native) == NATIVE
            and len(native) == 2 * total + 144 and len(tasks) == 2 * total and len(stages) == 36,
            ("join-list body stages", states, stages, native_stages))
    require(len(views) == 72 and fingerprint(views) == VIEWS, "changed join-list view evidence")
    require(fingerprint(traces) == BINDINGS and all(len(outcomes) == 1 for outcomes in groups.values()),
            "changed bare system-column binding or conflicting typed AST")
    require(fingerprint(syntax) == SYNTAX, ("changed join-list body syntax", fingerprint(syntax)))
    if prior:
        previous = [body_contract(a) for a, _ in before]
        require(fingerprint(before) == BEFORE and all(r["status"] == "unsupported" for r in previous)
                and Counter(r["diagnostic"]["code"] for r in previous) == REASONS, "changed prior body decisions")
        require(fingerprint(old_syntax) == PRIOR_SYNTAX and fingerprint(old_native) == PRIOR_NATIVE
                and shifts == SHIFTS and sum(len(v) > 1 for v in old_groups.values()) == 216
                and by_wrapper == {kind: 108 for kind, _ in wrappers("SELECT true")}
                and by_form == {label: 108 for label in AMBIGUOUS | set(ALIASES)},
                ("changed prior printed outcomes", shifts, by_wrapper, by_form))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        reports = list(pool.map(lambda item: grouped.verify(binary, item), tasks))
    require(digest(binary) == exe and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "executable changed during replay")
    return dict(serverVersion=160015, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                matrixDriverSha256=digest(Path(joins.matrix.__file__)), bodyDriverSha256=digest(Path(joined.bodies.__file__)),
                stockBodyDriverSha256=digest(Path(joined.bodies.stock.__file__)),
                groupingBodyDriverSha256=digest(Path(grouped.__file__)), joinDriverSha256=digest(Path(joins.__file__)),
                joinBodyDriverSha256=digest(Path(joined.__file__)), surveyDriverSha256=digest(Path(survey.__file__)),
                binarySha256=exe, priorBinarySha256=PRIOR, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=NATIVE, priorReportsSha256=BEFORE, reportsSha256=fingerprint(reports),
                bindingsSha256=BINDINGS, contexts=total, contextsSha256=fingerprint(sorted(ids)), distinctSources=len(sources),
                priorSyntaxSha256=PRIOR_SYNTAX, priorNativeSha256=PRIOR_NATIVE, priorCanonicalChecks=len(old_native),
                priorCanonicalStateDifferences=sum(SHIFTS.values()), priorCanonicalShifts=SHIFTS, priorConflictingAstGroups=216,
                canonicalStateDifferences=0, conflictingAstGroups=0, priorReasons=REASONS, resolvedStates=states,
                stages=stages, deferred=0, nativeStages=native_stages, typedChecks=2 * total, nativeChecks=2 * total,
                descriptorChecks=len(traces), viewsSha256=VIEWS, viewChecks=len(views), assuranceChecks=4 * total)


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
    print(report["contexts"], "join-list bodies", report["resolvedStates"], "prior shifts", report["priorCanonicalShifts"])
