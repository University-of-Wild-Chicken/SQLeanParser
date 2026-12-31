#!/usr/bin/env python3
"""Check DISTINCT and DISTINCT ON target identity against PostgreSQL 16.15.

The same expression may occupy two different target positions. Check the
position PostgreSQL actually references through its stored view trees in
addition to analysis errors, output fields and visible call evidence.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_visible_system_applications_cli as matrix
import check_visible_system_grouping_edges_cli as edges
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

PRIOR = "a2879c570e2ebf1403833614c357bba1e238b3ca5681ad00a878605b556697fb"
SOURCES = "0e9758996b61c023ca2fa2ddf8b91e0dee40b6e9ae6647a6197484e0f652786b"
SYNTAX = "d4d0e291aba88dc8a3bc0885d70f859657836c9e9136206520bc2167665cece6"
BEFORE = "334d3fb86072d17a26ae675c6de3b5cec1bd8d57e2a20496ec6e9ccd3d387166"
NATIVE = "7f1963e519b69f52d1250bd20d13853d6bc192b6bc0b2452e480186a3f52b5e3"
BINDINGS = "5fd140a94618438e87c5baa0a4866338bace36c63e372be6e1b581039008585b"
VIEWS = "ceddaa32d0aa9f1c4a9c271786fdefb1f1b9a6efe4740f1bdf683fe2e03be847"
REASONS = {"whole_row_function": 310, "group_by": 90}
STATES = {"00000": 200, "42702": 20, "42803": 30, "42P10": 150}


def programs(attr, other):
    raw = "m." + attr
    f, g = f"sys_score({raw})", f"sys_score(m.{other})"
    q, r, a = "public." + f, "r2." + f, f"public.abs({raw})"
    single = f + " AS chosen"
    duplicate = single + ", " + f + " AS again"
    mixed = single + ", m.i AS serial_no"
    shadow = f + " AS i, m.i AS raw_i"
    same = single + ", " + f + " AS chosen"
    ambiguous = single + ", " + g + " AS chosen"
    # Target list, ON list, ordering, optional grouping, WHERE, HAVING.
    for name, target, on, order, *extras in (
        ("plainPosition", duplicate, "", "2, 1"),
        ("plainExpression", single, "", f),
        ("plainOrdinary", mixed, "", "m.i, chosen DESC"),
        ("plainHidden", single, "", "m.label"),
        ("plainSchema", single, "", q),
        ("plainOtherArg", single, "", g),
        ("firstVsSecond", duplicate, "1", "2"),
        ("secondVsExpression", duplicate, "2", f),
        ("firstVsExpression", duplicate, "1", f),
        ("secondByAlias", duplicate, "again", "2, chosen"),
        ("secondVsFirst", duplicate, "again", "chosen"),
        ("bothPositions", duplicate, "1, 2", "2"),
        ("bothBeforeExtra", duplicate, "1, 2", "2, m.i"),
        ("sameName", same, "chosen", "1"),
        ("sameNameVsPosition", same, "2", "chosen"),
        ("ambiguousOn", ambiguous, "chosen", "1"),
        ("ambiguousOrder", ambiguous, "1", "chosen"),
        ("aliasShadowsInput", shadow, "i", "1"),
        ("qualifiedInput", shadow, "m.i", "i"),
        ("qualifiedAlias", shadow, "2", "m.i, i"),
        ("reordered", mixed, f"{f}, m.i", "2 DESC, chosen, m.label"),
        ("onlyPrefix", mixed, "chosen, serial_no", "m.i"),
        ("interruptedPrefix", mixed, "1, 2", "2, m.label, chosen"),
        ("extraBeforeMissing", mixed, "1, 2", "2, m.label"),
        ("repeatedOn", mixed, f"chosen, 1, {f}", "1, m.label"),
        ("repeatedOrder", mixed, "2, chosen", "1 DESC, chosen, 2, m.label"),
        ("noOrder", single, g, ""),
        ("hiddenKey", single, g, g + ", chosen"),
        ("sameSchema", single, q, "chosen"),
        ("otherSchema", single, r, f),
        ("sameInput", single, a, f),
        ("groupedProjection", duplicate, "again", "2", "1"),
        ("groupedAlias", shadow, "i", "1", "i"),
        ("groupedBoth", shadow, "i", "1", "i, 1"),
        ("groupedExtra", single, "chosen", "1, m.label", "1"),
        ("groupedHidden", single, g, g, "1"),
        ("groupedRaw", single, a, a, raw),
        ("plainBeforeGrouping", single, "", "m.i", "m.i"),
        ("onBeforeGrouping", single, "1", "m.i", "m.i"),
        ("clauseOrder", single, q, f, raw + ", " + q, g, a),
    ):
        group, where, having = (extras + [""] * 3)[:3]
        distinct = f" ON ({on})" if on else ""
        sql = f"SELECT DISTINCT{distinct} {target} FROM public.measurements AS m"
        for prefix, expr in (("WHERE", where), ("GROUP BY", group), ("HAVING", having), ("ORDER BY", order)):
            if expr:
                sql += f" {prefix} {expr}"
        # Each written call is visited, even when an equivalent target
        # exists. An ordinal or alias does not cause a second visit.
        fragments = [m[0] for clause in (target, where, having, order, group, on) for m in edges.CALL.finditer(clause)]
        yield name, sql, fragments


def batches(table):
    columns = {sig: (attr, other) for sig, attr, other in edges.SIGNATURES}
    for signature, context, _ in edges.batches(table):
        yield signature, context, list(programs(*columns[signature]))


def inventory(table):
    for _, context, items in batches(table):
        for _, sql, _ in items:
            yield context, sql


def view(db, sql, fields):
    # Give duplicate output names unique view column names. References
    # in the SELECT itself still bind to the original output names.
    names = ", ".join(f"v{i}" for i in range(len(fields)))
    with db.transaction(force_rollback=True):
        db.execute(f"CREATE TEMP VIEW observed({names}) AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
    body = tree.partition(":targetList ")[2].partition(" :limitOffset")[0]
    targets = re.findall(r":resno (\d+) :resname (?:\w+|<>) :ressortgroupref (\d+) [^{}]*?:resjunk (true|false)", body)
    require([int(i) for i, _, junk in targets if junk == "false"] == list(range(1, len(fields) + 1)), (sql, targets))
    positions = {ref: int(i) for i, ref, _ in targets if ref != "0"}
    require(len(positions) == sum(ref != "0" for _, ref, _ in targets), (sql, targets))
    links = {}
    for clause in ("groupClause", "distinctClause", "sortClause"):
        part = body.partition(":" + clause + " ")[2]
        refs = re.findall(r":tleSortGroupRef (\d+)", part.partition(")")[0]) if part.startswith("(") else []
        links[clause] = [positions[ref] for ref in refs]
    require(links["distinctClause"] and bool(links["sortClause"]) == (" ORDER BY " in sql)
            and bool(links["groupClause"]) == (" GROUP BY " in sql), (sql, targets, links))
    return ":hasDistinctOn true" in tree, targets, links


def trace(fragments, witnesses):
    entries = [e for fragment in fragments for e in witnesses[fragment]["visibleSystemCalls"]]
    return dict(visibleRoutines=[], visibleSystemCalls=entries)


def verify(row, native, expected):
    sql, report = row["source"], row["static"]
    state, fields = native
    require(report.get("profile") == PROFILE and report["assurance"] == "declarative"
            and report["externalConditions"], (sql, report))
    actual = {k: v for k, v in report.items() if k.startswith("visible")}
    require(actual == expected, (sql, actual, expected))
    if state == "00000":
        columns = [dict(name=n, type={16: "bool", 23: "int32", 25: "text"}[t], nullable=True) for n, t in fields]
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["catalogUnchanged"] and report["typePrecision"] == "exact" and "diagnostic" not in report
                and report["outputColumns"] == columns and report["outputCollations"] ==
                ["default" if t == 25 else None for _, t in fields], (sql, native, report))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and not {"outputColumns", "outputCollations"}.intersection(report), (sql, native, report))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    before, checks, observations, traces, views = [], [], [], [], []
    kinds = {}
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE SCHEMA r2")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        groups = list(batches(table))
        identities = {key(c, q) for c, q in inventory(table)}
        require(fingerprint(groups) == SOURCES and len(identities) == 400, "changed DISTINCT inputs")
        probes = 0
        for i, (sig, ctx, items) in enumerate(groups):
            with db.transaction(force_rollback=True):
                witnesses = edges.bindings(db, sig, ctx["routineRegistry"], [(k, q) for k, q, _ in items])
                probes += sum("visibleSystemCalls" in w for w in witnesses.values())
                path = tmp / f"schema-{i}.json"
                sqls = [sql for _, sql, _ in items]
                rows = calls.replay(binary, path, ctx, sqls)
                if prior:
                    for r, p in zip(rows, calls.replay(prior, path, ctx, sqls), strict=True):
                        require(all(r[k] == p[k] for k in ("ast", "canonical")), ("syntax changed", r["source"]))
                        before.append(p["static"])
                for (kind, sql, fragments), row in zip(items, rows, strict=True):
                    observed = calls.observe(db, sql)
                    require(calls.observe(db, row["canonical"]) == observed, ("native round trip", sql))
                    if observed[0] == "00000":
                        stored = view(db, sql, observed[1])
                        require(stored == view(db, row["canonical"], observed[1]), ("changed view", sql))
                        views.append(stored)
                    traces.append(trace(fragments, witnesses))
                    verify(row, observed, traces[-1])
                    observations.append(observed)
                    checks.append((path, row))
                    kinds.setdefault(kind, Counter())[observed[0]] += 1
    total = len(checks)
    require(total == len(identities) and fingerprint(observations) == NATIVE
            and fingerprint([(r["ast"], r["canonical"]) for _, r in checks]) == SYNTAX, "changed DISTINCT observations")
    if prior:
        require(fingerprint(before) == BEFORE and all(r["status"] == "unsupported" for r in before)
                and Counter(r["diagnostic"]["code"] for r in before) == REASONS, "changed prior DISTINCT reports")
    require(fingerprint(traces) == BINDINGS and fingerprint(views) == VIEWS, "changed DISTINCT references")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(digest(binary) == start and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "changed executable")
    states = Counter(state for state, _ in observations)
    require(states == STATES and len(views) == states["00000"], "changed DISTINCT outcomes")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                edgeDriverSha256=digest(Path(edges.__file__)), viewsSha256=VIEWS, viewChecks=2*len(views),
                sharedDriverSha256=digest(Path(calls.__file__)), contexts=total, contextsSha256=fingerprint(sorted(identities)),
                distinctSources=len({r["source"] for _, r in checks}), priorReasons=REASONS, sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, nativeSha256=NATIVE, priorReportsSha256=BEFORE, bindingsSha256=fingerprint(traces),
                reportsSha256=fingerprint([r["static"] for _, r in checks]), nativeStates=states, resolvedStates=states,
                deferred=0, groups=kinds, storedCallProbes=probes, typedChecks=2*total, nativeChecks=2*total,
                assuranceChecks=4*total)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "DISTINCT cases", report["resolvedStates"])
