#!/usr/bin/env python3
"""Check PostgreSQL window scope, inheritance, placement and frame boundaries."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_visible_system_windows as survey
import check_visible_system_applications_cli as matrix
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

PRIOR = "d8924f93de4ec7bdc2d515d25d1d02486f28d16c1e70c0173221a8e90ebac749"
SOURCES = "892c682a3501967df48dc6fb0cd166845dc7f4ea0c23cb86e93dbf1398f73191"
# Syntax includes the five retained controls per attribute at the end of each batch.
SYNTAX = "a65be0d765db71cbe58b44f61b86334980f2e2a8655c1a851d45936423a117d5"
NATIVE = "e21d3bc6aacaa026de32f5c5067b83e6415f8bf6a5727be09bf0a4a95519c6ee"
BEFORE = "21326b760b613ec2b2d41c3435bad6fcd6f40666e362fc7d5ba085222b43448f"
RETAINED = "237fd79952fc7f7c292defa1a2865bb8268d7ac810c8f773680a5701b234f668"
BINDINGS = "bd120ae20c4e944b345a912eea6ad5d3b954cd6a94413fa7241a0f2a387ced18"
VIEWS = "43771622250a7f8073d5b2fff78103434e4d3b8ac1a69268514e31894272a6a2"

REASONS = {"whole_row_function": 360, "window.declarations": 288, "window_query": 48,
           "aggregate_having": 24, "group_key": 24}
STATES = {"00000": 360, "42P20": 240, "42703": 48, "42803": 24, "42P10": 24, "42804": 24, "0A000": 24}
TYPES = {16: "bool", 20: "bigint"}


def other(attr):
    attrs = list(calls.TYPES)
    return attrs[(attrs.index(attr) + 1) % len(attrs)]


def programs(attr):
    f = f"sys_score(m.{attr})"
    g = f"public.sys_score(m.{other(attr)})"
    for name, expr, clause in (
        ("inherit", "row_number() OVER sub", f" WINDOW base AS (PARTITION BY {f}), sub AS (base ORDER BY m.i)"),
        ("inlineInherit", "rank() OVER (base ORDER BY m.i)", f" WINDOW base AS (PARTITION BY {f})"),
        ("frameRef", "row_number() OVER w", f" WINDOW w AS (ORDER BY {f} ROWS CURRENT ROW)"),
        ("frameCopy", "row_number() OVER (w)", f" WINDOW w AS (ORDER BY {f} ROWS CURRENT ROW)"),
        ("unused", f, " WINDOW w AS (ORDER BY m.i)"),
        ("having", "count(*)", f" HAVING lag({f}) OVER ()"),
        ("group", "count(*)", f" GROUP BY lag({f}) OVER ()"),
        ("groupPosition", f"lag({f}) OVER ()", " GROUP BY 1"),
        ("nestedWindow", f"lag(lag({f}) OVER ()) OVER ()", ""),
        ("nestedAggregate", f"count(lag({f}) OVER ())", ""),
        ("nestedOrder", f"row_number() OVER (ORDER BY lag({f}) OVER ())", ""),
        ("nestedPartition", f"rank() OVER (PARTITION BY lag({f}) OVER ())", ""),
        ("aliasPartition", f"{f} AS score, row_number() OVER (PARTITION BY score)", ""),
        ("aliasOrder", f"{f} AS score, rank() OVER (ORDER BY score)", ""),
        ("inputPartition", f"{f} AS i, rank() OVER (PARTITION BY i)", ""),
        ("inputOrder", f"{f} AS i, row_number() OVER (ORDER BY i)", ""),
        ("outputSort", f"{f} AS score, row_number() OVER (ORDER BY m.i)", " ORDER BY score"),
        ("partitionOrder", f"row_number() OVER (PARTITION BY {f} ORDER BY {g} DESC)", ""),
        ("argOrder", f"lag({f}) OVER (ORDER BY {g})", ""),
        ("targetAndNamed", f"{f} AS score, rank() OVER w", f" WINDOW w AS (ORDER BY {g})"),
        ("filterPartition", f"count(*) FILTER (WHERE {f}) OVER (PARTITION BY {g})", ""),
        ("rows", f"lag({f}) OVER (ORDER BY m.i ROWS BETWEEN 2 PRECEDING AND 1 FOLLOWING EXCLUDE TIES)", ""),
        ("groups", f"count({f}) OVER (ORDER BY m.i GROUPS 1 PRECEDING)", ""),
        ("range", f"count({f}) OVER (ORDER BY m.i RANGE 1 PRECEDING)", ""),
        ("frameVar", f"lag({f}) OVER (ORDER BY m.i ROWS m.i PRECEDING)", ""),
        ("frameBool", f"count({f}) OVER (ROWS TRUE PRECEDING)", ""),
        ("rangeNoOrder", f"count({f}) OVER (RANGE 1 PRECEDING)", ""),
        ("groupsNoOrder", f"count({f}) OVER (GROUPS CURRENT ROW)", ""),
        ("rangeMultiple", f"count({f}) OVER (ORDER BY m.i, m.n RANGE 1 PRECEDING)", ""),
        ("rangeBool", f"row_number() OVER (ORDER BY {f} RANGE 1 PRECEDING)", ""),
        ("slotNumber", f"lag({f}) OVER (ORDER BY 2)", ""),
    ):
        yield name, f"SELECT {expr} AS v FROM public.measurements AS m{clause}"


def retained(attr):
    """Name checks already covered by the stock window contract."""
    f = f"sys_score(m.{attr})"
    for name, expr, clause in (
        ("replacePartition", f"lag({f}) OVER (w PARTITION BY m.flag)", " WINDOW w AS ()"),
        ("replaceOrder", f"lag({f}) OVER (w ORDER BY m.flag)", " WINDOW w AS (ORDER BY m.i)"),
        ("forward", f"lag({f}) OVER w", " WINDOW w AS (base), base AS ()"),
        ("missing", f"lag({f}) OVER unknown_window", ""),
        ("duplicate", f"lag({f}) OVER w", " WINDOW w AS (), w AS ()"),
    ):
        yield name, f"SELECT {expr} AS v FROM public.measurements AS m{clause}"


def batches(table):
    cases = [(attr, label, sql) for attr in calls.TYPES for label, sql in programs(attr)]
    for sig in ("anyelement", "anycompatible"):
        for path in matrix.survey.PATHS:
            registry = dict(searchPath=path, definitions=matrix.definitions(sig))
            yield sig, dict(tables=[table], routineRegistry=registry), cases


def inventory(table):
    for _, ctx, items in batches(table):
        for _, _, sql in items:
            yield ctx, sql


def retained_inventory(table):
    for _, ctx, _ in batches(table):
        for attr in calls.TYPES:
            for _, sql in retained(attr):
                yield ctx, sql


def install(db, sig, ctx):
    registry = ctx["routineRegistry"]
    path = registry["searchPath"]
    apps = matrix.install(db, sig, registry["definitions"])
    db.execute("SET LOCAL search_path TO " + ", ".join(path))
    effective, = db.execute("SELECT current_schemas(true)").fetchone()
    require(effective == (path if "pg_catalog" in path else ["pg_catalog"] + path), effective)
    # Even for ill-placed windows verify the inner overload independently.
    witnesses = {}
    for attr in calls.TYPES:
        for ns in (None, "public"):
            name = "public.sys_score" if ns else "sys_score"
            sql = f"SELECT {name}(m.{attr}) AS v FROM public.measurements AS m"
            result = calls.observe(db, sql)
            require(result == ("00000", [("v", 16)]), (sql, result))
            fact = dict(kind="scalar", oid=apps["sys_score"], argument=matrix.ATTR_TYPES[calls.TYPES[attr]],
                        result=16, many=False)
            calls.probe(db, sql, attr, fact)
            item, = matrix.binding(sig, path, "sys_score", attr, ns, result)["visibleSystemCalls"]
            witnesses[attr, ns] = item
    return apps["sys_score"], witnesses


def trace(witnesses, attr, label):
    first = witnesses[attr, None]
    second = witnesses[other(attr), "public"]
    # Window ORDER BY is transformed before PARTITION BY. The argument or
    # FILTER of the window function has already been analyzed in a target.
    if label == "partitionOrder":
        return [second, first]
    if label in ("argOrder", "targetAndNamed", "filterPartition"):
        return [first, second]
    return [first]


# Native pg_proc OIDs, frameOptions and target references are stable on the
# pinned server. Application OIDs are checked live, then excluded from hashes.
FUNCTIONS = {
    "inherit": 3100, "inlineInherit": 3101, "frameRef": 3100, "inputPartition": 3101,
    "inputOrder": 3100, "outputSort": 3100, "partitionOrder": 3100, "argOrder": 3106,
    "targetAndNamed": 3101, "filterPartition": 2803, "rows": 3106, "groups": 2147,
    "range": 2147, "slotNumber": 3106,
}
FRAMES = {"rows": 149525, "groups": 3081, "range": 3075, "frameRef": 1541}


def view(db, oid, sql, label, fields, expected):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        cols = db.execute("""
            SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
             WHERE attrelid='pg_temp.observed'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
    require(cols == [(n, t, 0) for n, t in fields], (sql, cols))
    body = tree.partition(":targetList ")[2].partition(" :distinctClause")[0]
    targets, _, windows = body.partition(" :windowClause ")
    args = re.findall(r"{FUNCEXPR :funcid (\d+) :funcresulttype 16 [^{}]*:args "
                      r"\({VAR :varno 1 :varattno (-?\d+) :vartype (\d+)", targets)
    attrs = [item["systemColumn"] for item in expected]
    require(args == [(str(oid), str(calls.SYSTEM[a]), str(matrix.ATTR_TYPES[calls.TYPES[a]])) for a in attrs],
            (sql, args, expected))
    functions = [int(x) for x in re.findall(r":winfnoid (\d+)", targets)]
    refs = [int(x) for x in re.findall(r":tleSortGroupRef (\d+)", windows)]
    frame = [int(x) for x in re.findall(r":frameOptions (\d+)", windows)]
    winref = [int(x) for x in re.findall(r":winref (\d+)", body)]
    inherited = label in ("inherit", "inlineInherit")
    required_refs = {"outputSort": [2], "partitionOrder": [2, 1]}.get(label, [1])
    require(functions == ([] if label == "unused" else [FUNCTIONS[label]])
            and refs == ([1, 1, 2] if inherited else required_refs)
            and frame == ([1058, 1058] if inherited else [FRAMES.get(label, 1058)])
            and winref == ([2, 1, 2] if inherited else [1] if label == "unused" else [1, 1]),
            (sql, functions, refs, frame, winref))
    links = re.findall(r":resname (\w+|<>) :ressortgroupref (\d+) [^{}]*?:resjunk (true|false)", targets)
    if label in ("inputPartition", "inputOrder", "outputSort"):
        # The window sees the input column i, even with a boolean output
        # named i. An outer ORDER BY can instead reuse the output score.
        outer = label == "outputSort"
        first = ("score", "1", "false") if outer else ("i", "0", "false")
        require(links == [first, ("v", "0", "false"), ("<>", "2" if outer else "1", "true")]
                and "{TARGETENTRY :expr {VAR :varno 1 :varattno 1 :vartype 23 " in targets
                and (":partitionClause ({SORTGROUPCLAUSE" in windows) == (label == "inputPartition"),
                (sql, links, windows))
    if label == "slotNumber":
        require("{TARGETENTRY :expr {CONST :consttype 23 " in targets, sql)
    if label == "range":
        require(":startInRangeFunc 4128 " in windows, sql)
    return cols, attrs, functions, refs, frame, winref, links


def verify(row, native, expected):
    sql, report = row["source"], row["static"]
    state, fields = native
    evidence = {k: v for k, v in report.items() if k.startswith("visible")}
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report["externalConditions"] and evidence == dict(visibleRoutines=[], visibleSystemCalls=expected),
            (sql, expected, report))
    if state == "00000":
        # The only boolean outputs are application results and lag(), all nullable.
        # The int8 results come from rank, row_number and count, all non-null.
        columns = [dict(name=n, type=TYPES[t], nullable=t == 16) for n, t in fields]
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["typePrecision"] == "exact" and report["catalogUnchanged"]
                and report["outputColumns"] == columns and report["outputCollations"] == [None] * len(fields)
                and "diagnostic" not in report, (sql, columns, report))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and not {"outputColumns", "outputCollations"}.intersection(report), (sql, native, report))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    native, before, syntax, bindings, views, checks = [], [], [], [], [], []
    kept, retained_states = [], Counter()
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        cases = list(batches(table))
        controls = [(attr, label, q) for attr in calls.TYPES for label, q in retained(attr)]
        for i, (sig, ctx, items) in enumerate(cases):
            with db.transaction(force_rollback=True):
                oid, witnesses = install(db, sig, ctx)
                schema = tmp / f"catalog-{i}.json"
                sql = [q for _, _, q in items + controls]
                rows = calls.replay(binary, schema, ctx, sql)
                old = calls.replay(prior, schema, ctx, sql) if prior else None
                for j, ((attr, label, q), row) in enumerate(zip(items + controls, rows, strict=True)):
                    result = calls.observe(db, q)
                    require(result == calls.observe(db, row["canonical"]), ("native round trip", q))
                    syntax.append((row["ast"], row["canonical"]))
                    if prior:
                        require(all(old[j][k] == row[k] for k in ("ast", "canonical")), ("changed syntax", q))
                    if j >= len(items):
                        report = row["static"]
                        require(report["status"] == "invalid" and report["evidence"] == "none"
                                and report["diagnostic"]["code"] == "postgresql." + result[0]
                                and (not prior or report == old[j]["static"]), (q, result, report))
                        retained_states[result[0]] += 1
                        kept.append((schema, row))
                        continue
                    if prior:
                        before.append(old[j]["static"])
                    expected = trace(witnesses, attr, label)
                    verify(row, result, expected)
                    if result[0] == "00000":
                        left, right = [view(db, oid, form, label, result[1], expected) for form in (q, row["canonical"])]
                        require(left == right, ("changed window plan", q))
                        views.append(left)
                    native.append(result)
                    bindings.append(expected)
                    checks.append((schema, row))
    states = Counter(s for s, _ in native)
    ids = {key(ctx, q) for ctx, q in inventory(table)}
    retained_ids = {key(ctx, q) for ctx, q in retained_inventory(table)}
    earlier = {key(ctx, q) for ctx, q in survey.inventory(table)}
    size = len(ids)
    require(not ids & retained_ids and not earlier & (ids | retained_ids), "overlapping window inventories")
    require(fingerprint(cases) == SOURCES and fingerprint(syntax) == SYNTAX and fingerprint(native) == NATIVE
            and states == STATES and len(checks) == size == 744, "window edge inventory changed")
    require(fingerprint(views) == VIEWS and len(views) == states["00000"] and fingerprint(bindings) == BINDINGS,
            "changed window bindings or view plans")
    require(len(kept) == len(retained_ids) == 120 and retained_states == {"42P20": 72, "42704": 48}
            and fingerprint([r["static"] for _, r in kept]) == RETAINED, "retained name checks changed")
    if prior:
        require(fingerprint(before) == BEFORE and all(r["status"] == "unsupported" for r in before)
                and Counter(r["diagnostic"]["code"] for r in before) == REASONS, "predecessor changed")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda item: matrix.tiers(binary, *item), checks + kept):
            pass
    require(start == digest(binary) and pg == digest(bins / "postgres")
            and (not prior or digest(prior) == PRIOR), "changed executable")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), surveyDriverSha256=digest(Path(survey.__file__)),
                contexts=size, contextsSha256=fingerprint(sorted(ids)), priorReasons=REASONS,
                distinctSources=len({r["source"] for _, r in checks}), sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=NATIVE, priorReportsSha256=BEFORE, bindingsSha256=BINDINGS, viewsSha256=VIEWS,
                reportsSha256=fingerprint([r["static"] for _, r in checks]), nativeStates=states, resolvedStates=states,
                deferred=0, typedChecks=2*size, nativeChecks=2*size, assuranceChecks=4*size, viewChecks=2*len(views),
                innerCallChecks=len(cases)*len(calls.TYPES)*2,
                retainedControls=dict(contexts=len(kept), contextsSha256=fingerprint(sorted(retained_ids)),
                                      nativeStates=retained_states, reportsSha256=RETAINED,
                                      typedChecks=2*len(kept), nativeChecks=2*len(kept), assuranceChecks=4*len(kept)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "window edge contexts", result["resolvedStates"])
