#!/usr/bin/env python3
"""Compare correlated system-column predicates in SQL and PL/pgSQL bodies."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_visible_system_grouping_bodies_cli as grouped
import check_visible_system_join_list_bodies_cli as lists
import check_visible_system_joins_cli as joins
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_nominal_bodies_cli import body_contract
from check_visible_system_application_population import key

PRIOR = "bb9607d171752aaef13179b4ea30c59d2d1e8a7dfdb112c873449c36b3c84e5b"
CONTEXTS = "0227596401186e32f94bce1b24703692ad75f758498585dc088e9eeb9d5ab4c9"
SOURCES = "f46600333bab7b11e4195511da45b2a07225476464d84197267797592ef3a61a"
SYNTAX = "9dbb023e370e9989021aa64d4e93b3581d85017067bb9548c5b36e9d6ec2daff"
BEFORE = "9e3cbb75ce8da4a14f20f6734276715fa430e93556e8222688be305fed793f56"
NATIVE = "83a28820d411c6b493fc283275e8aaed40d1fd9547706c2df7083f84c357c93c"
BINDINGS = "8aadf1f7559fc8773bc323f256995e269ac3cb6ae5c79751ac5a61d96d4dbce0"
VIEWS = "3c567a17b949ce6638c83b0a67dd3773c72e32157a62cc03e7646713b02d9c7f"
REASONS = {"subquery_correlation": 936, "plpgsql_query_expression": 504, "relation_source": 144,
           "plpgsql_query_shape": 72, "whole_row_function": 72}
STATES = {"00000": 594, "42702": 108, "42703": 324, "42P01": 216, "42883": 486}
PATHS = (["public"], ["pg_catalog"])
ERRORS = {
    "ambiguous": "42702", "bareJoin": "42703", "joinAlias": "42703", "hidden": "42P01",
    "absentAlias": "42P01", "nestedHidden": "42703",
}


def queries(attr):
    a, b, c = (f"public.measurements AS {name}" for name in ("src", "ref", "extra"))
    pair = f"{a} JOIN {b} USING (i)"
    left = f"{a} LEFT JOIN {b} ON src.i = ref.i"

    def exists(argument, name="sys_score"):
        return f"EXISTS (SELECT 1 WHERE {name}({argument}))"

    src, ref, bare = exists("src." + attr), exists("ref." + attr), exists(attr)
    nested = f"EXISTS (SELECT 1 WHERE NOT {ref})"
    for label, target, source in (
        ("qualified", src, a),
        ("bare", bare, a),
        ("negated", "NOT " + ref, left),
        ("nested", nested, f"{a}, {b}"),
        ("mixed", bare, f"{left}, {c}"),
        ("public", exists("src." + attr, "public.sys_score"), pair),
        ("ambiguous", bare, f"{a}, {b}"),
        ("bareJoin", bare, pair),
        ("joinAlias", exists("combined." + attr), f"({pair}) AS combined"),
        ("hidden", src, f"({pair}) AS combined"),
        ("absentAlias", exists("missing." + attr), a),
        ("nestedHidden", f"EXISTS (SELECT 1 WHERE NOT {bare})", left),
    ):
        yield label, f"SELECT {target} AS v FROM {source}"
    yield "where", f"SELECT src.flag AS v FROM {a} WHERE {src}"
    yield "whereNot", f"SELECT ref.flag AS v FROM {a}, {b} WHERE NOT {ref}"
    yield "whereNested", f"SELECT src.flag AS v FROM {pair} WHERE {nested}"
    yield "both", f"SELECT public.sys_score(src.{attr}) AS v FROM {left} WHERE {ref}"


def inventory(table):
    programs = [(attr, label, kind, sql) for attr in joins.calls.TYPES for label, query in queries(attr)
                for kind, sql in lists.wrappers(query)]
    for path in PATHS:
        registry = dict(searchPath=path, definitions=joins.matrix.definitions("anyelement"))
        relation = dict(table, exposeUnqualified="public" in path)
        yield dict(tables=[relation], routineRegistry=registry), programs


def identities(table):
    for ctx, items in inventory(table):
        for _, _, _, sql in items:
            yield ctx, sql


# The join RTE occupies index 3. In the mixed list, only the fourth
# range-table entry exposes an unqualified system attribute.
SITES = {
    "qualified": ("src", 1), "bare": ("src", 1), "negated": ("ref", 1), "nested": ("ref", 2),
    "mixed": ("extra", 1), "public": ("src", 1), "where": ("src", 1), "whereNot": ("ref", 1),
    "whereNested": ("ref", 2), "both": ("ref", 1),
}
INDEX = {"src": 1, "ref": 2, "extra": 4}
VAR = re.compile(
    r"\{FUNCEXPR :funcid (\d+) :funcresulttype 16 [^{}]*:args \(\{VAR :varno (\d+) "
    r":varattno (-?\d+) :vartype (\d+) [^{}]*:varlevelsup (\d+) "
)


def state(schema, label):
    if label in ERRORS:
        return ERRORS[label]
    return "00000" if schema == "public" or label == "public" else "42883"


def view(db, oid, query, attr, label, hidden):
    # A hidden name cannot be stored. Qualifying that routine alone lets
    # PostgreSQL show which outer Var was found before lookup failed.
    qualified = re.sub(r"(?<!\.)\bsys_score\(", "public.sys_score(", query) if hidden else query
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + qualified)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
    refs = [tuple(map(int, fields)) for fields in VAR.findall(tree)]
    attrno, attrtype = joins.calls.SYSTEM[attr], joins.matrix.ATTR_TYPES[joins.calls.TYPES[attr]]
    sites = [SITES[label]] + ([("src", 0)] if label == "both" else [])
    expected = [(oid, INDEX[name], attrno, attrtype, depth) for name, depth in sites]
    # PostgreSQL serializes the join tree (including WHERE) before the
    # target list. Its analyzer visits the target list first.
    require(refs == expected and tree.count("{FUNCEXPR ") == len(sites), (query, refs, expected))
    return qualified, [(name, *ref[1:]) for (name, _), ref in zip(sites, refs, strict=True)]


def evidence(attr, label, result, bindings):
    if label in ERRORS:
        require(result == ERRORS[label], (label, result))
        return {}
    traces = []
    if label == "both":
        first, = bindings[attr, "public"]["visibleSystemCalls"]
        traces.append(dict(first, relationAlias="src"))
    alias, depth = SITES[label]
    binding = bindings[attr, "public" if label == "public" else None]
    if result == "42883":
        missing = dict(binding["visibleMissing"], relationAlias=alias, correlationDepth=depth)
        return dict(visibleMissing=missing, **({"visibleSystemCalls": traces} if traces else {}))
    require(result == "00000", (label, result))
    call, = binding["visibleSystemCalls"]
    traces.append(dict(call, relationAlias=alias, correlationDepth=depth))
    return dict(visibleSystemCalls=traces)


def prior_reports(prior, tmp, batches):
    syntax, reports = [], []
    for i, (ctx, items) in enumerate(batches):
        for a, b in lists.replay(prior, tmp / f"catalog-{i}.json", ctx, items):
            syntax.append((a["ast"], a["canonical"]))
            reports.append((a["static"], b["static"]))
    docs = [body_contract(a) for a, _ in reports]
    require(all(doc["status"] == "unsupported" for doc in docs), "prior body already decided")
    return fingerprint(syntax), fingerprint(reports), Counter(doc["diagnostic"]["code"] for doc in docs)


def check_error_order(binary, db, path, ctx):
    """A local row alias cannot hide conflicting outer columns."""
    outer = "public.measurements AS src, public.measurements AS ref"
    for callee in ("abs", "pg_catalog.pg_typeof"):
        query = (f"SELECT EXISTS (SELECT 1 FROM (SELECT 1 AS i) AS ctid WHERE {callee}(ctid)) AS v "
                 f"FROM {outer}")
        programs = [("ctid", "alias", kind, sql) for kind, sql in lists.wrappers(query)]
        rows = lists.replay(binary, path, ctx, programs)
        for (_, _, kind, source), (a, b) in zip(programs, rows, strict=True):
            for row, sql in ((a, source), (b, a["canonical"])):
                observed = lists.joined.bodies.observe_program(db, kind, sql)
                require(observed == lists.stage_result(kind, "42702"), (kind, sql, observed))
                grouped.verify(binary, (path, row, sql, kind, "42702", {}))


def observe(binary, db, tmp, batches):
    tasks, native, syntax, views, traces = [], [], [], [], []
    states, stages, native_stages = Counter(), Counter(), Counter()
    groups = defaultdict(set)
    programs = [(attr, label, query) for attr in joins.calls.TYPES for label, query in queries(attr)]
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
            check_error_order(binary, db, path, ctx)
            bindings = {(attr, schema): joins.inner_call(db, apps, "anyelement", search, attr, schema)
                        for attr in joins.calls.TYPES for schema in (None, "public")}
            rows = lists.replay(binary, path, ctx, items)
            chunks = groupby(zip(items, rows, strict=True), key=lambda item: item[0][:2])
            for (attr, label, query), (pair, group) in zip(programs, chunks, strict=True):
                require(pair == (attr, label), pair)
                raw = lists.joined.bodies.observe(db, query)
                result = state(search[0], label)
                require(raw == (result, [("v", 16)] if result == "00000" else []), (query, raw, result))
                native.append(raw)
                if label in SITES:
                    views.append(view(db, apps["sys_score"], query, attr, label, result == "42883"))
                calls = evidence(attr, label, result, bindings)
                traces.append(calls)
                for (_, _, kind, source), (a, b) in group:
                    syntax.append((a["ast"], a["canonical"]))
                    groups[i, fingerprint(a["ast"])].add(result)
                    expected = lists.stage_result(kind, result)
                    for row, sql in ((a, source), (b, a["canonical"])):
                        observed = lists.joined.bodies.observe_program(db, kind, sql)
                        require(observed == expected, (search, source, sql, expected, observed))
                        native.append(observed)
                        phase = "do" if kind == "do" else "plpgsql-creation" if observed[1] else "sql-creation"
                        native_stages[phase + "/" + observed[0]] += 1
                        if observed[1]:
                            native_stages["plpgsql-first-use/" + observed[1]] += 1
                        tasks.append((path, row, sql, kind, result, calls))
                    states[result] += 1
                    stages[kind + "/" + result] += 1
    require(all(len(outcomes) == 1 for outcomes in groups.values()), "conflicting AST outcomes")
    return tasks, dict(syntaxSha256=fingerprint(syntax), nativeSha256=fingerprint(native),
                       bindingsSha256=fingerprint(traces), viewsSha256=fingerprint(views),
                       resolvedStates=states, stages=stages, nativeStages=native_stages,
                       descriptorChecks=len(traces), viewChecks=len(views), nativeChecks=len(native) - len(traces))


def run(binary, bins, tmp, prior, jobs):
    exe, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("""
            SELECT current_setting('check_function_bodies'), count(*)
              FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == ("on", 0), "expected fresh PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = joins.calls.table_snapshot(db)
        batches = list(inventory(table))
        ids = {key(ctx, sql) for ctx, sql in identities(table)}
        sources = {sql for _, sql in identities(table)}
        require(len(ids) == 1728 and len(sources) == 864 and fingerprint(batches) == SOURCES
                and fingerprint(sorted(ids)) == CONTEXTS, "changed correlated body inputs")
        if prior:
            require(prior_reports(prior, tmp, batches) == (SYNTAX, BEFORE, REASONS),
                    "changed predecessor correlated body decisions")
        tasks, facts = observe(binary, db, tmp, batches)
    require(facts["syntaxSha256"] == SYNTAX and facts["nativeSha256"] == NATIVE and
            facts["bindingsSha256"] == BINDINGS and facts["viewsSha256"] == VIEWS and
            facts["resolvedStates"] == STATES and len(facts["stages"]) == 45 and
            facts["descriptorChecks"] == 192 and facts["viewChecks"] == 120 and
            facts["nativeChecks"] == len(tasks) == 2 * len(ids), ("changed correlated body observations", facts))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        reports = list(pool.map(lambda item: grouped.verify(binary, item), tasks))
    require(digest(binary) == exe and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "executable changed during replay")
    return dict(serverVersion=160015, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                listBodyDriverSha256=digest(Path(lists.__file__)), joinDriverSha256=digest(Path(joins.__file__)),
                matrixDriverSha256=digest(Path(joins.matrix.__file__)),
                bodyDriverSha256=digest(Path(lists.joined.bodies.__file__)),
                stockBodyDriverSha256=digest(Path(lists.joined.bodies.stock.__file__)),
                groupingBodyDriverSha256=digest(Path(grouped.__file__)), binarySha256=exe, priorBinarySha256=PRIOR,
                sourcesSha256=SOURCES, priorReportsSha256=BEFORE, reportsSha256=fingerprint(reports),
                contexts=len(ids), contextsSha256=CONTEXTS, distinctSources=len(sources), priorReasons=REASONS,
                typedChecks=len(tasks), assuranceChecks=2 * len(tasks), innerCallChecks=24,
                deferred=0, priorCanonicalStateDifferences=0, canonicalStateDifferences=0,
                conflictingAstGroups=0, **facts)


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
    print(report["contexts"], "correlated SQL and PL/pgSQL bodies", report["resolvedStates"])
