#!/usr/bin/env python3
"""Check aggregate ownership and ordinary fields inside SQL and PL/pgSQL EXISTS predicates.

The native fixture has one outer row. This exercises PL/pgSQL scalar
returns without a runtime cardinality error. SQL routines are checked on
creation, procedures/functions in PL/pgSQL again on use, and DO inline.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_visible_system_correlated_bodies_cli as previous
import check_visible_system_correlated_cli as direct
import check_visible_system_correlated_scopes_cli as scopes
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

PRIOR = "ce0a5dc9d7ccae9a12b97e27c005d05d86dc38cfa18259fe67a02d4a9cbd9bb7"
CONTEXTS = "c336a33eeb1cd4b571dfeeec83304326a902a1fabaede5789cd8b3fa0e3885c7"
SOURCES = "819134503f0867b125ceb0244121497a31a9abb8e1b0ca1c43650530dd03c786"
SYNTAX = "7b78a88c5f6c363f96858a2c25c01dedde9d6127b6fe48025fe40281063a0556"
BEFORE = "e071086666f25cc3c6ee1c12805448d56fac282299583d5b8c1e6fff78c4e84e"
NATIVE = "5faf8e9983901332846545f7a0d8323ac2f3bff9dc99de0c8dd785da2c446d98"
BINDINGS = "b5d67e99b964fd050e97740a2dbf12ba9fb7712639d67b4224d1e92f6d68458a"
VIEWS = "eac1c779f8b6457e246e2caa6fcbcf52228f1f11d995c6de2557cad4aed66011"
REASONS = {"plpgsql_query_expression": 144, "subquery_correlation": 132,
           "function_signature": 84, "whole_row_function": 72}
STATES = {"00000": 270, "42803": 81, "42804": 63, "42883": 18}

SRC = "public.measurements AS src"
REF = "public.measurements AS ref"
COUNTS = {
    "local": ("ref", 0, "42803"), "outer": ("src", 1, "42804"),
    "outerNested": ("src", 2, "42804"), "middle": ("ref", 1, "42803"),
    "filter": ("src", 1, "42803"), "ordinaryCount": ("d", 0, "42803"),
}
OUTER = {"outerOrdinary", "outerRecord"}
RECORD = {"localRecord", "outerRecord"}


def programs(attr):
    field = f"(SELECT 1 AS {attr}) AS d"
    single = f"EXISTS (SELECT 1 WHERE pg_catalog.count(src.{attr}))"
    local = f"EXISTS (SELECT 1 FROM {REF} WHERE pg_catalog.count(ref.{attr}))"
    yield "local", f"SELECT {local} AS v FROM {SRC}"
    yield "outer", f"SELECT {single} AS v FROM {SRC}"
    for label, source in (("ordinary", field), ("bareOrdinary", field), ("outerOrdinary", field),
                          ("localRecord", scopes.DERIVED), ("outerRecord", scopes.DERIVED)):
        outer = SRC + " CROSS JOIN " + source if label in OUTER else SRC
        inner = "" if label in OUTER else " FROM " + source
        arg = attr if label == "bareOrdinary" else "d." + attr
        yield label, f"SELECT EXISTS (SELECT 1{inner} WHERE sys_score({arg})) AS v FROM {outer}"
    if attr == "ctid":
        # Both nested queries reference the same type of physical column.
        # A middle owner is in its own WHERE, the outermost in its target.
        for label, pred in (("outerNested", single), ("middle", single.replace("src.", "ref."))):
            yield label, f"SELECT EXISTS (SELECT 1 FROM {REF} WHERE {pred}) AS v FROM {SRC}"
        yield "filter", f"SELECT src.flag AS v FROM {SRC} WHERE NOT {single}"
        ordinary = f"EXISTS (SELECT 1 FROM {field} WHERE pg_catalog.count(d.{attr}))"
        yield "ordinaryCount", f"SELECT {ordinary} AS v FROM {SRC}"


def queries(schema):
    for attr in direct.calls.TYPES:
        for label, query in programs(attr):
            if schema == "public" or (attr == "ctid" and label in ("ordinary", "outerOrdinary")):
                yield attr, label, query


def inventory(table):
    for schema, ctx, _ in direct.batches(table):
        ctx["routineRegistry"]["definitions"].extend(scopes.extra_functions())
        items = [(attr, label, kind, sql) for attr, label, query in queries(schema)
                 for kind, sql in previous.lists.wrappers(query)]
        yield ctx, items


def identities(table):
    for ctx, items in inventory(table):
        for _, _, _, sql in items:
            yield ctx, sql


def state(schema, label):
    if label in COUNTS:
        return COUNTS[label][2]
    return "00000" if schema == "public" else "42883"


def trace(schema, attr, label):
    if label in COUNTS and label != "ordinaryCount":
        alias, depth, _ = COUNTS[label]
        binding = direct.matrix.binding("anyelement", [schema], "count", attr, "pg_catalog", ("00000", [("v", 20)]))
        call, = binding["visibleSystemCalls"]
        return dict(visibleSystemCalls=[dict(call, kind="aggregate", relationAlias=alias, correlationDepth=depth)])
    calls = []
    depth = int(label in OUTER)
    fields = [(attr, "record", 2249), ("sys_score", "result", 16)] if label in RECORD else [
        ("count" if label == "ordinaryCount" else "sys_score", "column", 23)]
    for name, kind, oid in fields:
        count = name == "count"
        site = dict(name=name, callSchema="pg_catalog" if count else None,
                    searchPath=["pg_catalog", "public"] if schema == "public" else ["pg_catalog"],
                    relationAlias="d", correlationDepth=depth, argumentKind=kind,
                    argumentOid=oid, columnName=attr if kind == "column" else None)
        if schema == "pg_catalog":
            return dict(visibleMissing=dict(site, variadicNotation=False))
        calls.append(dict(site, schema="pg_catalog" if count else "public",
                          kind="aggregate" if count else "function", stockOid=2147 if count else None,
                          inputOid=2276 if count else 2283, resultOid=20 if count else 16))
    return dict(visibleArgumentCalls=calls)


def companion(query, attr, label, hidden):
    # A failed predicate cannot be stored in a view. Project count at its
    # original depth so PostgreSQL still exposes its owner and argument.
    if label in COUNTS:
        alias, _, _ = COUNTS[label]
        inner = f"SELECT pg_catalog.count({alias}.{attr})"
        if label == "local":
            inner += " FROM " + REF
        if label == "ordinaryCount":
            inner += f" FROM (SELECT 1 AS {attr}) AS d"
        expr = f"EXISTS ({inner})"
        if label in ("outerNested", "middle"):
            expr = f"EXISTS (SELECT {expr} FROM {REF})"
        return f"SELECT {expr} AS v FROM {SRC}"
    return query.replace("sys_score(", "public.sys_score(") if hidden else query


def view(db, apps, query, attr, label, hidden):
    sql = companion(query, attr, label, hidden)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        rows = db.execute("SELECT * FROM observed").fetchall()
    names = [] if label in COUNTS else ["sys_score"]
    if label in RECORD:
        names.append(attr)
    depth = COUNTS[label][1] if label in COUNTS else int(label in OUTER)
    expected = (1 + int(label in OUTER), 1, 23, depth)
    if label in RECORD:
        expected = (1 + int(label in OUTER), 0, 2249, depth)
    if label in COUNTS and label != "ordinaryCount":
        expected = (1, direct.calls.SYSTEM[attr], direct.matrix.ATTR_TYPES[direct.calls.TYPES[attr]], depth)
    variables = [tuple(map(int, match)) for match in re.findall(
        r":varno (\d+) :varattno (-?\d+) :vartype (\d+) [^{}]*?:varlevelsup (\d+) "
        r":varnosyn \d+ :varattnosyn -?\d+ :location \d+", tree)]
    functions = [int(oid) for oid in re.findall(r":funcid (\d+)", tree)]
    aggregates = [tuple(map(int, match)) for match in re.findall(r":aggfnoid (\d+) :aggtype (\d+)", tree)]
    levels = [int(depth) for depth in re.findall(r":agglevelsup (\d+)", tree)]
    require(rows == [(True,)] and functions == [apps[name] for name in names] and variables == [expected]
            and aggregates == ([(2147, 20)] if label in COUNTS else [])
            and levels == ([depth] if label in COUNTS else []), (sql, variables, expected, functions, aggregates, levels))
    return sql, names, variables, aggregates, levels, rows


def setup(db):
    table, apps, _ = direct.setup(db)
    db.execute("DELETE FROM public.measurements WHERE i IS NULL")
    for sql in scopes.extra_functions():
        db.execute(sql)
    ids = dict(db.execute("""
        SELECT proname, oid FROM pg_catalog.pg_proc
         WHERE pronamespace='public'::regnamespace AND prokind='f'
           AND proargtypes::oid[] = '2283'::oidvector::oid[] AND prorettype=16""").fetchall())
    require(set(ids) == set(apps) | set(direct.calls.TYPES) and db.execute("""
        SELECT proname, prokind, proargtypes[0], prorettype FROM pg_catalog.pg_proc
         WHERE oid=2147 AND pronamespace='pg_catalog'::regnamespace
    """).fetchall() == [("count", "a", 2276, 20)], "wrong visible function or aggregate inventory")
    return table, ids


def observe(binary, db, tmp, batches, apps):
    tasks, native, syntax, views, traces = [], [], [], [], []
    outcomes = {}
    states, stages, native_stages = Counter(), Counter(), Counter()
    for i, (ctx, items) in enumerate(batches):
        schema, = ctx["routineRegistry"]["searchPath"]
        path = tmp / f"catalog-{i}.json"
        db.execute("SET LOCAL search_path TO " + schema)
        effective, = db.execute("SELECT current_schemas(true)").fetchone()
        require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
                and [direct.calls.table_snapshot(db)] == ctx["tables"], ctx)
        rows = previous.lists.replay(binary, path, ctx, items)
        chunks = groupby(zip(items, rows, strict=True), key=lambda item: item[0][:2])
        for (attr, label, query), (pair, group) in zip(queries(schema), chunks, strict=True):
            require(pair == (attr, label), pair)
            raw = direct.calls.observe(db, query)
            result = state(schema, label)
            require(raw == (result, [("v", 16)] if result == "00000" else []), (query, raw, result))
            native.append(raw)
            views.append(view(db, apps, query, attr, label, result == "42883"))
            calls = trace(schema, attr, label)
            traces.append(calls)
            for (_, _, kind, source), (a, b) in group:
                require(outcomes.setdefault((i, fingerprint(a["ast"])), result) == result,
                        ("conflicting outcomes for one AST", source))
                syntax.append((a["ast"], a["canonical"]))
                for row, sql in ((a, source), (b, a["canonical"])):
                    observed = previous.lists.joined.bodies.observe_program(db, kind, sql)
                    require(observed == previous.lists.stage_result(kind, result),
                            (schema, source, sql, result, observed))
                    native.append(observed)
                    phase = "do" if kind == "do" else "plpgsql-creation" if observed[1] else "sql-creation"
                    native_stages[phase + "/" + observed[0]] += 1
                    if observed[1]:
                        native_stages["plpgsql-first-use/" + observed[1]] += 1
                    tasks.append((path, row, sql, kind, result, calls))
                states[result] += 1
                stages[kind + "/" + result] += 1
    return tasks, dict(syntaxSha256=fingerprint(syntax), nativeSha256=fingerprint(native),
                       bindingsSha256=fingerprint(traces), viewsSha256=fingerprint(views),
                       resolvedStates=states, stages=stages, nativeStages=native_stages,
                       descriptorChecks=len(traces), viewChecks=len(views), nativeChecks=len(native) - len(traces))


def run(binary, bins, tmp, prior, jobs):
    exe, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    with direct.calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("""
            SELECT current_setting('check_function_bodies'), count(*)
              FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == ("on", 0), "expected fresh PostgreSQL 16.15")
        table, apps = setup(db)
        batches = list(inventory(table))
        ids = {key(ctx, sql) for ctx, sql in identities(table)}
        sources = {sql for _, sql in identities(table)}
        require(len(ids) == 432 and len(sources) == 414 and fingerprint(batches) == SOURCES
                and fingerprint(sorted(ids)) == CONTEXTS, "changed correlated call body inputs")
        if prior:
            require(previous.prior_reports(prior, tmp, batches) == (SYNTAX, BEFORE, REASONS),
                    "changed predecessor correlated call body decisions")
        tasks, facts = observe(binary, db, tmp, batches, apps)
    require(facts["syntaxSha256"] == SYNTAX and facts["nativeSha256"] == NATIVE and
            facts["bindingsSha256"] == BINDINGS and facts["viewsSha256"] == VIEWS and
            facts["resolvedStates"] == STATES and len(facts["stages"]) == 36 and
            facts["descriptorChecks"] == facts["viewChecks"] == 48 and
            facts["nativeChecks"] == len(tasks) == 2 * len(ids), ("changed correlated call body observations", facts))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        reports = list(pool.map(lambda item: previous.grouped.verify(binary, item), tasks))
    require(digest(binary) == exe and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "executable changed during replay")
    return dict(serverVersion=160015, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                directDriverSha256=digest(Path(direct.__file__)), scopeDriverSha256=digest(Path(scopes.__file__)),
                matrixDriverSha256=digest(Path(direct.matrix.__file__)), sharedDriverSha256=digest(Path(direct.calls.__file__)),
                correlatedBodyDriverSha256=digest(Path(previous.__file__)),
                listBodyDriverSha256=digest(Path(previous.lists.__file__)),
                bodyDriverSha256=digest(Path(previous.lists.joined.bodies.__file__)),
                stockBodyDriverSha256=digest(Path(previous.lists.joined.bodies.stock.__file__)),
                groupingBodyDriverSha256=digest(Path(previous.grouped.__file__)), binarySha256=exe, priorBinarySha256=PRIOR,
                sourcesSha256=SOURCES, priorReportsSha256=BEFORE, reportsSha256=fingerprint(reports),
                contexts=len(ids), contextsSha256=CONTEXTS, distinctSources=len(sources), priorReasons=REASONS,
                typedChecks=len(tasks), assuranceChecks=2 * len(tasks), deferred=0,
                priorCanonicalStateDifferences=0, canonicalStateDifferences=0, conflictingAstGroups=0, **facts)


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
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "correlated call bodies", report["resolvedStates"])
