#!/usr/bin/env python3
"""Replay ordinary fields, computed fields and ambiguous labels in nine body forms.

Each underlying SELECT is checked independently on both spellings. Its
descriptor and binding evidence are controls, outside the body count.
SQL validators run on CREATE. PL/pgSQL is observed at installation and
again on first use, with one input row for scalar RETURN expressions.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_visible_system_field_notation as survey
import check_visible_system_correlated_call_bodies_cli as previous
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

PRIOR = "fd9025ce31eacc03af0362ff374c24d1af4dd02c9335b7e6a550d0231421c7ab"
CONTEXTS = "9de74518abec6e07f8a0bee8920340a065b0e1234a36591c0cb798b8e1dc0d20"
SOURCES = "9674fd0a85c6ffaca390009c03bfdad1f5141e0adf496f7ed803d984c5c64efb"
SYNTAX = "d48ca65550a4778de8c16ce0fdc21619cdf294a55a7b51f895fc066d812d0ee6"
BEFORE = "71fcfcb529c3145d22bd8e8eff8ef9e46fc2db28fb367dc4f43961f590fa536b"
NATIVE = "5fd1299ee956b6b625e60369fdc21e1461bec6678a980e0eb4014a2bcfaf1d55"
BINDINGS = "c8c958bd6b8726620c349abd36b97130445d69ae8ac6937f2e25f0f1cbdef7eb"
VIEWS = "0745008e9b2c146b32a97d77b4fe4ec3aff05c6f45944268526fb9f85c7aa8bf"
REASONS = {"function_signature": 504, "plpgsql_query_expression": 378, "system_column": 216,
           "subquery_correlation": 180, "whole_row_function": 72}
STATES = {"00000": 648, "42702": 486, "42883": 216}

SRC = survey.scopes.SRC
lists = previous.previous.lists
# Single field access, with the effective attribute number and type.
# Position zero denotes the whole derived record in field notation.
FIELDS = {
    "integer": ("1 AS {a}", "", "sys_score", False, 1, 23),
    "boolean": ("true AS {a}", "", "sys_score", True, 1, 16),
    "text": ("'x' AS {a}", "", "public.sys_score", False, 1, 25),
    "renamed": ("1 AS k", "({a})", "sys_score", True, 1, 23),
    "second": ("1 AS d, 2 AS {a}", "", "public.sys_score", False, 2, 23),
    "mask": ("1 AS {a}, 2 AS {a}", "(k)", "sys_score", False, 2, 23),
    "absBool": ("true AS {a}", "", "abs", False, 1, 16),
    "absInt": ("17 AS {a}", "", "abs", False, 1, 23),
    "sameName": ("1 AS d", "", "pg_catalog.count", False, 0, 2249),
    "hidden": ("1 AS {a}", "(i)", "pg_catalog.count", False, 0, 2249),
}
BOTH_PATHS = ("integer", "boolean", "text", "renamed", "second", "mask")
RETURNS = {16: "boolean", 20: "bigint", 23: "integer"}


def programs(attr, schema):
    for label in FIELDS if schema == "public" else BOTH_PATHS:
        targets, columns, name, bare, _, _ = FIELDS[label]
        source = f"(SELECT {targets}) AS d{columns}".format(a=attr)
        arg = attr if bare else "d." + attr
        yield label, f"SELECT {name}({arg}) AS v FROM {SRC} CROSS JOIN {source}"
    if schema != "public":
        return
    duplicate = f"(SELECT 1 AS {attr}, 2 AS {attr}) AS d"
    # This partial alias list creates a duplicate. The 'mask' control
    # above demonstrates a partial alias list removing the same ambiguity.
    partial = f"(SELECT 1 AS k, 2 AS {attr}) AS d({attr})"
    for label, fn, arg, relation in (
        ("duplicateBare", "sys_score", attr, duplicate),
        ("duplicateCount", "pg_catalog.count", attr, partial),
        ("duplicateAbs", "abs", "d." + attr, partial),
    ):
        yield label, f"SELECT {fn}({arg}) AS v FROM {SRC} CROSS JOIN {relation}"
    local = f"EXISTS (SELECT 1 FROM {duplicate} WHERE sys_score(d.{attr}))"
    bare = f"EXISTS (SELECT 1 FROM {partial} WHERE pg_catalog.count({attr}))"
    outer = f"EXISTS (SELECT 1 WHERE abs(d.{attr}))"
    remote = f"EXISTS (SELECT 1 WHERE sys_score({attr}))"
    deep = f"EXISTS (SELECT 1 WHERE sys_score(d.{attr}))"
    yield "local", f"SELECT {local} AS v FROM {SRC}"
    yield "localBare", f"SELECT {bare} AS v FROM {SRC}"
    yield "outer", f"SELECT {outer} AS v FROM {SRC} CROSS JOIN {duplicate}"
    yield "middle", f"SELECT EXISTS (SELECT 1 FROM {partial} WHERE {remote}) AS v FROM {SRC}"
    yield "deep", f"SELECT EXISTS (SELECT 1 WHERE {deep}) AS v FROM {SRC} CROSS JOIN {partial}"
    yield "comma", f"SELECT {remote} AS v FROM {SRC}, {duplicate}"


def queries(schema):
    for attr in survey.calls.TYPES:
        for label, query in programs(attr, schema):
            yield attr, label, query


def result_oid(label):
    if label in ("absInt", "duplicateAbs"):
        return 23
    return 20 if label in ("sameName", "hidden", "duplicateCount") else 16


def state(schema, label):
    if label not in FIELDS:
        return "42702"
    return "42883" if schema == "pg_catalog" and FIELDS[label][2] == "sys_score" else "00000"


def inventory(table):
    for schema, ctx, _ in survey.batches(table):
        items = []
        for attr, label, query in queries(schema):
            result = "RETURNS " + RETURNS[result_oid(label)] + " LANGUAGE"
            for kind, sql in lists.wrappers(query):
                items.append((attr, label, kind, sql.replace("RETURNS boolean LANGUAGE", result)))
        yield ctx, items


def identities(table):
    for ctx, items in inventory(table):
        for _, _, _, sql in items:
            yield ctx, sql


def trace(schema, attr, label):
    if label not in FIELDS:
        return {}
    _, _, routine, _, attno, oid = FIELDS[label]
    namespace, _, name = routine.rpartition(".")
    calls = []
    if not attno:
        calls.append(survey.notation.argument(attr, "record", oid))
        oid = 16
    site = dict(name=name, callSchema=namespace or None,
                searchPath=["pg_catalog", "public"] if schema == "public" else ["pg_catalog"],
                relationAlias="d", correlationDepth=0, argumentKind="column" if attno else "result",
                argumentOid=oid, columnName=attr if attno else None)
    if state(schema, label) == "42883":
        return dict(visibleMissing=dict(site, variadicNotation=False))
    stock = 2147 if name == "count" else 1397 if label == "absInt" else None
    calls.append(dict(site, schema="pg_catalog" if stock else "public", stockOid=stock,
                      kind="aggregate" if name == "count" else "function",
                      inputOid={2147: 2276, 1397: 23}.get(stock, 2283), resultOid=result_oid(label)))
    return dict(visibleArgumentCalls=calls)


def verify_inner(doc, label, result, calls):
    if result != "00000":
        require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + result, (label, doc))
    else:
        # The selected integer ABS is strict and its input is 17. COUNT
        # produces a non-null int8. Application results may be nullable.
        oid = result_oid(label)
        require(doc["status"] == "valid" and doc["outputCollations"] == [None]
                and doc["outputColumns"] == [dict(name="v", type=survey.TYPES[oid], nullable=oid == 16)],
                (label, doc))
    visible = {k: v for k, v in doc.items() if k.startswith("visible")}
    require(visible == dict(calls, visibleRoutines=[]), (label, calls, doc))


def check_stock(db):
    rows = db.execute("""
        SELECT proname, oid, proargtypes[0], prorettype, prokind, proisstrict
          FROM pg_catalog.pg_proc WHERE pronamespace='pg_catalog'::regnamespace
           AND oid IN (1397,2147) ORDER BY oid""").fetchall()
    require(rows == [("abs", 1397, 23, 23, "f", True), ("count", 2147, 2276, 20, "a", False)]
            and db.execute("SELECT pg_catalog.abs(17), pg_catalog.abs(NULL::integer)").fetchone() == (17, None),
            ("changed integer ABS or COUNT", rows))


def stored(db, apps, sql, schema, attr, label, calls):
    # Qualify only a hidden application to expose the argument selected
    # before function lookup. Ambiguous arguments never reach this step.
    if state(schema, label) == "42883":
        token = '"sys_score"(' if '"sys_score"(' in sql else 'sys_score('
        require(sql.count(token) == 1, sql)
        sql = sql.replace(token, "public." + token)
        selected = trace("public", attr, label)["visibleArgumentCalls"]
    else:
        selected = calls["visibleArgumentCalls"]
    attno, oid = FIELDS[label][-2:]
    var = (2, attno, oid, 0)
    output = result_oid(label)
    rows = survey.view(db, sql, apps, var, selected, output, 1)
    expected = {16: True, 20: 1, 23: 17}[output]
    value, = rows[0]
    require(type(value) is type(expected) and value == expected, (label, rows, expected))
    return var, selected, output, rows


def observe(binary, db, tmp, batches, apps):
    tasks, native, syntax, views, traces, inner = [], [], [], [], [], []
    states, stages, native_stages = Counter(), Counter(), Counter()
    outcomes = {}
    check_stock(db)
    for i, (ctx, items) in enumerate(batches):
        schema, = ctx["routineRegistry"]["searchPath"]
        path = tmp / f"catalog-{i}.json"
        db.execute("SET LOCAL search_path TO " + schema)
        effective, = db.execute("SELECT current_schemas(true)").fetchone()
        require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
                and [survey.calls.table_snapshot(db)] == ctx["tables"], ctx)
        rows = lists.replay(binary, path, ctx, items)
        chunks = groupby(zip(items, rows, strict=True), key=lambda item: item[0][:2])
        raw = list(queries(schema))
        inner_rows = survey.calls.replay(binary, path, ctx, [query for _, _, query in raw])
        for (attr, label, query), direct, (pair, group) in zip(raw, inner_rows, chunks, strict=True):
            require(pair == (attr, label), pair)
            calls = trace(schema, attr, label)
            traces.append(calls)
            result = state(schema, label)
            inner.append(direct["static"])
            verify_inner(direct["static"], label, result, calls)
            for sql in (query, direct["canonical"]):
                observed = survey.calls.observe(db, sql)
                require(observed == (result, [("v", result_oid(label))] if result == "00000" else []),
                        (sql, result, observed))
                native.append(observed)
                if result != "42702":
                    views.append(stored(db, apps, sql, schema, attr, label, calls))
            for (_, _, kind, source), (a, b) in group:
                syntax.append((a["ast"], a["canonical"]))
                require(outcomes.setdefault((i, fingerprint(a["ast"])), result) == result,
                        ("conflicting outcomes for one AST", source))
                for row, sql in ((a, source), (b, a["canonical"])):
                    observed = lists.joined.bodies.observe_program(db, kind, sql)
                    require(observed == lists.stage_result(kind, result), (schema, source, sql, result, observed))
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
                       innerReportsSha256=fingerprint(inner), resolvedStates=states, stages=stages,
                       nativeStages=native_stages, descriptorChecks=2 * len(inner), viewChecks=len(views),
                       rowChecks=len(views), nativeChecks=len(native) - 2 * len(inner))


def run(binary, bins, tmp, prior, jobs):
    exe, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    with survey.calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("""
            SELECT current_setting('check_function_bodies'), count(*)
              FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == ("on", 0), "expected fresh PostgreSQL 16.15")
        table, apps = previous.setup(db)
        batches = list(inventory(table))
        ids = {key(ctx, sql) for ctx, sql in identities(table)}
        sources = {sql for _, sql in identities(table)}
        require(len(ids) == 1350 and len(sources) == 1026 and fingerprint(batches) == SOURCES
                and fingerprint(sorted(ids)) == CONTEXTS, "changed field-notation body inputs")
        if prior:
            require(previous.previous.prior_reports(prior, tmp, batches) == (SYNTAX, BEFORE, REASONS),
                    "changed predecessor field-notation body decisions")
        tasks, facts = observe(binary, db, tmp, batches, apps)
    require(facts["syntaxSha256"] == SYNTAX and facts["nativeSha256"] == NATIVE and
            facts["bindingsSha256"] == BINDINGS and facts["viewsSha256"] == VIEWS and
            facts["resolvedStates"] == STATES and len(facts["stages"]) == 27 and
            facts["descriptorChecks"] == 300 and facts["viewChecks"] == facts["rowChecks"] == 192 and
            facts["nativeChecks"] == len(tasks) == 2 * len(ids), ("changed field-notation observations", facts))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        reports = list(pool.map(lambda item: previous.previous.grouped.verify(binary, item), tasks))
    require(digest(binary) == exe and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "executable changed during replay")
    return dict(serverVersion=160015, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                surveyDriverSha256=digest(Path(survey.__file__)), notationDriverSha256=digest(Path(survey.notation.__file__)),
                scopeDriverSha256=digest(Path(survey.scopes.__file__)), sharedDriverSha256=digest(Path(survey.calls.__file__)),
                matrixDriverSha256=digest(Path(survey.notation.matrix.__file__)),
                correlatedCallBodyDriverSha256=digest(Path(previous.__file__)),
                correlatedBodyDriverSha256=digest(Path(previous.previous.__file__)),
                listBodyDriverSha256=digest(Path(lists.__file__)), bodyDriverSha256=digest(Path(lists.joined.bodies.__file__)),
                stockBodyDriverSha256=digest(Path(lists.joined.bodies.stock.__file__)),
                groupingBodyDriverSha256=digest(Path(previous.previous.grouped.__file__)),
                binarySha256=exe, priorBinarySha256=PRIOR, sourcesSha256=SOURCES,
                priorReportsSha256=BEFORE, reportsSha256=fingerprint(reports),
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
    print(report["contexts"], "field-notation bodies", report["resolvedStates"])
