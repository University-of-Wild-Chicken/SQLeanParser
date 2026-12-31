#!/usr/bin/env python3
"""Verify explicit GROUP BY over system columns and installed routines.

Check the binding of each call in PostgreSQL analysis order, including the
prefix before a failure. For successful queries, inspect the actual grouping
references and selected routine OIDs in a stored view of each spelling.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_visible_system_grouping as survey
import check_visible_system_applications_cli as matrix
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-system-applications/system-grouping.json"
BASE_SHA = "2abd225e0da151dc62ae9b9579064f8f08bf5c4a1154584bbe5663f559b90972"
PRIOR = "32e27fc4686c6cb2ada81c3ced2c5b7a4bede0fceac552972cdcc2fa5872694d"
SOURCES, NATIVE = survey.SOURCES, survey.NATIVE
BEFORE = "0f675a5918cb65757a8705e152f7c8a2874b2f590f73f2e3765039f44fc4dba1"
SYNTAX = "794df028647ca62def909d8a78d0cfd3e2b7707fea755dfca7003aa842e0a586"
CONTEXTS = "39b785c250ecc93bf3f0a0cd8c785ce40607f1d4737ce663ea509b41b3b8e217"
BINDINGS = "821365245ed54c7d0bf72543217285efb0ce753b6475a06add0e45b0b6561e18"
VIEWS = "3796e8bb38c429774000a561fd1a4bf448e4dfcf220ca155378be339e79378d5"
REASONS = {"group_by": 3000, "function_signature": 240, "group_key": 240}
LABELS = {16: "bool", 20: "bigint", 25: "text"}


def batches(table):
    items = [(attr, label, sql) for attr in calls.TYPES for label, sql in survey.programs(attr)]
    for sig in matrix.survey.SIGNATURES:
        for path in matrix.survey.PATHS:
            registry = dict(searchPath=path, definitions=matrix.definitions(sig))
            yield sig, dict(tables=[table], routineRegistry=registry), items


def inventory(table):
    for _, context, items in batches(table):
        for _, _, sql in items:
            yield context, sql


def inner_calls(db, apps, sig, search, attr):
    # Failed statements cannot be stored as views. Resolve each inner call
    # separately under the very same catalog, including aggregate candidates.
    argument = matrix.ATTR_TYPES[calls.TYPES[attr]]
    bindings = {}
    for callee in ("sys_score", "public.sys_score", "count", "abs", "rank", "missing", "quote_literal"):
        schema, _, name = callee.rpartition(".")
        query = f"SELECT {callee}(m.{attr}) AS v FROM public.measurements AS m"
        state, fields = calls.observe(db, query)
        if name == "rank":
            fact = matrix.stock()[name, argument]
            require(state == "42809" and fact["kind"] == "hypothetical", (query, state, fact))
            # rank is selected but cannot be used without WITHIN GROUP.
            item = calls.evidence(name, attr, False)
            del item["variadicNotation"]
            item.update(searchPath=search if "pg_catalog" in search else ["pg_catalog"] + search,
                        schema="pg_catalog", kind=fact["kind"], stockOid=fact["oid"], inputOid=fact["input"],
                        declaredResultOid=fact["output"], resultOid=fact["result"],
                        variadic=fact["variadic"], returnsSet=fact["many"])
            witness = dict(visibleSystemCalls=[item])
        else:
            witness = matrix.binding(sig, search, name, attr, schema or None, (state, fields))
            if state == "00000":
                item, = witness["visibleSystemCalls"]
                if name == "count":
                    item["kind"] = "aggregate"
                if item["schema"] == "public":
                    fact = dict(kind="scalar", oid=apps[name], argument=argument, result=16, many=False)
                else:
                    fact = matrix.stock()[name, argument]
                require(fields == [("v", fact["result"])], (query, fields))
                calls.probe(db, query, attr, fact)
        bindings[callee] = state, witness
    return bindings


def trace(sql, attr, bindings, state):
    # GROUP BY aliases and ordinals reuse the target. Explicit repetitions
    # still require binding, even when the server merges the grouping keys.
    targets, group = sql.split(" GROUP BY ")
    group, _, having = group.partition(" HAVING ")
    group, _, order = group.partition(" ORDER BY ")
    expected = dict(visibleRoutines=[])
    for part in (targets, having, order, group):
        for name in re.findall(r"\b([\w.]+)\(m\." + attr + r"\)", part):
            code, witness = bindings[name]
            if "visibleSystemCalls" in witness:
                expected.setdefault("visibleSystemCalls", []).extend(witness["visibleSystemCalls"])
            else:
                expected.update(witness)
            if code != "00000":
                require(code == state, ("unexpected first failure", sql, code, state))
                return expected
        if part == having and having and state == "42804":
            require(expected["visibleSystemCalls"][-1]["resultOid"] == 25, (sql, expected))
            return expected
    require(state not in ("42725", "42883", "42809", "42804"), (sql, state))
    return expected


def view(db, apps, attr, label, sql, fields):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        columns = db.execute("""
            SELECT a.attname, a.atttypid, c.collname FROM pg_catalog.pg_attribute a
              LEFT JOIN pg_catalog.pg_collation c ON a.attcollation=c.oid
             WHERE a.attrelid='pg_temp.observed'::regclass AND a.attnum>0 ORDER BY a.attnum""").fetchall()
    require([(n, t) for n, t, _ in columns] == fields, (sql, columns, fields))
    # PostgreSQL stores a single key for equivalent qualified and unqualified
    # calls, aliases and repeated expressions. A nested call used as the
    # key needs its own hidden target, unlike a complete target reference.
    body = tree.partition(":targetList ")[2].partition(" :windowClause")[0]
    refs = re.findall(r":tleSortGroupRef (\d+)", body)
    links = re.findall(r":resname (\w+|<>) :ressortgroupref ([1-9]\d*) [^{}]*?:resjunk (true|false)", body)
    if label == "extra":
        required = [("v", "2", "false"), ("<>", "1", "true")]
    elif label in ("raw", "groupCount", "not", "cast", "coalesce"):
        required = [("<>", "1", "true")]
    else:
        required = [("b" if label in ("both", "first") else "v", "1", "false")]
    require(links == required and refs == sorted(n for _, n, _ in required), (sql, links, refs))
    argument = matrix.ATTR_TYPES[calls.TYPES[attr]]
    count = matrix.stock()["count", argument]["oid"]
    functions = [int(x) for x in re.findall(r":funcid (\d+)", body)]
    aggregates = [int(x) for x in re.findall(r":aggfnoid (\d+)", body)]
    scores = 2 if label in ("not", "cast", "coalesce", "having") else 1
    casts = [2971] if label == "cast" else []  # pg_catalog.text(boolean)
    require(functions == casts + [apps["sys_score"]] * scores
            and aggregates == ([count] if label in ("both", "first", "groupCount", "havingCount") else []),
            (sql, functions, aggregates))
    variables = [(int(n), int(t)) for n, t in re.findall(r":varattno (-?\d+) :vartype (\d+)", body)]
    expected = [(calls.SYSTEM[attr], argument)] * (scores + len(aggregates) + (label == "raw"))
    if label == "extra":
        expected.append((1, 23))
    require(variables == expected, (sql, variables))
    return columns, links, scores, aggregates, variables


def verify(row, label, native, expected, observed):
    sql, report = row["source"], row["static"]
    state, fields = native
    evidence = {k: v for k, v in report.items() if k.startswith("visible")}
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report.get("externalConditions") and evidence == expected, (sql, expected, report))
    if state == "00000":
        columns = [dict(name=n, type=LABELS[t], nullable=label != "coalesce") for n, t in fields]
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["catalogUnchanged"] and report["typePrecision"] == "exact" and "diagnostic" not in report
                and report["outputColumns"] == columns and report["outputCollations"] == [c for _, _, c in observed[0]],
                (sql, native, report))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and not {"outputColumns", "outputCollations"}.intersection(report), (sql, native, report))


def record(prefix, row):
    report = row["static"]
    return (*prefix, report["status"], report.get("diagnostic", {}).get("code"), fingerprint(report))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(digest(BASE) == BASE_SHA and (not prior or digest(prior) == PRIOR), "unexpected grouping baseline")
    base = json.loads(BASE.read_bytes())
    require(base["serverVersion"] == 160015 and base["binarySha256"] == PRIOR
            and base["driverSha256"] == digest(Path(survey.__file__)) and base["reportsSha256"] == BEFORE
            and base["sourcesSha256"] == SOURCES and base["nativeSha256"] == NATIVE
            and base["syntaxSha256"] == SYNTAX and base["reasons"] == REASONS,
            "changed system column grouping survey")
    before, records, syntax, views, traces, checks = [], [], [], [], [], []
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        matrix.system.validate_catalog(db)
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        for index, (sig, ctx, items) in enumerate(batches(table)):
            registry = ctx["routineRegistry"]
            search = registry["searchPath"]
            with db.transaction(force_rollback=True):
                apps = matrix.install(db, sig, registry["definitions"])
                db.execute("SET LOCAL search_path TO " + ", ".join(search))
                effective, = db.execute("SELECT current_schemas(true)").fetchone()
                require(effective == (search if "pg_catalog" in search else ["pg_catalog"] + search), effective)
                bindings = {attr: inner_calls(db, apps, sig, search, attr) for attr in calls.TYPES}
                path = tmp / f"schema-{index}.json"
                sources = [sql for _, _, sql in items]
                old = calls.replay(prior, path, ctx, sources) if prior else None
                rows = calls.replay(binary, path, ctx, sources)
                for i, ((attr, label, sql), row) in enumerate(zip(items, rows, strict=True)):
                    native = calls.observe(db, sql)
                    require(calls.observe(db, row["canonical"]) == native, ("native round trip", sql))
                    prefix = (key(ctx, sql), sig, search, attr, label, sql, native)
                    syntax.append(fingerprint((row["ast"], row["canonical"])))
                    if prior:
                        require(all(old[i][k] == row[k] for k in ("ast", "canonical")), ("changed syntax", sql))
                        before.append(record(prefix, old[i]))
                    expected = trace(sql, attr, bindings[attr], native[0])
                    observed = None
                    if native[0] == "00000":
                        observed, printed = [view(db, apps, attr, label, form, native[1])
                                             for form in (sql, row["canonical"])]
                        require(observed == printed, ("changed grouping references", sql))
                        views.append(observed)
                    verify(row, label, native, expected, observed)
                    traces.append(expected)
                    records.append(record(prefix, row))
                    checks.append((path, row))
    if prior:
        require(fingerprint(before) == BEFORE and all(r[7] == "unsupported" for r in before)
                and Counter(r[8] for r in before) == REASONS, "unexpected prior decisions")
    identities = {r[0] for r in records}
    controls = {key(c, q) for c, items in survey.expressions.inventory(table, True) for _, q in items}
    texts = {r[5] for r in records}
    counts = Counter(r[6][0] for r in records)
    total = len(records)
    require(total == len(identities) == base["contexts"] == base["deferred"] == 3480
            and len(texts) == base["distinctSources"] and fingerprint(sorted(identities)) == CONTEXTS
            and controls <= identities and len(controls) == base["includedControls"] == 18
            and fingerprint(sorted(controls)) == base["groupControlsSha256"]
            and all(r[7] == "valid" for r in records if r[0] in controls), "changed grouping inventory")
    require(fingerprint([r[:6] for r in records]) == SOURCES and fingerprint([r[6] for r in records]) == NATIVE
            and counts == base["deferredStates"] and fingerprint(syntax) == SYNTAX
            and fingerprint(views) == VIEWS and fingerprint(traces) == BINDINGS, "changed grouping evidence")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(digest(binary) == start and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "executable changed during grouping replay")
    return dict(serverVersion=160015, binarySha256=start, priorBinarySha256=PRIOR, postgresSha256=pg,
                driverSha256=digest(Path(__file__)), sharedDriverSha256=digest(Path(calls.__file__)),
                matrixDriverSha256=digest(Path(matrix.__file__)), baselineSha256=BASE_SHA,
                contextsSha256=CONTEXTS, sourcesSha256=SOURCES, nativeSha256=NATIVE, syntaxSha256=SYNTAX,
                bindingsSha256=BINDINGS, viewsSha256=VIEWS, priorReportsSha256=BEFORE, reportsSha256=fingerprint(records),
                groupControlsSha256=base["groupControlsSha256"], includedControls=len(controls), contexts=total,
                distinctSources=len(texts), priorReasons=REASONS, nativeStates=counts, resolvedStates=counts, deferred=0,
                typedChecks=2*total, nativeChecks=2*total, assuranceChecks=4*total, viewChecks=2*len(views))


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
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["contexts"], "explicit grouping contexts", report["resolvedStates"])
