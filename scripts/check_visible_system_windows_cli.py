#!/usr/bin/env python3
"""Replay visible calls in windows and aggregate FILTER against PostgreSQL 16.15.

Verify binding failures before window legality, stored window references
and execution on empty and populated tables. Preserve prior decisions.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_visible_system_windows as survey
import check_visible_system_applications_cli as matrix
import check_visible_system_grouping_sets_cli as grouped
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE, ROOT
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-grouping-sets/system-windows.json"
BASE_SHA = "f156b9476be80b54dc4279d252e7da151be9be3711eb413f3bb165d1cfd811a9"
PRIOR = "d8924f93de4ec7bdc2d515d25d1d02486f28d16c1e70c0173221a8e90ebac749"
SOURCES, NATIVE, SYNTAX = survey.SOURCES, survey.NATIVE, survey.SYNTAX
BEFORE = "6f321d0a80c8bd787794fa5ce8699eb8539c03397ca53824917f87500913443b"
CONTEXTS = "d97aa541d7a71bba7facb638b3f3d551607ccd35e434aba218aee6cbe171c586"
RETAINED = "da447f11051d489d16a0a9fe0f8520bb3d3fa79bce137d7d163dbf154668ef79"
PENDING = "0d9d3d371f30e07846bf02121e329e8903bb7f07d0919c01d59efe08d2594725"
BINDINGS = "0c2f163a79efac0a33b65c4a09378dea9786c3f796e4b41352f8b6a8bf1ff809"
VIEWS = "b193a521c1e677f7eddafcbfb440c3e82fdf9a7a30f93cc75f414817eaf25a83"
REASONS = {"whole_row_function": 1022, "window.declarations": 840}
STATES = {"00000": 484, "0A000": 88, "42803": 44, "42809": 44, "42883": 1158, "42P20": 44}
ERRORS = {"nonAggregateFilter": "0A000", "distinctAggregate": "0A000", "scalarOver": "42809",
          "whereWindow": "42P20", "grouped": "42803"}
WINDOWS = {"order": 3100, "partition": 3100, "named": 3101, "lag": 3106, "lead": 3111, "frame": 3112,
           "outerOrder": 3100, "aggregate": 2147, "aggregatePartition": 2108, "filterOver": 2803}
batches, inventory = survey.batches, survey.inventory


def retained(sig, attr, label):
    # Only an ordinary target could fail before the prior checker
    # encountered the window in ORDER BY.
    return label == "outerOrder" and grouped.retained(sig, attr, label)


def trace(label, state, witness):
    # A missing inner routine preempts FILTER, DISTINCT and placement
    # errors. The outer sort explicitly repeats the target expression.
    if "visibleMissing" in witness:
        require(state == "42883", (label, state, witness))
        return dict(witness, visibleRoutines=[])
    require(state == ERRORS.get(label, "00000"), (label, state, witness))
    n = 2 if label == "outerOrder" else 1
    return dict(visibleRoutines=[], visibleSystemCalls=witness["visibleSystemCalls"] * n)


def verify(row, label, native, expected):
    report = row["static"]
    sql = row["source"]
    evidence = {k: v for k, v in report.items() if k.startswith("visible")}
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report.get("externalConditions") and evidence == expected, (sql, expected, report))
    state, fields = native
    if state == "00000":
        boolean = label in ("lag", "lead", "frame", "outerOrder")
        column = dict(name="v", type="bool" if boolean else "bigint", nullable=boolean or label == "aggregatePartition")
        require(fields == [("v", 16 if boolean else 20)] and report["status"] == "valid"
                and report["evidence"] == "declarative-derivation" and report["typePrecision"] == "exact"
                and report["catalogUnchanged"] and report["outputColumns"] == [column]
                and report["outputCollations"] == [None] and "diagnostic" not in report, (sql, native, column, report))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and not {"outputColumns", "outputCollations"}.intersection(report), (sql, native, report))


def sort_refs(clause):
    return [(int(ref), int(eq), int(sort)) for ref, eq, sort in re.findall(
        r":tleSortGroupRef (\d+) :eqop (\d+) :sortop (\d+) :nulls_first false :hashable true", clause)]


def stored(tree, oid, attr, label, sql):
    body = tree.partition(":targetList ")[2].partition(" :limitOffset")[0]
    target, _, suffix = body.partition(" :windowClause ")
    clause, _, outer = suffix.partition(" :distinctClause ")
    number = [(1, 23)]
    system = [(calls.SYSTEM[attr], matrix.ATTR_TYPES[calls.TYPES[attr]])]
    variables = [(int(n), int(t)) for n, t in re.findall(r":varattno (-?\d+) :vartype (\d+)", target)]
    order_i = label in ("partition", "lag", "lead", "frame", "filterOver")
    expected = number + system if label in ("partition", "aggregatePartition") else system + (number if order_i else [])
    functions = [int(n) for n in re.findall(r":funcid (\d+) :funcresulttype 16 :funcretset false", target)]
    require(variables == expected and functions == [oid]
            and (f":aggfilter {{FUNCEXPR :funcid {oid} " in target) == (label in ("filter", "filterOver")),
            (sql, variables, functions))
    # ORDER BY keys are assigned first. The outer sort reuses the visible
    # target for partitioning and adds a hidden row_number() target.
    links = re.findall(r":resname (\w+|<>) :ressortgroupref (\d+) [^{}]*?:resjunk (true|false)", target)
    hidden = 2 if label == "partition" else 0 if label in ("aggregate", "filter") else 1
    required = [("v", "2" if label == "outerOrder" else "0", "false")]
    required.extend(("<>", str(i+1), "true") for i in range(hidden))
    require(links == required, (sql, links))
    if label == "filter":
        require(clause == "<>" and ":aggfnoid 2803 :aggtype 20 " in target and ":aggstar true" in target
                and "{WINDOWFUNC " not in target, (sql, target))
        return variables, links, 2803
    window = [(int(n), int(t)) for n, t in re.findall(r":winfnoid (\d+) :wintype (\d+) :wincollid 0", target)]
    flags = re.findall(r":winref 1 :winstar (true|false) :winagg (true|false)", target)
    agg = label in ("aggregate", "aggregatePartition", "filterOver")
    require(window == [(WINDOWS[label], 16 if label in ("lag", "lead", "frame") else 20)]
            and flags == [(str(label == "filterOver").lower(), str(agg).lower())], (sql, window, flags))
    parts, _, sorts = clause.partition(" :orderClause ")
    refs = sort_refs(parts), sort_refs(sorts), sort_refs(outer)
    partition = {"partition": [(2, 91, 58)], "outerOrder": [(2, 91, 58)], "aggregatePartition": [(1, 91, 58)]}
    order = [(1, 96, 97)] if order_i else {"order": [(1, 91, 58)], "named": [(1, 91, 59)]}.get(label, [])
    require(refs == (partition.get(label, []), order, [(1, 410, 412)] if label == "outerOrder" else [])
            and body.count("{SORTGROUPCLAUSE ") == sum(map(len, refs)), (sql, refs))
    options = re.findall(r"{WINDOWCLAUSE :name (\w+|<>) :refname <> .*?:frameOptions (\d+)", clause)
    offset = ":startOffset {FUNCEXPR :funcid 481 :funcresulttype 20 " if label == "frame" else ":startOffset <> "
    require(options == [("w" if label == "named" else "<>", "3093" if label == "frame" else "1058")]
            and offset in clause and ":endOffset <>" in clause and ":winref 1 :copiedOrder false" in clause,
            (sql, options, clause))
    return variables, links, window, flags, refs, options


def view(db, apps, attr, label, sql, fields):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        columns = db.execute("""
            SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
             WHERE attrelid='pg_temp.observed'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        empty = db.execute("SELECT * FROM observed").fetchall()
        db.execute("INSERT INTO public.measurements(i) VALUES (2),(7),(3)")
        full = db.execute("SELECT * FROM observed").fetchall()
    require(columns == [(n, t, 0) for n, t in fields], (sql, columns))
    evidence = stored(tree, apps["sys_score"], attr, label, sql)
    # The application functions all return true. Compare bags because
    # window ordering alone does not guarantee final row order.
    values = {"named": [1, 1, 1], "lag": [None, True, True], "lead": [True, True, False],
              "frame": [True] * 3, "outerOrder": [True] * 3, "aggregate": [3] * 3,
              "aggregatePartition": [12] * 3, "filter": [3]}
    expected = [(v,) for v in values.get(label, [1, 2, 3])]
    require(empty == ([(0,)] if label == "filter" else []) and Counter(full) == Counter(expected),
            (sql, empty, full))
    return columns, evidence, empty, expected


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(digest(BASE) == BASE_SHA and (not prior or digest(prior) == PRIOR), "unexpected window baseline")
    base = json.loads(BASE.read_bytes())
    require(base["binarySha256"] == PRIOR and base["serverVersion"] == 160015
            and base["driverSha256"] == digest(Path(survey.__file__))
            and base["groupingDriverSha256"] == digest(Path(survey.grouped.__file__))
            and base["sourcesSha256"] == SOURCES and base["nativeSha256"] == NATIVE and base["syntaxSha256"] == SYNTAX
            and base["reportsSha256"] == BEFORE and base["contextsSha256"] == CONTEXTS
            and base["deferredStates"] == STATES and base["reasons"] == REASONS, "window survey changed")
    before, records, syntax, views, traces, checks = [], [], [], [], [], []
    unchanged, resolved, forms = [], Counter(), {}
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        matrix.system.validate_catalog(db)
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        for index, (sig, ctx, items) in enumerate(batches(table)):
            registry = ctx["routineRegistry"]
            path = registry["searchPath"]
            with db.transaction(force_rollback=True):
                apps = matrix.install(db, sig, registry["definitions"])
                db.execute("SET LOCAL search_path TO " + ", ".join(path))
                effective, = db.execute("SELECT current_schemas(true)").fetchone()
                require(effective == (path if "pg_catalog" in path else ["pg_catalog"] + path), effective)
                bindings = {attr: grouped.inner_call(db, apps, sig, path, attr) for attr in calls.TYPES}
                schema = tmp / f"catalog-{index}.json"
                sources = [q for _, _, q in items]
                old = calls.replay(prior, schema, ctx, sources) if prior else None
                rows = calls.replay(binary, schema, ctx, sources)
                for i, ((attr, label, sql), row) in enumerate(zip(items, rows, strict=True)):
                    native = calls.observe(db, sql)
                    require(native == calls.observe(db, row["canonical"]), ("native round trip", sql))
                    prefix = (key(ctx, sql), sig, path, attr, label, sql, native)
                    syntax.append((row["ast"], row["canonical"]))
                    if prior:
                        require(all(old[i][k] == row[k] for k in ("ast", "canonical")), ("changed syntax", sql))
                        before.append(grouped.record(prefix, old[i]))
                    expected = trace(label, native[0], bindings[attr])
                    if native[0] == "00000":
                        observed, printed = [view(db, apps, attr, label, q, native[1]) for q in (sql, row["canonical"])]
                        require(observed == printed, ("changed view", sql))
                        views.append(observed)
                    verify(row, label, native, expected)
                    traces.append(expected)
                    item = grouped.record(prefix, row)
                    records.append(item)
                    if retained(sig, attr, label):
                        require(not prior or old[i]["static"] == row["static"], ("changed prior decision", sql))
                        unchanged.append(item)
                    else:
                        resolved[native[0]] += 1
                    forms.setdefault(label, Counter())[item[7]] += 1
                    checks.append((schema, row))
    if prior:
        pending = [r for r in before if r[7] == "unsupported"]
        require(fingerprint(before) == BEFORE and fingerprint(pending) == PENDING
                and Counter(r[8] for r in pending) == REASONS, "changed prior window decisions")
    identities = {r[0] for r in records}
    sources = {r[5] for r in records}
    states = Counter(r[6][0] for r in records)
    total = len(records)
    kept = Counter(r[6][0] for r in unchanged)
    require(total == len(identities) == base["contexts"] == 1920 and len(sources) == base["distinctSources"] == 96
            and fingerprint(sorted(identities)) == CONTEXTS and fingerprint([r[:6] for r in records]) == SOURCES
            and fingerprint([r[6] for r in records]) == NATIVE and fingerprint(syntax) == SYNTAX,
            "changed window inventory")
    require(kept == base["decidedStates"] == {"42883": 58} and fingerprint(unchanged) == RETAINED
            and base["deferred"] == sum(resolved.values()) == 1862 and resolved == STATES and kept + resolved == states
            and forms.keys() == base["byForm"].keys()
            and all(v == ({"invalid": 120} if k in ERRORS else {"valid": 44, "invalid": 76}) for k, v in forms.items()),
            "changed window outcomes")
    require(len(views) == 484 and fingerprint(views) == VIEWS and fingerprint(traces) == BINDINGS,
            "changed window evidence")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(digest(binary) == start and digest(bins / "postgres") == pg and (not prior or digest(prior) == PRIOR),
            "executable changed during window replay")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), sharedDriverSha256=digest(Path(calls.__file__)),
                matrixDriverSha256=digest(Path(matrix.__file__)), groupingSetsDriverSha256=digest(Path(grouped.__file__)),
                baselineSha256=BASE_SHA,
                contextsSha256=CONTEXTS, sourcesSha256=SOURCES, nativeSha256=NATIVE, syntaxSha256=SYNTAX,
                bindingsSha256=BINDINGS, viewsSha256=VIEWS, priorReportsSha256=BEFORE, reportsSha256=fingerprint(records),
                pendingReportsSha256=PENDING, retainedReportsSha256=RETAINED, contexts=total, distinctSources=len(sources),
                priorReasons=REASONS, nativeStates=states, resolvedStates=resolved, retainedStates=kept, deferred=0,
                typedChecks=2*total, nativeChecks=2*total, assuranceChecks=4*total, viewChecks=2*len(views),
                rowChecks=4*len(views), byForm=forms)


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
    print(report["contexts"], "window contexts", report["resolvedStates"], "new", report["retainedStates"], "retained")
