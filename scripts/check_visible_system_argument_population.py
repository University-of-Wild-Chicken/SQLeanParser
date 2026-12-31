#!/usr/bin/env python3
"""Reconcile all six system attributes across the pinned stock name inventory."""
import argparse
from collections import Counter
import json
from pathlib import Path

import audit_visible_tableoid_calls as oid_calls
from check_visible_row_call_population import driver_matches
import check_visible_row_projection_population as earlier
import check_visible_system_call_bodies_cli as bodies
import check_visible_system_expressions_cli as expressions
import check_visible_system_row_calls_cli as calls
import check_visible_system_siblings_cli as siblings
import generate_postgresql_oid_stock as oid
import generate_postgresql_row_stock as stock
import generate_postgresql_system_stock as system
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


def read(folder, name):
    return json.loads((folder / (name + ".json")).read_bytes())


def inventory_and_counts(folder):
    previous = calls.BASE.parent
    old, old_sql, checkpoint = earlier.inventory_and_counts(previous)
    require(checkpoint == read(previous, "population") and digest(calls.BASE) == calls.BASE_SHA,
            "previous projection inventory changed")
    before = read(previous, "visible-system-row-calls")
    main = read(folder, "visible-system-row-calls")
    extra = main["typeOnly"]
    paired = read(folder, "visible-system-siblings")
    relation = read(folder, "visible-tableoid-calls")
    body = read(folder, "visible-system-call-bodies")
    composed = read(folder, "visible-system-expressions")
    context = before["context"]
    prior = before["binarySha256"]
    current = main["binarySha256"]
    postgres = main["postgresSha256"]
    require(current != prior == calls.PRIOR and main["baselineSha256"] == calls.BASE_SHA
            and paired["sharedDriverSha256"] == main["driverSha256"]
            and main["context"] == paired["context"] == relation["context"] == context
            and fingerprint(context) == calls.CONTEXT, "inconsistent catalog or predecessor")
    for doc, module in ((main, calls), (paired, siblings), (relation, oid_calls),
                        (body, bodies), (composed, expressions)):
        require(doc["serverVersion"] == 160015 and doc["postgresSha256"] == postgres
                and doc["binarySha256"] == current and doc["priorBinarySha256"] == prior
                and driver_matches(folder, doc, module), module.__name__)
    for label, module, attributes in (("system", system, 3), ("oid", oid, 1)):
        catalog = read(folder, label + "-stock")
        require(catalog["generatorSha256"] == digest(Path(module.__file__))
                and catalog["generatedSha256"] == digest(module.GENERATED)
                and catalog["serverVersion"] == 160015 and catalog["postgresSha256"] == postgres
                and catalog["namesSha256"] == system.SPELLINGS
                and catalog["nativeChecks"] == attributes * catalog["names"]
                and catalog["candidates"] == list(module.inventory().values()), (label, "stock inventory"))

    _, routines, _ = stock.inventory()
    type_names = read(folder, "system-type-names")
    names = sorted(routines + type_names)
    require(fingerprint(names) == system.SPELLINGS and sorted(set(names)) == names
            and len(routines) == 2694 and len(type_names) == 410, "stock names changed")
    require(main["priorReportsSha256"] == before["reportsSha256"]
            and main["retainedStates"] == before["resolvedStates"]
            and main["nativeStates"] == before["nativeStates"]
            and main["nativeSha256"] == before["nativeSha256"]
            and sum(main["resolvedStates"].values()) == before["deferred"] == checkpoint["deferred"],
            "previously unsupported subset changed")
    for report, base in ((main, before), (extra, calls.TYPE_ONLY), (paired, siblings.BASE)):
        require(report["priorReportsSha256"] == base["reportsSha256"]
                and report["syntaxSha256"] == base["syntaxSha256"]
                and report["nativeSha256"] == base["nativeSha256"]
                and report["retainedStates"] == base["resolvedStates"]
                and sum(report["resolvedStates"].values()) == base["deferred"],
                "previous system decisions changed")
    require(main["retainedReportsSha256"] == calls.RETAINED
            and paired["retainedReportsSha256"] == siblings.BASE["retainedReportsSha256"]
            and relation["priorReportsSha256"] == oid_calls.BEFORE
            and relation["nativeSha256"] == oid_calls.NATIVE
            and relation["syntaxSha256"] == oid_calls.SYNTAX
            and relation["priorDeferred"] == relation["contexts"], "system report drift")
    seen, texts = set(), set()

    def add(sql):
        key = fingerprint((sql, context["tables"], []))
        identity = fingerprint((key, ["pg_catalog", "public"]))
        require(identity not in seen and sql not in texts, ("repeated system argument", sql))
        seen.add(identity)
        texts.add(sql)
        return identity

    repeated = set()
    states, retained = Counter(), Counter()
    matrix = {}
    attributes = set()
    candidates = system.inventory() | oid.inventory()
    for report, inventory, attrs, pin in (
            (main, routines, ("ctid", "xmin", "cmin"), calls.SOURCES),
            (extra, type_names, ("ctid", "xmin", "cmin"), calls.TYPE_ONLY["sourcesSha256"]),
            (paired, names, siblings.ATTRS, siblings.BASE["sourcesSha256"]),
            (relation, names, ("tableoid",), oid_calls.SOURCES)):
        sources, native = [], Counter()
        for sql, evidence in calls.programs(inventory, attrs=attrs):
            sources.append(sql)
            identity = add(sql)
            if report is main:
                repeated.add(identity)
            column = evidence["systemColumn"]
            attributes.add(column)
            fact = candidates.get((evidence["name"], {"oid": 26, **system.SYSTEM}[calls.TYPES[column]]))
            state = "42883" if not fact else "42809" if fact["kind"] in ("window", "hypothetical", "ordered") else "00000"
            native[state] += 1
            matrix.setdefault(column, Counter())[state] += 1
        new = report["nativeStates"] if report is relation else report["resolvedStates"]
        same = report.get("retainedStates", {})
        require(len(sources) == report["contexts"] == 2 * len(inventory) * len(attrs)
                and fingerprint(sources) == report["sourcesSha256"] == pin
                and native == report["nativeStates"] and native == Counter(new) + Counter(same)
                and sum(new.values()) == sum(report["priorReasons"].values())
                and report["typedChecks"] == report["nativeChecks"] == 2 * len(sources)
                and report["deferred"] == 0, (attrs, "unexpected query population"))
        states.update(new)
        retained.update(same)
    require(attributes == set(calls.SYSTEM) and len(seen) == 2 * len(attributes) * len(names)
            and all(sum(v.values()) == 2 * len(names) for v in matrix.values()), "incomplete matrix")
    queries = len(seen)
    items = list(bodies.programs())
    stages = Counter()
    for name, column, qualified, kind, sql in items:
        add(sql)
        state, _ = bodies.expected(candidates, name, column, qualified)
        stages[kind, state] += 1
    body_states = Counter()
    for (kind, state), n in stages.items():
        if kind != "select":
            body_states[state] += n
    require(fingerprint([context, items]) == body["sourcesSha256"] == bodies.SOURCES
            and body["priorReportsSha256"] == bodies.BEFORE and body["syntaxSha256"] == bodies.SYNTAX
            and body["nativeBodiesSha256"] == bodies.NATIVE_BODIES
            and body["contexts"] == len(items) == sum(body["priorReasons"].values())
            and body["bodyContexts"] == sum(body_states.values()) and body["bodyStates"] == body_states
            and body["selectContexts"] == stages["select", "00000"]
            and body["resolvedStates"] == body_states + Counter({"00000": body["selectContexts"]})
            and body["typedChecks"] == body["nativeChecks"] == 2 * len(items)
            and body["assuranceChecks"] == 4 * len(items) and body["deferred"] == 0,
            "body population changed")
    states.update(body["resolvedStates"])
    expressions_sql = [sql for _, _, sql in expressions.programs()]
    require(fingerprint(expressions_sql) == composed["sourcesSha256"] == expressions.SOURCES
            and composed["priorReportsSha256"] == expressions.BEFORE
            and len(expressions_sql) == composed["contexts"] == sum(composed["priorReasons"].values())
            and composed["nativeSha256"] == expressions.NATIVE and composed["syntaxSha256"] == expressions.SYNTAX
            and composed["resolvedStates"] == {"00000": 102, "42803": 24, "42804": 6, "42809": 6, "42883": 12}
            and composed["typedChecks"] == composed["nativeChecks"] == 2 * len(expressions_sql)
            and composed["assuranceChecks"] == 4 * len(expressions_sql) and composed["deferred"] == 0,
            "expression population changed")
    for sql in expressions_sql:
        add(sql)
    states.update(composed["resolvedStates"])
    require(old & seen == repeated and len(repeated) == before["contexts"]
            and len(seen) == sum(states.values()) + sum(retained.values()), "context overlap changed")
    combined = checkpoint["combined"]
    total = combined["resolved"] + sum(states.values())
    summary = dict(contexts=len(seen), distinctSources=len(texts), contextsSha256=fingerprint(sorted(seen)),
                   systemQueries=queries, attributes=matrix, stockNames=len(names),
                   earlierOverlap=len(repeated), earlierDeferred=before["deferred"],
                   expressionContexts=len(expressions_sql), bodyContexts=body["bodyContexts"], collationControls=body["selectContexts"],
                   resolvedStates=states, resolved=sum(states.values()), retainedStates=retained,
                   retained=sum(retained.values()), deferred=0,
                   combined=dict(contexts=len(old | seen), distinctSources=len(old_sql | texts),
                                 resolved=total, retained=len(old | seen) - total,
                                 resolvedStates=Counter(combined["resolvedStates"]) + states))
    return old | seen, old_sql | texts, summary


def check(folder):
    return inventory_and_counts(folder)[2]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = check(args.reports)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "contexts,", result["resolved"], "new decisions,", result["retained"], "unchanged")
