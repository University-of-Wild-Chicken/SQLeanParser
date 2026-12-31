#!/usr/bin/env python3
"""Reconcile row, derived and system arguments with the preceding two replays."""
import argparse
from collections import Counter
import json
from pathlib import Path

import check_visible_derived_row_calls_cli as derived
from check_visible_row_call_population import driver_matches
import check_visible_row_calls_cli as app
import check_visible_row_projections_cli as fields
import check_visible_stock_row_calls_cli as stock
import check_visible_stock_row_misses_cli as misses
import check_visible_stock_row_population as earlier
import check_visible_system_row_calls_cli as system
import generate_postgresql_row_stock as catalog
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require

PREVIOUS = stock.BASE.parent.parent / "2026-12-29-stock-row-calls"


def inventory_and_counts(folder):
    def read(root, key):
        return json.loads((root / (key + ".json")).read_bytes())

    old, old_texts, prior = earlier.inventory_and_counts(PREVIOUS)
    require(prior == read(PREVIOUS, "population"), "prior inventory changed")
    old_query = read(stock.BASE.parent, "visible-row-calls")
    old_stock = read(PREVIOUS, "visible-stock-row-calls")
    old_negative = read(PREVIOUS, "visible-stock-row-misses")
    base = old_negative["context"]
    previous = old_negative["binarySha256"]
    postgres = old_negative["postgresSha256"]

    def load(module):
        report = read(folder, module.__name__[6:-4].replace("_", "-"))
        require(driver_matches(folder, report, module)
                and report["serverVersion"] == 160015 and report["postgresSha256"] == postgres
                and report["typedChecks"] == report["nativeChecks"] == 2 * report["contexts"],
                ("different implementation or incomplete replay", module.__name__))
        return report

    queries, calls, negative = map(load, (app, stock, misses))
    projected, records, hidden = map(load, (fields, derived, system))
    binary = projected["binarySha256"]
    require(binary != previous and all(d["binarySha256"] == binary for d in (
        queries, calls, negative, records, hidden)), "mixed parser builds")
    for doc in (projected, records, hidden):
        require(doc["priorBinarySha256"] == previous and
                sum(doc["priorReasons"].values()) == sum(doc["resolvedStates"].values()) + doc["deferred"],
                "incorrect transition totals")

    # Independently reconstruct the eleven open contexts from the earlier
    # reports. Four also appear in the new matrices.
    def key(sql, tables, ddl, path):
        effective = path if "pg_catalog" in path else ["pg_catalog", *path]
        return fingerprint((fingerprint((sql, tables, sorted(ddl))), effective))

    controls = {}
    for sql, state in old_query["unresolvedControls"].values():
        for search in app.PATHS.values():
            controls[key(sql, old_query["tables"], old_query["registryDefinitions"], search)] = sql, state
    extra = old_stock["controls"]
    registry = extra["context"]["routineRegistry"]
    sql = extra["statements"]["missing"]
    controls[key(sql, extra["context"]["tables"], registry["definitions"], registry["searchPath"])] = sql, "42883"
    for sql, spelling in misses.programs(["abs"]):
        if spelling["callSchema"] is None:
            sql += "(abs)"
            controls[key(sql, base["tables"], [], ["public"])] = sql, "00000"
    transition = Counter(state for _, state in controls.values())
    require(controls.keys() <= old and len(controls) == old_query["deferred"] + prior["deferred"] == 11
            and prior["deferred"] == old_stock["deferred"] + old_negative["columnControls"]["unqualifiedDeferred"]
            and not queries["unresolvedControls"] and queries["deferred"] == calls["deferred"] == 0
            and negative["columnControls"]["unqualifiedDeferred"] == 0
            and queries["statements"] == old_query["statements"] and calls["controls"]["statements"] == extra["statements"]
            and queries["nativeSha256"] == old_query["nativeSha256"] and calls["stock"] == old_stock["stock"]
            and negative["reportsSha256"] == old_negative["reportsSha256"], "changed original controls")
    delta = Counter(queries["resolvedStates"]) + Counter(calls["controls"]["resolvedStates"])
    delta["00000"] += negative["columnControls"]["unqualifiedValid"]
    delta.subtract(old_query["resolvedStates"])
    delta.subtract(extra["resolvedStates"])
    require(delta == transition, ("inconsistent resolution of old cases", delta, transition))

    seen, texts = set(), set()

    def add(sql, tables, ddl, path):
        identity = key(sql, tables, ddl, path)
        require(identity not in seen, ("repeated context", sql, path))
        seen.add(identity)
        texts.add(sql)

    _, names, candidates = catalog.inventory()
    items = list(fields.programs(sorted(set(names) - set(candidates))))
    for mode, profile in projected["profiles"].items():
        application = mode == "application"
        group = [p for p in items if (p[0] == "application") == application]
        ddl = [fields.DDL] if application else []
        schema = dict(tables=base["tables"], routineRegistry=dict(searchPath=["public"], definitions=ddl))
        require(fingerprint([schema, group]) == profile["sourcesSha256"] == fields.PINS[mode][0]
                and profile["contexts"] == len(group), "projection inventory changed")
        for _, sql, *_ in group:
            add(sql, base["tables"], ddl, ["public"])
    ddl, tables, programs = derived.inputs()
    require(fingerprint([ddl, tables, programs, app.PATHS]) == records["sourcesSha256"] == derived.SOURCES,
            "derived inventory changed")
    for kind, _, _, sql in programs:
        for path in app.PATHS.values():
            add(sql, tables if kind == "query" else tables[:1], ddl if kind == "query" else ddl[:1], path)
    sources = [sql for sql, _ in system.programs(names)]
    require(fingerprint(sources) == hidden["sourcesSha256"] == system.SOURCES and hidden["context"] == base,
            "system inventory changed")
    for sql in sources:
        add(sql, base["tables"], [], ["public"])
    overlap = seen & old
    included = Counter(controls[k][1] for k in overlap if k in controls)
    require(overlap <= controls.keys() and included == {"00000": 2, "42846": 2}
            and len(seen) == projected["contexts"] + records["contexts"] + hidden["contexts"],
            ("unexpected overlap", len(overlap), included))
    states = transition - included
    for doc in (projected, records, hidden):
        states.update(doc["resolvedStates"])
    retained = sum(projected["retainedStates"].values())
    pending = hidden["deferred"]
    pending_states = Counter(hidden["nativeStates"]) - Counter(hidden["resolvedStates"])
    contexts = seen | controls.keys()
    texts.update(sql for sql, _ in controls.values())
    require(sum(states.values()) + retained + pending == len(contexts) and sum(pending_states.values()) == pending,
            "decision counts disagree")
    summary = dict(contexts=len(contexts), contextsSha256=fingerprint(sorted(contexts)), distinctSources=len(texts),
                resolvedStates=states, resolved=sum(states.values()), retained=retained, deferred=pending,
                deferredNativeStates=pending_states, earlierControls=transition, controlsIncludedInMatrices=included,
                earlierOverlap=len(contexts & old), newContexts=len(contexts - old),
                combined=dict(contexts=len(old | contexts), distinctSources=len(old_texts | texts),
                              resolved=prior["combined"]["resolved"] + sum(states.values()),
                              resolvedStates=Counter(prior["combined"]["resolvedStates"]) + states))
    return old | contexts, old_texts | texts, summary


def check(folder):
    return inventory_and_counts(folder)[2]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = check(args.reports)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["contexts"], "contexts,", result["resolved"], "resolved,", result["deferred"], "deferred")
