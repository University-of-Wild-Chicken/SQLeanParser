#!/usr/bin/env python3
"""Count distinct texts and catalog contexts across both explicit row-call replays."""
import argparse
from collections import Counter
import json
from pathlib import Path

import audit_visible_row_call_names as names
import audit_visible_stock_row_calls as stock
import generate_postgresql_row_stock as catalog
import check_visible_row_call_bodies_cli as app_bodies
import check_visible_row_call_population as app_population
import check_visible_row_calls_cli as app_queries
import check_visible_stock_row_call_bodies_cli as bodies
import check_visible_stock_row_calls_cli as queries
import check_visible_stock_row_misses_cli as misses
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


def inventory_and_counts(folder):
    def read(root, key):
        return json.loads((root / (key + ".json")).read_bytes())

    previous = queries.BASE.parent
    base = read(previous, "stock-call-boundary")
    prior = read(previous, "population")
    require(prior == app_population.check(previous) and digest(queries.BASE) == queries.BASE_SHA
            and base["binarySha256"] == misses.PRIOR
            and base["outcomes"] == {"deferred": 320}, "unexpected stock baseline")
    query, negative, body = [read(folder, "visible-stock-row-" + label)
                             for label in ("calls", "misses", "call-bodies")]
    for doc, driver in ((query, queries), (negative, misses), (body, bodies)):
        require(doc["binarySha256"] == query["binarySha256"] != misses.PRIOR
                and doc["priorBinarySha256"] == misses.PRIOR and doc["serverVersion"] == 160015
                and doc["postgresSha256"] == base["postgresSha256"]
                and app_population.driver_matches(folder, doc, driver)
                and doc["typedChecks"] == doc["nativeChecks"] == 2 * doc["contexts"], driver.__name__)
    texts, old_texts, seen, old = Counter(), set(), set(), set()

    def add(sql, tables, ddl, paths, earlier=False):
        if earlier:
            old_texts.add(sql)
        else:
            texts[sql] += 1
        key = fingerprint((sql, tables, sorted(ddl)))
        for path in paths:
            effective = path if "pg_catalog" in path else ["pg_catalog", *path]
            ctx = fingerprint((key, effective))
            require(ctx not in seen and ctx not in old, ("repeated context", sql, path))
            (old if earlier else seen).add(ctx)

    source, inventory = names.projection_names()
    table = source["table"]
    for form in names.FORMS:
        for name in inventory:
            for _, sql, ddl in names.programs(name, form):
                add(sql, [table], ddl, names.PATHS.values(), earlier=True)
    controls = read(previous, "visible-row-calls")
    for sql in controls["statements"].values():
        add(sql, controls["tables"], controls["registryDefinitions"], app_queries.PATHS.values(), earlier=True)
    for _, _, _, text, ddl in app_bodies.cases():
        for _, sql in app_bodies.wrappers(text, True):
            add(sql, [table], ddl, app_bodies.PATHS.values(), earlier=True)
    require(len(old) == prior["contexts"] and len(old_texts) == prior["distinctSources"]
            and fingerprint(sorted(old)) == prior["contextsSha256"], "application replay changed")

    context = base["context"]
    require(context == negative["context"] and fingerprint(context) == misses.CONTEXT, "table context changed")

    def current(sql, catalog=context):
        registry = catalog["routineRegistry"]
        add(sql, catalog["tables"], registry["definitions"], [registry["searchPath"]])

    routines, _, choices = catalog.inventory()
    others = sorted({r.name for r in routines} - set(choices))
    programs = list(stock.programs(choices))
    calls = [stock.TEMPLATE.format(expr) for expr, _, _ in programs]
    failures = [sql for sql, _ in misses.programs(others)]
    items = [(expr, name, kind, sql) for expr, name, cast in programs if cast
             for kind, sql in bodies.wrappers(stock.TEMPLATE.format(expr), True)]
    extra = dict(tables=[table, dict(table, name="readings")],
                 routineRegistry=dict(searchPath=["public"], definitions=queries.DDL))
    require(query["controls"]["context"] == extra and fingerprint(choices) == base["inventorySha256"]
            and fingerprint(calls) == query["stock"]["sourcesSha256"] == base["sourcesSha256"]
            and fingerprint(failures) == negative["sourcesSha256"] == misses.SOURCES
            and fingerprint([context, items]) == body["sourcesSha256"] == bodies.SOURCES
            and query["controls"]["statements"] == queries.CONTROLS, "different source inventory")
    for sql in calls + failures:
        current(sql)
    for sql, _ in misses.programs(["abs"]):
        current(sql + "(abs)")
    for _, _, _, sql in items:
        current(sql)
    for sql in queries.CONTROLS.values():
        current(sql, query["controls"]["context"])

    stages = Counter()
    for k, n in body["stages"].items():
        stages[k.split("/")[1]] += n
    projection = negative["columnControls"]
    states = stages + Counter(query["stock"]["resolvedStates"]) + Counter(query["controls"]["resolvedStates"])
    states.update(negative["resolvedStates"])
    states["42883"] += projection["qualifiedInvalid"]
    projected = projection.get("unqualifiedValid", 0)
    states["00000"] += projected
    retained = query["retainedValid"]
    deferred = query["deferred"] + projection["unqualifiedDeferred"] + body["deferred"]
    require(negative["resolvedStates"] == {"42883": len(failures)}
            and projection["qualifiedInvalid"] + projection["unqualifiedDeferred"] + projected == 4
            and len(seen) == sum(states.values()) + retained + deferred
            and len(seen) == query["contexts"] + body["contexts"] + negative["contexts"] + 4
            and states["00000"] == query["resolvedValid"] + body["resolvedValid"] + projected
            and len(items) == body["contexts"] == sum(stages.values()), "decision counts disagree")
    summary = dict(contexts=len(seen), distinctSources=len(texts), contextsSha256=fingerprint(sorted(seen)),
                stockNames=len(others)+len(choices), unaryCandidates=len(choices), otherNames=len(others),
                bodyPrograms=len(items), stockQueries=len(calls)+len(failures), controls=len(queries.CONTROLS)+4,
                sourceOverlap=sorted(k for k, v in texts.items() if v > 1), resolvedStates=states,
                resolved=sum(states.values()), retained=retained, deferred=deferred,
                combined=dict(contexts=len(old | seen), distinctSources=len(old_texts | set(texts)),
                              sharedSources=len(old_texts.intersection(texts)), sharedContexts=0,
                              resolved=prior["resolved"] + sum(states.values()),
                              resolvedStates=Counter(prior["resolvedStates"]) + states))
    return old | seen, old_texts | set(texts), summary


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
    print(result["combined"])
