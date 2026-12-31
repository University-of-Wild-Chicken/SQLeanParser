#!/usr/bin/env python3
"""Reconstruct each grouped SQL context and check the replays are disjoint."""
import argparse
from collections import Counter
import json
from pathlib import Path

import check_visible_system_application_population as previous
import check_visible_system_grouping_aggregates_cli as aggregates
import check_visible_system_grouping_bodies_cli as bodies
import check_visible_system_grouping_cli as grouped
import check_visible_system_grouping_edges_cli as edges
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_argument_population import read

CONTEXTS = "f31d0ca573effee3007e779e3d654c6da9bc017ac6ef49a4326c8a4f18c0e048"
EDGE_STATES = {"00000": 200, "42803": 240, "42703": 110, "42883": 80, "42702": 70, "42P10": 40, "42804": 40}


def inventories(table, survey):
    yield grouped, grouped.inventory(table), survey["deferredStates"]
    require(fingerprint(list(edges.batches(table))) == edges.SOURCES, "edge catalogs changed")
    yield edges, edges.inventory(table), EDGE_STATES
    require(fingerprint(list(bodies.inventory(table))) == bodies.SOURCES, "routine catalogs changed")
    yield bodies, bodies.identities(table), bodies.STATES
    require(fingerprint(list(aggregates.batches(table))) == aggregates.SOURCES, "aggregate catalogs changed")
    yield aggregates, aggregates.inventory(table), aggregates.STATES


def inventory_and_counts(folder):
    predecessor = grouped.BASE.parent
    require(digest(grouped.BASE) == grouped.BASE_SHA, "grouping baseline changed")
    old, old_sql, summary = previous.inventory_and_counts(predecessor)
    require(summary == read(predecessor, "population"), "predecessor totals changed")
    survey = read(predecessor, "system-grouping")
    require(survey["driverSha256"] == digest(Path(grouped.survey.__file__))
            and survey["binarySha256"] == grouped.PRIOR and survey["serverVersion"] == 160015,
            "wrong grouping survey")
    table, = read(predecessor, "visible-system-row-calls")["context"]["tables"]
    controls = {previous.key(c, q) for c, items in previous.expressions.inventory(table, True) for _, q in items}
    current = read(folder, "visible-system-grouping")["binarySha256"]
    require(current != grouped.PRIOR, "expected a new parser")
    totals, seen, texts, groups = Counter(), set(), set(), {}
    for driver, cases, states in inventories(table, survey):
        name = driver.__name__.removeprefix("check_").removesuffix("_cli").replace("_", "-")
        doc = read(folder, name)
        rows = list(cases)
        ids = {previous.key(c, q) for c, q in rows}
        sources = {q for _, q in rows}
        size = len(ids)
        key_hash = fingerprint(sorted(ids))
        require(len(rows) == size == doc["contexts"] == sum(states.values()) == sum(driver.REASONS.values())
                and len(sources) == doc["distinctSources"] and ids.isdisjoint(old | seen)
                and doc["typedChecks"] == doc["nativeChecks"] == 2 * size and doc["assuranceChecks"] == 4 * size
                and doc["priorReasons"] == driver.REASONS and doc["deferred"] == 0
                and doc["resolvedStates"] == states, (name, "missing or duplicate checks"))
        require(doc["serverVersion"] == 160015 and doc["postgresSha256"] == survey["postgresSha256"]
                and doc["binarySha256"] == current and doc["priorBinarySha256"] == driver.PRIOR == grouped.PRIOR
                and doc["driverSha256"] == digest(Path(driver.__file__))
                and doc["matrixDriverSha256"] == digest(Path(previous.matrix.__file__))
                and doc["sourcesSha256"] == driver.SOURCES and doc["nativeSha256"] == driver.NATIVE
                and doc["syntaxSha256"] == driver.SYNTAX and doc["priorReportsSha256"] == driver.BEFORE,
                (name, "mixed artifacts"))
        if driver == bodies:
            require(doc["bodyDriverSha256"] == digest(Path(previous.bodies.__file__))
                    and doc["stockBodyDriverSha256"] == digest(Path(previous.stock_bodies.__file__))
                    and doc["expressionDriverSha256"] == digest(Path(previous.expressions.__file__))
                    and doc["descriptorChecks"] == 252 and len(doc["stages"]) == 63
                    and sum(doc["stages"].values()) == size, "body stages changed")
        else:
            require(doc["sharedDriverSha256"] == digest(Path(previous.calls.__file__))
                    and key_hash == doc["contextsSha256"] and states == doc["nativeStates"], name)
        if driver == grouped:
            require(doc["baselineSha256"] == grouped.BASE_SHA and doc["bindingsSha256"] == grouped.BINDINGS
                    and doc["viewsSha256"] == grouped.VIEWS and doc["viewChecks"] == 2 * states["00000"]
                    and doc["reportsSha256"] != survey["reportsSha256"] == grouped.BEFORE
                    and len(controls) == doc["includedControls"] == 18 and controls <= ids
                    and fingerprint(sorted(controls)) == doc["groupControlsSha256"]
                    == summary["separateGroupControls"]["contextsSha256"], "grouped view or control changed")
        if driver == edges:
            require(doc["storedCallProbes"] == 70 and sum(sum(group.values()) for group in doc["groups"].values()) == size, "changed edge groups")
        groups[name] = dict(contexts=size, contextsSha256=key_hash, distinctSources=len(sources), resolvedStates=states)
        seen.update(ids)
        texts.update(sources)
        totals.update(states)
    boundary = read(folder, "visible-system-grouping-aggregates")["primaryKeyControls"]
    ctx = dict(tables=[aggregates.with_primary(table, ["i"])], routineRegistry=dict(
        searchPath=["public"], definitions=aggregates.matrix.definitions("anyelement")))
    outside = {previous.key(ctx, q) for attr in aggregates.calls.TYPES for _, label, q in aggregates.programs(attr)
               if label == "partKey"}
    require(boundary["contexts"] == boundary["deferred"] == len(outside) == 6 and boundary["nativeChecks"] == 24
            and outside.isdisjoint(old | seen) and boundary["contextsSha256"] == fingerprint(sorted(outside))
            and boundary["nativeSha256"] == "d2f8079aa7cec01219e987221b7b8931f082660139bbb02bcc1d66b1e250b962",
            "incomplete primary key controls")
    require(fingerprint(sorted(seen)) == CONTEXTS and len(seen) == 7680 and len(texts) == 1386,
            "grouping population changed")
    prior = summary["combined"]
    combined = dict(contexts=len(old | seen), distinctSources=len(old_sql | texts),
                    resolved=prior["resolved"] + sum(totals.values()), retained=prior["retained"],
                    resolvedStates=Counter(prior["resolvedStates"]) + totals)
    require(combined["contexts"] == combined["resolved"] + combined["retained"]
            and sum(combined["resolvedStates"].values()) == combined["resolved"], "combined replay changed")
    return old | seen, old_sql | texts, dict(
        contexts=len(seen), contextsSha256=CONTEXTS, distinctSources=len(texts), groups=groups,
        includedGroupControls=len(controls), resolvedStates=totals, resolved=sum(totals.values()),
        retained=0, deferred=0, combined=combined, separatePrimaryKeyControls=boundary)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = inventory_and_counts(args.reports)[2]
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "newly decided grouping contexts across", result["distinctSources"], "SQL texts")
