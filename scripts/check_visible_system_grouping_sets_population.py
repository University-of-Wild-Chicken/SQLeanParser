#!/usr/bin/env python3
"""Recount disjoint grouping sets, routine bodies, key and DISTINCT replays."""
import argparse
from collections import Counter
import json
from pathlib import Path

import check_visible_system_distinct_cli as distinct
import check_visible_system_grouping_keys_cli as keys
import check_visible_system_grouping_population as previous
import check_visible_system_grouping_sets_bodies_cli as bodies
import check_visible_system_grouping_sets_cli as grouped
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key
from check_visible_system_argument_population import read

CONTEXTS = "c31ab47f9d69cb6179b21305d97033cbfd9489df2737137d110aa80050b9ae22"
NORMALIZED = "b28e84885e2804040fefa55f68245065aa3f9e285b6ce7f55ce4b76c23320bcb"
KEY_CONTROLS = "ac21b785d88fd41be2af148f29a01c3f65f5c6f25f5b9fd46ca1fbfcb356c99b"


def inventories(table):
    # The survey hashes each SQL source with its effective catalog identity.
    sources = [(key(ctx, sql), sig, ctx["routineRegistry"]["searchPath"], attr, label, sql)
               for sig, ctx, items in grouped.batches(table) for attr, label, sql in items]
    require(fingerprint(sources) == grouped.SOURCES, "changed grouping sets survey inputs")
    yield grouped, grouped.inventory(table)
    require(fingerprint(list(bodies.inventory(table))) == bodies.SOURCES, "changed routine catalogs")
    yield bodies, bodies.identities(table)
    for driver in (keys, distinct):
        require(fingerprint(list(driver.batches(table))) == driver.SOURCES, driver.__name__)
        yield driver, driver.inventory(table)


def check_bodies(doc):
    require(doc["bodyDriverSha256"] == digest(Path(bodies.bodies.__file__))
            and doc["expressionDriverSha256"] == digest(Path(bodies.expr.__file__))
            and doc["stockBodyDriverSha256"] == digest(Path(bodies.bodies.stock.__file__))
            and doc["groupingBodyDriverSha256"] == digest(Path(previous.bodies.__file__)),
            "changed grouping sets body drivers")
    # Each wrapper receives the same inner-query outcomes. PL/pgSQL
    # routines defer query analysis until first use, unlike a DO block.
    kinds = [kind for kind, _ in bodies.bodies.wrappers("SELECT 1", True)]
    stages, native = {}, Counter()
    for state, count in bodies.STATES.items():
        for kind in kinds:
            n = count // len(kinds)
            stages[kind + "/" + state] = n
            if kind.startswith("plpgsql"):
                native["plpgsql-creation/00000"] += 2 * n
                native["plpgsql-first-use/" + state] += 2 * n
            else:
                native[("do/" if kind == "do" else "sql-creation/") + state] += 2 * n
    require(doc["descriptorChecks"] == 288 and len(stages) == 27 and sum(stages.values()) == doc["contexts"]
            and doc["stages"] == stages and doc["nativeStages"] == native, "changed routine stages")


def check_keys(table, doc, boundary, population):
    # Project the two explicit key modes back to the six original inputs.
    # Without the flag, those catalogs still admit both native outcomes.
    projections = {False: set(), True: set()}
    for sig, ctx, cases in keys.batches(table):
        relation, = ctx["tables"]
        if (relation["primaryKey"] == ["i"] and sig == "anyelement"
                and ctx["routineRegistry"]["searchPath"] == ["public"]):
            bare = {k: v for k, v in relation.items() if k != "primaryKeyDeferrable"}
            projections[relation["primaryKeyDeferrable"]].update(
                key(dict(ctx, tables=[bare]), sql) for label, _, sql in cases if label == "base")
    omitted = projections[False]
    require(doc["aggregateDriverSha256"] == digest(Path(previous.aggregates.__file__))
            and doc["initiallyDeferredChecks"] == doc["contexts"] and doc["omittedMetadata"] == boundary
            and doc["viewDependencyChecks"] == 2 * keys.STATES["00000"] and len(doc["malformedMetadata"]) == 12
            and omitted == projections[True] and len(omitted) == boundary["deferred"] == 6
            and fingerprint(sorted(omitted)) == boundary["contextsSha256"] and omitted.isdisjoint(population),
            "changed primary key metadata boundary")
    controls = [key(ctx, sql) for ctx, sql in keys.retained_inventory(table)]
    kept = doc["retainedControls"]
    require(len(controls) == len(set(controls)) == kept["contexts"] == 192
            and fingerprint(sorted(controls)) == kept["contextsSha256"] == KEY_CONTROLS
            and set(controls).isdisjoint(population | omitted)
            and kept["nativeChecks"] == kept["typedChecks"] == 2 * len(controls)
            and kept["assuranceChecks"] == 4 * len(controls) and kept["nativeStates"] == {"42703": 96, "42803": 96},
            "changed primary key error controls")
    variants = [key(ctx, sql) for ctx, sql in keys.normalized_inventory(table)]
    normalized = doc["normalizedKeyControls"]
    require(len(variants) == len(set(variants)) == normalized["contexts"] == 96
            and fingerprint(sorted(variants)) == normalized["contextsSha256"] == NORMALIZED
            and set(variants).isdisjoint(population | omitted | set(controls))
            and normalized["nativeChecks"] == normalized["typedChecks"] == 2 * len(variants),
            "changed primary key normalization controls")
    return kept, normalized


def inventory_and_counts(folder):
    predecessor = grouped.BASE.parent
    require(digest(grouped.BASE) == grouped.BASE_SHA, "grouping sets baseline changed")
    old, old_sql, summary = previous.inventory_and_counts(predecessor)
    require(summary == read(predecessor, "population"), "predecessor totals changed")
    survey = read(predecessor, "system-grouping-sets")
    require(survey["driverSha256"] == digest(Path(grouped.survey.__file__))
            and survey["groupingDriverSha256"] == digest(Path(previous.grouped.__file__))
            and survey["binarySha256"] == grouped.PRIOR == read(predecessor, "visible-system-grouping")["binarySha256"]
            and survey["serverVersion"] == 160015 and survey["reportsSha256"] == grouped.BEFORE
            and survey["reasons"] == grouped.REASONS and survey["deferredStates"] == grouped.STATES,
            "wrong grouping sets survey")
    table, = read(previous.grouped.BASE.parent, "visible-system-row-calls")["context"]["tables"]
    current = read(folder, "visible-system-grouping-sets")["binarySha256"]
    require(current != grouped.PRIOR, "expected a new parser")
    seen, texts, groups = set(), set(), {}
    resolved, retained = Counter(), Counter()
    for driver, cases in inventories(table):
        name = driver.__name__.removeprefix("check_").removesuffix("_cli").replace("_", "-")
        doc = read(folder, name)
        rows = list(cases)
        ids = {key(ctx, sql) for ctx, sql in rows}
        sources = {sql for _, sql in rows}
        size = len(ids)
        key_hash = fingerprint(sorted(ids))
        new = driver.STATES
        same = survey["decidedStates"] if driver == grouped else {}
        require(len(rows) == size == doc["contexts"] == sum(new.values()) + sum(same.values())
                and len(sources) == doc["distinctSources"] and ids.isdisjoint(old | seen)
                and doc["typedChecks"] == doc["nativeChecks"] == 2 * size and doc["assuranceChecks"] == 4 * size
                and doc["priorReasons"] == driver.REASONS and sum(driver.REASONS.values()) == sum(new.values())
                and doc["resolvedStates"] == new and doc.get("retainedStates", {}) == same and doc["deferred"] == 0,
                (name, "missing or duplicate checks"))
        require(doc["serverVersion"] == 160015 and doc["postgresSha256"] == survey["postgresSha256"]
                and doc["binarySha256"] == current and doc["priorBinarySha256"] == driver.PRIOR == grouped.PRIOR
                and doc["driverSha256"] == digest(Path(driver.__file__))
                and doc["matrixDriverSha256"] == digest(Path(grouped.matrix.__file__))
                and doc["sourcesSha256"] == driver.SOURCES and doc["nativeSha256"] == driver.NATIVE
                and doc["syntaxSha256"] == driver.SYNTAX and doc["priorReportsSha256"] == driver.BEFORE
                and doc["reportsSha256"] != driver.BEFORE, (name, "mixed artifacts"))
        if driver == bodies:
            check_bodies(doc)
        else:
            require(doc["sharedDriverSha256"] == digest(Path(grouped.calls.__file__))
                    and doc["contextsSha256"] == key_hash and doc["nativeStates"] == Counter(new) + Counter(same),
                    (name, "changed native decisions"))
        if driver in (grouped, distinct):
            require(doc["bindingsSha256"] == driver.BINDINGS and doc["viewsSha256"] == driver.VIEWS
                    and doc["viewChecks"] == 2 * new["00000"], (name, "changed view probes"))
        if driver == grouped:
            require(doc["separateSubtotalControls"] == dict(
                contexts=7, contextsSha256="80cbec70802348cb7db72df6b2dd9443b68ddb32fd6f750f0a8a80675d4dd7f0",
                typedChecks=14, nativeChecks=14, assuranceChecks=28), "changed subtotal or first error controls")
            require(doc["separateMaskControls"] == dict(
                contexts=13, nativeStates={"00000": 6, "42803": 6, "54023": 1},
                contextsSha256="32b2614e2f429355d7b0b0f755241b6a20dcc09d2ccd4eacdf7ca59f81b5a154",
                typedChecks=26, nativeChecks=26, assuranceChecks=52), "changed GROUPING controls")
            require(doc["baselineSha256"] == grouped.BASE_SHA and key_hash == survey["contextsSha256"]
                    and doc["retainedReportsSha256"] == grouped.RETAINED and doc["pendingReportsSha256"] == grouped.PENDING
                    and doc["rowChecks"] == 4 * new["00000"] and size == survey["contexts"]
                    and sum(new.values()) == survey["deferred"] and doc["byForm"].keys() == survey["byForm"].keys()
                    and all(sum(doc["byForm"][k].values()) == sum(v.values()) for k, v in survey["byForm"].items())
                    and sum((Counter(v) for v in doc["byForm"].values()), Counter())
                    == {"valid": new["00000"], "invalid": size - new["00000"]},
                    "changed grouping sets evidence")
        if driver == distinct:
            forms = Counter(kind for _, _, items in distinct.batches(table) for kind, _, _ in items)
            require(doc["edgeDriverSha256"] == digest(Path(previous.edges.__file__)) and doc["storedCallProbes"] == 50
                    and {k: sum(v.values()) for k, v in doc["groups"].items()} == forms
                    and sum((Counter(v) for v in doc["groups"].values()), Counter()) == new, "changed DISTINCT groups")
        groups[name] = dict(contexts=size, contextsSha256=key_hash, distinctSources=len(sources),
                            resolvedStates=new, retainedStates=same)
        seen.update(ids)
        texts.update(sources)
        resolved.update(new)
        retained.update(same)
    require(fingerprint(sorted(seen)) == CONTEXTS and len(seen) == 6688 and len(texts) == 1360
            and len(texts & old_sql) == 10, "grouping sets population changed")
    boundary = summary["separatePrimaryKeyControls"]
    kept, normalized = check_keys(table, read(folder, "visible-system-grouping-keys"), boundary, old | seen)
    prior = summary["combined"]
    combined = dict(contexts=len(old | seen), distinctSources=len(old_sql | texts),
                    resolved=prior["resolved"] + sum(resolved.values()), retained=prior["retained"] + sum(retained.values()),
                    resolvedStates=Counter(prior["resolvedStates"]) + resolved)
    require(combined["contexts"] == combined["resolved"] + combined["retained"]
            and sum(combined["resolvedStates"].values()) == combined["resolved"], "combined replay changed")
    return old | seen, old_sql | texts, dict(
        contexts=len(seen), contextsSha256=CONTEXTS, distinctSources=len(texts), groups=groups,
        resolved=sum(resolved.values()), resolvedStates=resolved, retained=sum(retained.values()), retainedStates=retained,
        deferred=0, combined=combined, separatePrimaryKeyControls=boundary,
        separateMaskControls=read(folder, "visible-system-grouping-sets")["separateMaskControls"],
        separateSubtotalControls=read(folder, "visible-system-grouping-sets")["separateSubtotalControls"],
        separateRetainedKeyControls=kept,
        separateNormalizedKeyControls=normalized)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = inventory_and_counts(args.reports)[2]
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "grouping sets contexts,", result["resolved"], "new,", result["retained"], "retained")
