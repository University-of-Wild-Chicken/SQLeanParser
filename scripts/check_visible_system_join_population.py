#!/usr/bin/env python3
"""Recount joined system-column calls and keep scope controls outside the totals."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

import check_visible_system_window_population as previous
import check_visible_system_join_bodies_cli as bodies
import check_visible_system_join_edges_cli as edges
import check_visible_system_join_fields_cli as fields
import check_visible_system_joins_cli as joins
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key
from check_visible_system_argument_population import read

CONTEXTS = "5d8962fcbcbd66bd5717789365792c8803fedf3025fa3589c624f406acd85788"
SOURCES = "58a1ed0dff4904c98715f31476ca0308219b9822363b97785004214f1af1b58d"


def inventories(table):
    sources = [(key(ctx, sql), sig, ctx["routineRegistry"]["searchPath"], attr, label, sql)
               for sig, ctx, items in joins.batches(table) for attr, label, sql in items]
    require(fingerprint(sources) == joins.SOURCES, "changed direct join inputs")
    yield joins, joins.inventory(table)
    require(fingerprint(list(bodies.inventory(table))) == bodies.SOURCES, "changed join body inputs")
    yield bodies, bodies.identities(table)
    for driver in (edges, fields):
        require(fingerprint(list(driver.batches(table))) == driver.SOURCES, (driver.__name__, "changed join inputs"))
        yield driver, driver.inventory(table)


def check_scope(table, doc, baseline, population):
    # Use only the registry where the original scope probes were run.
    ctx, = [c for sig, c, _ in joins.batches(table)
            if sig == "anyelement" and c["routineRegistry"]["searchPath"] == ["public"]]
    cases = [(label, sql, state) for attr in joins.calls.TYPES
             for label, sql, state, _ in joins.survey.scope_programs(attr)]
    ids = {key(ctx, sql) for _, sql, _ in cases}
    current = doc["separateScopeControls"]
    require(doc["priorScopeControls"] == baseline and len(cases) == len(ids) == current["contexts"] == 18
            and ids.isdisjoint(population)
            and fingerprint(sorted(ids)) == baseline["contextsSha256"] == current["contextsSha256"]
            and current["typedChecks"] == current["nativeChecks"] == 2 * len(ids)
            and current["assuranceChecks"] == 4 * len(ids) and current["genericRejections"] == 0
            and re.fullmatch("[0-9a-f]{64}", current["recordsSha256"])
            and current["recordsSha256"] != baseline["recordsSha256"], "changed join scope controls")
    # A comma-separated input and a CROSS JOIN need different namespaces.
    # A changed SQLSTATE on printing can never count as a resolved case.
    decided, deferred = Counter(), Counter()
    forms = {}
    changed = 0
    for label, _, state in cases:
        observed = current["byForm"][label]
        printed = observed["canonicalState"]
        if observed["status"] == "unsupported":
            require(label == "comma" and printed in ("42702", "42703"), (label, observed))
            code = "system_column"
            status = "unsupported"
            deferred[state] += 1
        else:
            require(printed == state, (label, observed))
            code = "postgresql." + state
            status = "invalid"
            decided[state] += 1
        changed += state != printed
        forms[label] = dict(sourceState=state, canonicalState=printed, code=code, status=status)
    require(current["byForm"] == forms and current["canonicalStateDifferences"] == changed
            and current["decidedStates"] == decided and current["deferredStates"] == deferred
            and current["deferred"] == sum(deferred.values())
            and decided + deferred == {"42702": 6, "42703": 6, "42P01": 6}, "changed join scope outcomes")
    return current


def check_joins(doc, survey):
    forms = {label: ({"invalid": 120} if label in joins.ERRORS else {"valid": 44, "invalid": 76})
             for label in survey["byForm"]}
    require(doc["baselineSha256"] == joins.BASE_SHA
            and doc["contextsSha256"] == survey["contextsSha256"] == joins.CONTEXTS
            and doc["contexts"] == survey["contexts"] == survey["deferred"] == 1920
            and doc["distinctSources"] == survey["distinctSources"] == 96
            and doc["rowChecks"] == 4 * joins.STATES["00000"]
            and len(forms) == 16 and doc["byForm"] == forms
            and all(v == {"unsupported": 120} for v in survey["byForm"].values()),
            "changed direct join observations")


def check_bodies(doc):
    require(doc["bodyDriverSha256"] == digest(Path(bodies.bodies.__file__))
            and doc["expressionDriverSha256"] == digest(Path(bodies.expr.__file__))
            and doc["stockBodyDriverSha256"] == digest(Path(bodies.bodies.stock.__file__))
            and doc["groupingBodyDriverSha256"] == digest(Path(bodies.grouped.__file__))
            and doc["joinSurveySha256"] == digest(Path(joins.survey.__file__)),
            "changed join body drivers")
    # Reconstruct the stage counts independently from the search paths.
    # Only the qualified call can see public.sys_score on the stock-only path.
    kinds = [kind for kind, _ in bodies.bodies.wrappers("SELECT 1", True)]
    stages, native = Counter(), Counter()
    descriptors = 0
    for sig in bodies.SIGNATURES:
        for label, _, _ in bodies.queries(sig):
            for path in bodies.PATHS:
                descriptors += 1
                visible = label == "cross" or "public" in path
                state = joins.ERRORS.get(label, "00000" if visible else "42883")
                for kind in kinds:
                    stages[kind + "/" + state] += 1
                    if kind.startswith("plpgsql"):
                        native["plpgsql-creation/00000"] += 2
                        native["plpgsql-first-use/" + state] += 2
                    else:
                        native[("do/" if kind == "do" else "sql-creation/") + state] += 2
    require(doc["descriptorChecks"] == descriptors == 288 and len(kinds) == 9 and len(stages) == 45
            and sum(stages.values()) == doc["contexts"] == 2592 and doc["distinctSources"] == 864
            and doc["stages"] == stages and doc["nativeStages"] == native, "changed routine stages")


def check_edges(driver, doc):
    size, sources, probes = (720, 180, 72) if driver == edges else (384, 96, 48)
    require(doc["surveyDriverSha256"] == digest(Path(joins.survey.__file__))
            and doc["contexts"] == size and doc["distinctSources"] == sources
            and doc["innerCallChecks"] == probes and doc["rowChecks"] == doc["viewChecks"],
            (driver.__name__, "changed join observations"))
    if driver == fields:
        require(doc["edgeDriverSha256"] == digest(Path(edges.__file__)), "changed join field probes")


def inventory_and_counts(folder):
    predecessor = joins.BASE.parent
    require(digest(joins.BASE) == joins.BASE_SHA, "join baseline changed")
    old, old_sql, summary = previous.inventory_and_counts(predecessor)
    require(summary == read(predecessor, "population") and len(old) == 181119, "predecessor totals changed")
    survey = read(predecessor, "system-joins")
    require(survey["driverSha256"] == digest(Path(joins.survey.__file__))
            and survey["groupingDriverSha256"] == digest(Path(joins.survey.grouped.__file__))
            and survey["binarySha256"] == joins.PRIOR == read(predecessor, "visible-system-windows")["binarySha256"]
            and survey["serverVersion"] == 160015 and survey["reportsSha256"] == joins.BEFORE
            and survey["sourcesSha256"] == joins.SOURCES and survey["nativeSha256"] == joins.NATIVE
            and survey["syntaxSha256"] == joins.SYNTAX and survey["decidedStates"] == {}
            and survey["reasons"] == joins.REASONS and survey["deferredStates"] == joins.STATES,
            "wrong join survey")
    table, = read(joins.survey.grouped.BASE.parent, "visible-system-row-calls")["context"]["tables"]
    direct = read(folder, "visible-system-joins")
    current = direct["binarySha256"]
    require(current != joins.PRIOR and re.fullmatch("[0-9a-f]{64}", current), "expected a new parser")
    seen, texts, groups = set(), set(), {}
    resolved = Counter()
    for driver, cases in inventories(table):
        name = driver.__name__.removeprefix("check_").removesuffix("_cli").replace("_", "-")
        doc = direct if driver == joins else read(folder, name)
        rows = list(cases)
        ids = {key(ctx, sql) for ctx, sql in rows}
        sources = {sql for _, sql in rows}
        size = len(ids)
        key_hash = fingerprint(sorted(ids))
        states = driver.STATES
        require(len(rows) == size == doc["contexts"] == sum(states.values()) == sum(driver.REASONS.values())
                and len(sources) == doc["distinctSources"] and ids.isdisjoint(old | seen)
                and doc["typedChecks"] == doc["nativeChecks"] == 2 * size and doc["assuranceChecks"] == 4 * size
                and doc["priorReasons"] == driver.REASONS and doc["resolvedStates"] == states
                and doc.get("retainedStates", {}) == {} and doc["deferred"] == 0, (name, "missing or duplicate checks"))
        require(doc["serverVersion"] == 160015 and doc["postgresSha256"] == survey["postgresSha256"]
                and doc["binarySha256"] == current and doc["priorBinarySha256"] == driver.PRIOR == joins.PRIOR
                and doc["driverSha256"] == digest(Path(driver.__file__))
                and doc["matrixDriverSha256"] == digest(Path(joins.matrix.__file__))
                and doc["sourcesSha256"] == driver.SOURCES and doc["nativeSha256"] == driver.NATIVE
                and doc["syntaxSha256"] == driver.SYNTAX and doc["priorReportsSha256"] == driver.BEFORE
                and doc["bindingsSha256"] == driver.BINDINGS and re.fullmatch("[0-9a-f]{64}", doc["reportsSha256"])
                and doc["reportsSha256"] != driver.BEFORE, (name, "mixed artifacts"))
        if driver == bodies:
            check_bodies(doc)
        else:
            require(doc["sharedDriverSha256"] == digest(Path(joins.calls.__file__))
                    and doc["contextsSha256"] == key_hash and doc["nativeStates"] == states
                    and doc["viewsSha256"] == driver.VIEWS and doc["viewChecks"] == 2 * states["00000"],
                    (name, "changed native view observations"))
            if driver == joins:
                check_joins(doc, survey)
            else:
                check_edges(driver, doc)
        groups[name] = dict(contexts=size, contextsSha256=key_hash, distinctSources=len(sources),
                            resolvedStates=states, retainedStates={})
        seen.update(ids)
        texts.update(sources)
        resolved.update(states)
    require(len(seen) == 5616 and fingerprint(sorted(seen)) == CONTEXTS and len(texts) == 1236
            and fingerprint(sorted(texts)) == SOURCES and texts.isdisjoint(old_sql), "join population changed")
    boundary = check_scope(table, direct, survey["separateScopeControls"], old | seen)
    prior = summary["combined"]
    combined = dict(contexts=len(old | seen), distinctSources=len(old_sql | texts),
                    resolved=prior["resolved"] + sum(resolved.values()), retained=prior["retained"],
                    resolvedStates=Counter(prior["resolvedStates"]) + resolved)
    require(combined["contexts"] == combined["resolved"] + combined["retained"]
            and sum(combined["resolvedStates"].values()) == combined["resolved"], "combined replay changed")
    return old | seen, old_sql | texts, dict(
        contexts=len(seen), contextsSha256=CONTEXTS, distinctSources=len(texts), groups=groups,
        resolved=sum(resolved.values()), resolvedStates=resolved, retained=0, retainedStates={},
        deferred=0, combined=combined, priorScopeControls=survey["separateScopeControls"], separateScopeControls=boundary,
        **{name: value for name, value in summary.items() if name.startswith("separate")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = inventory_and_counts(args.reports)[2]
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "join contexts,", result["resolved"], "new,",
          result["separateScopeControls"]["deferred"], "separate scope deferrals")
