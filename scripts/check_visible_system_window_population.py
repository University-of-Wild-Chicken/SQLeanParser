#!/usr/bin/env python3
"""Recount direct, routine and boundary window checks against the prior population."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

import check_visible_system_grouping_sets_population as previous
import check_visible_system_window_bodies_cli as bodies
import check_visible_system_window_edges_cli as edges
import check_visible_system_windows_cli as windows
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key
from check_visible_system_argument_population import read

CONTEXTS = "45873acd90bd0f3d427df25e7d89ad081350bfc0e4bb5f8bcbde8f2c8efc2ff6"
SOURCES = "da7b425c863dc2a6ec9db9d8c4d72dc94a914630d0e85e592dc54e1a04ae6720"
RETAINED = "299fe784e4a172639488876b72eebd76cca965717952f5dd9a7e0b0f347def45"
CONTROLS = "16a085c6d9270f9b4d062252d114f26bf86f4ce0dfe3261bd739c78b0b80b8f2"


def inventories(table):
    # The 58 early errors are part of the original survey, unlike the
    # extra name-resolution controls in the window boundary replay.
    sources = [(key(ctx, sql), sig, ctx["routineRegistry"]["searchPath"], attr, label, sql)
               for sig, ctx, items in windows.batches(table) for attr, label, sql in items]
    kept = [k for k, sig, _, attr, label, _ in sources if windows.retained(sig, attr, label)]
    require(fingerprint(sources) == windows.SOURCES and len(kept) == 58
            and fingerprint(sorted(kept)) == RETAINED, "changed direct window inputs")
    yield windows, windows.inventory(table)
    require(fingerprint(list(bodies.inventory(table))) == bodies.SOURCES, "changed window body inputs")
    yield bodies, bodies.identities(table)
    require(fingerprint(list(edges.batches(table))) == edges.SOURCES, "changed window boundary inputs")
    yield edges, edges.inventory(table)


def check_windows(doc, survey):
    forms = {label: ({"invalid": 120} if label in windows.ERRORS else {"valid": 44, "invalid": 76})
             for label in survey["byForm"]}
    require(doc["baselineSha256"] == windows.BASE_SHA
            and doc["groupingSetsDriverSha256"] == digest(Path(windows.grouped.__file__))
            and doc["contextsSha256"] == survey["contextsSha256"] == windows.CONTEXTS
            and doc["contexts"] == survey["contexts"] == 1920
            and doc["distinctSources"] == survey["distinctSources"] == 96
            and doc["retainedReportsSha256"] == windows.RETAINED and doc["pendingReportsSha256"] == windows.PENDING
            and sum(windows.STATES.values()) == survey["deferred"] == 1862
            and doc["rowChecks"] == 4 * windows.STATES["00000"]
            and len(forms) == 16 and doc["byForm"] == forms
            and all(sum(v.values()) == 120 for v in survey["byForm"].values()),
            "changed direct window observations")


def check_bodies(doc):
    require(doc["bodyDriverSha256"] == digest(Path(bodies.bodies.__file__))
            and doc["expressionDriverSha256"] == digest(Path(bodies.expr.__file__))
            and doc["stockBodyDriverSha256"] == digest(Path(bodies.bodies.stock.__file__))
            and doc["groupingBodyDriverSha256"] == digest(Path(bodies.grouped.__file__))
            and doc["windowSurveySha256"] == digest(Path(windows.survey.__file__)),
            "changed window body drivers")
    # All nine wrappers have identical inner-query outcomes. SQL validates
    # on creation. PL/pgSQL routines analyze the query on first use.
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
    require(doc["descriptorChecks"] == 288 and len(kinds) == 9 and len(stages) == 45
            and sum(stages.values()) == doc["contexts"] == 2592 and doc["distinctSources"] == 864
            and doc["stages"] == stages and doc["nativeStages"] == native, "changed routine stages")


def check_edges(table, doc, population):
    controls = [key(ctx, sql) for ctx, sql in edges.retained_inventory(table)]
    kept = doc["retainedControls"]
    require(doc["surveyDriverSha256"] == digest(Path(windows.survey.__file__))
            and doc["contexts"] == 744 and doc["distinctSources"] == 186 and doc["innerCallChecks"] == 48
            and len(controls) == len(set(controls)) == kept["contexts"] == 120
            and fingerprint(sorted(controls)) == kept["contextsSha256"] == CONTROLS
            and set(controls).isdisjoint(population) and kept["reportsSha256"] == edges.RETAINED
            and kept["nativeChecks"] == kept["typedChecks"] == 2 * len(controls)
            and kept["assuranceChecks"] == 4 * len(controls) and kept["nativeStates"] == {"42P20": 72, "42704": 48},
            "changed window boundary evidence or name controls")
    return kept


def inventory_and_counts(folder):
    predecessor = windows.BASE.parent
    require(digest(windows.BASE) == windows.BASE_SHA, "window baseline changed")
    old, old_sql, summary = previous.inventory_and_counts(predecessor)
    require(summary == read(predecessor, "population") and len(old) == 175863, "predecessor totals changed")
    survey = read(predecessor, "system-windows")
    require(survey["driverSha256"] == digest(Path(windows.survey.__file__))
            and survey["groupingDriverSha256"] == digest(Path(windows.survey.grouped.__file__))
            and survey["binarySha256"] == windows.PRIOR == read(predecessor, "visible-system-grouping-sets")["binarySha256"]
            and survey["serverVersion"] == 160015 and survey["reportsSha256"] == windows.BEFORE
            and survey["sourcesSha256"] == windows.SOURCES and survey["nativeSha256"] == windows.NATIVE
            and survey["syntaxSha256"] == windows.SYNTAX and survey["decidedStates"] == {"42883": 58}
            and survey["reasons"] == windows.REASONS and survey["deferredStates"] == windows.STATES,
            "wrong window survey")
    table, = read(windows.survey.grouped.BASE.parent, "visible-system-row-calls")["context"]["tables"]
    current = read(folder, "visible-system-windows")["binarySha256"]
    require(current != windows.PRIOR and re.fullmatch("[0-9a-f]{64}", current), "expected a new parser")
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
        same = survey["decidedStates"] if driver == windows else {}
        require(len(rows) == size == doc["contexts"] == sum(new.values()) + sum(same.values())
                and len(sources) == doc["distinctSources"] and ids.isdisjoint(old | seen)
                and doc["typedChecks"] == doc["nativeChecks"] == 2 * size and doc["assuranceChecks"] == 4 * size
                and doc["priorReasons"] == driver.REASONS and sum(driver.REASONS.values()) == sum(new.values())
                and doc["resolvedStates"] == new and doc.get("retainedStates", {}) == same and doc["deferred"] == 0,
                (name, "missing or duplicate checks"))
        require(doc["serverVersion"] == 160015 and doc["postgresSha256"] == survey["postgresSha256"]
                and doc["binarySha256"] == current and doc["priorBinarySha256"] == driver.PRIOR == windows.PRIOR
                and doc["driverSha256"] == digest(Path(driver.__file__))
                and doc["matrixDriverSha256"] == digest(Path(windows.matrix.__file__))
                and doc["sourcesSha256"] == driver.SOURCES and doc["nativeSha256"] == driver.NATIVE
                and doc["syntaxSha256"] == driver.SYNTAX and doc["priorReportsSha256"] == driver.BEFORE
                and re.fullmatch("[0-9a-f]{64}", doc["reportsSha256"]) and doc["reportsSha256"] != driver.BEFORE,
                (name, "mixed artifacts"))
        if driver == bodies:
            check_bodies(doc)
        else:
            require(doc["sharedDriverSha256"] == digest(Path(windows.calls.__file__))
                    and doc["contextsSha256"] == key_hash and doc["nativeStates"] == Counter(new) + Counter(same)
                    and doc["bindingsSha256"] == driver.BINDINGS and doc["viewsSha256"] == driver.VIEWS
                    and doc["viewChecks"] == 2 * new["00000"], (name, "changed native view observations"))
        if driver == windows:
            check_windows(doc, survey)
        groups[name] = dict(contexts=size, contextsSha256=key_hash, distinctSources=len(sources),
                            resolvedStates=new, retainedStates=same)
        seen.update(ids)
        texts.update(sources)
        resolved.update(new)
        retained.update(same)
    require(len(seen) == 5256 and fingerprint(sorted(seen)) == CONTEXTS and len(texts) == 1146
            and fingerprint(sorted(texts)) == SOURCES and texts.isdisjoint(old_sql), "window population changed")
    kept = check_edges(table, read(folder, "visible-system-window-edges"), old | seen)
    prior = summary["combined"]
    combined = dict(contexts=len(old | seen), distinctSources=len(old_sql | texts),
                    resolved=prior["resolved"] + sum(resolved.values()), retained=prior["retained"] + sum(retained.values()),
                    resolvedStates=Counter(prior["resolvedStates"]) + resolved)
    require(combined["contexts"] == combined["resolved"] + combined["retained"]
            and sum(combined["resolvedStates"].values()) == combined["resolved"], "combined replay changed")
    return old | seen, old_sql | texts, dict(
        contexts=len(seen), contextsSha256=CONTEXTS, distinctSources=len(texts), groups=groups,
        resolved=sum(resolved.values()), resolvedStates=resolved, retained=sum(retained.values()), retainedStates=retained,
        deferred=0, combined=combined, separateRetainedWindowControls=kept,
        **{name: value for name, value in summary.items() if name.startswith("separate")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = inventory_and_counts(args.reports)[2]
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "window contexts,", result["resolved"], "new,", result["retained"], "retained")
