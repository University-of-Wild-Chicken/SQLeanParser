#!/usr/bin/env python3
"""Reconstruct supplied catalogs and deduplicate system application calls."""
import argparse
from collections import Counter
import json
from pathlib import Path

import audit_visible_system_applications as survey
import check_visible_system_application_bodies_cli as bodies
import check_visible_system_application_expressions_cli as expressions
import check_visible_system_applications_cli as matrix
import check_visible_system_argument_population as earlier
import check_visible_system_call_bodies_cli as stock_bodies
import check_visible_system_competition_cli as competition
import check_visible_system_overloads_cli as overloads
import check_visible_system_row_calls_cli as calls
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


# Only the archived, byte-identical report may carry the original
# 18 deferrals. The live expression driver checks their resolutions.
ARCHIVED_EXPRESSIONS = "b00a8336aa01822fc445caed711c2fa30df58fa6446f2def1a5578b499b201a0"


def key(context, sql):
    reg = context["routineRegistry"]
    path = reg["searchPath"]
    effective = path if "pg_catalog" in path else ["pg_catalog", *path]
    source = fingerprint((sql, context["tables"], sorted(reg["definitions"])))
    return fingerprint((source, effective))


def inventories(table):
    survey_queries = [sql for _, _, _, sql in matrix.programs()]
    registrations, sources = [], []
    for signature in survey.SIGNATURES:
        for path in survey.PATHS:
            registry = dict(searchPath=path, definitions=matrix.definitions(signature))
            ctx = dict(tables=[table], routineRegistry=registry)
            registrations.append(ctx)
            sources.extend((signature, path, sql) for sql in survey_queries)
    base = json.loads(matrix.BASE.read_bytes())
    require(fingerprint(registrations) == base["contextsSha256"] and fingerprint(sources) == survey.SOURCES,
            "application catalog changed")
    yield matrix, [(ctx, sql) for ctx in registrations for sql in survey_queries]
    facts = matrix.stock()
    items = list(competition.programs(facts))
    rows = [(competition.context(table, item), item[-1]) for item in items]
    require(fingerprint(items) == competition.SOURCES and fingerprint(list(facts.values())) == competition.FACTS
            and fingerprint([c for c, _ in rows]) == competition.CONTEXTS, "changed stock competitors")
    yield competition, rows
    cases = list(overloads.batches(table))
    require(fingerprint(cases) == overloads.SOURCES, "changed overload groups")
    yield overloads, [(ctx, sql) for _, ctx, queries in cases for sql in queries]
    definitions = list(bodies.inventory(table))
    require(fingerprint(definitions) == bodies.SOURCES, "changed routine bodies")
    yield bodies, [(ctx, item[-1]) for ctx, items in definitions for item in items]
    expr = list(expressions.inventory(table))
    require(fingerprint(expr) == expressions.SOURCES, "changed expression inventory")
    yield expressions, [(ctx, item[-1]) for ctx, items in expr for item in items]


def inventory_and_counts(folder):
    previous = matrix.BASE.parent
    old, old_sql, summary = earlier.inventory_and_counts(previous)
    require(summary == earlier.read(previous, "population") and digest(matrix.BASE) == matrix.BASE_SHA,
            "system column predecessor changed")
    base = earlier.read(previous, "system-applications")
    table, = earlier.read(previous, "visible-system-row-calls")["context"]["tables"]
    archived = digest(folder / "visible-system-application-expressions.json") == ARCHIVED_EXPRESSIONS
    main = earlier.read(folder, "visible-system-applications")
    require(main["baselineSha256"] == matrix.BASE_SHA and main["contextsSha256"] == base["contextsSha256"]
            and main["resolvedStates"] == base["deferredStates"] and main["retainedStates"] == base["decidedStates"]
            and main["priorReasons"] == base["reasons"] and main["retainedReportsSha256"] == matrix.RETAINED
            and main["pendingReportsSha256"] == matrix.PENDING and main["bindingsSha256"] == matrix.BINDINGS
            and main["nativeOutputsSha256"] == matrix.OUTPUTS, "changed survey baseline")
    prior, current, postgres = base["binarySha256"], main["binarySha256"], main["postgresSha256"]
    require(prior == matrix.PRIOR and current != prior, "expected a new parser")
    result, seen, texts = {}, set(), set()
    resolved, retained = Counter(), Counter()
    for driver, rows in inventories(table):
        label = driver.__name__.removeprefix("check_").removesuffix("_cli").replace("_", "-")
        doc = earlier.read(folder, label)
        pins = survey if driver == matrix else driver
        before = base["reportsSha256"] if driver == matrix else driver.BEFORE
        require(doc["serverVersion"] == 160015 and doc["binarySha256"] == current
                and doc["postgresSha256"] == postgres and doc["priorBinarySha256"] == prior
                and ((driver == expressions and archived) or doc["driverSha256"] == digest(Path(driver.__file__)))
                and doc["sourcesSha256"] == pins.SOURCES and doc["nativeSha256"] == pins.NATIVE
                and doc["syntaxSha256"] == driver.SYNTAX and doc["priorReportsSha256"] == before,
                (label, "mixed artifacts"))
        if driver in (matrix, competition, overloads):
            require(doc["sharedDriverSha256"] == digest(Path(calls.__file__))
                    and doc["retainedReportsSha256"] == driver.RETAINED, (label, "retained decisions"))
        if driver in (bodies, overloads, expressions):
            require(doc["matrixDriverSha256"] == main["driverSha256"], (label, "signature driver"))
        if driver == bodies:
            require(doc["bodyDriverSha256"] == digest(Path(stock_bodies.__file__))
                    and doc["descriptorChecks"] == 140 and len(doc["stages"]) == 27, "incomplete body stages")
        if driver == competition:
            require(doc["table"] == table and doc["candidatesSha256"] == competition.FACTS
                    and doc["contextsSha256"] == competition.CONTEXTS, "wrong column or routine catalog")
        identities = {key(ctx, sql) for ctx, sql in rows}
        sqls = {sql for _, sql in rows}
        new, same = doc["resolvedStates"], doc.get("retainedStates", {})
        require(not (identities & (seen | old)) and doc["deferred"] == 0
                and len(rows) == len(identities) == doc["contexts"] == sum(new.values()) + sum(same.values())
                and len(sqls) == doc["distinctSources"] and doc["nativeChecks"] == doc["typedChecks"] == 2*len(rows)
                and sum(doc["priorReasons"].values()) == sum(new.values())
                and doc["assuranceChecks"] == (324 if driver == competition else 4*len(rows)),
                (label, "incomplete or duplicated inputs"))
        if driver != matrix:
            require(doc["priorReasons"] == driver.REASONS, (label, "deferral reasons"))
        if "nativeStates" in doc:
            require(Counter(new) + Counter(same) == doc["nativeStates"], (label, "changed SQLSTATEs"))
        result[label] = dict(contexts=len(rows), distinctSources=len(sqls), contextsSha256=fingerprint(sorted(identities)),
                             resolvedStates=new, retainedStates=same)
        resolved.update(new)
        retained.update(same)
        seen.update(identities)
        texts.update(sqls)
    grouping = earlier.read(folder, "visible-system-application-expressions")["groupControls"]
    controls = [(ctx, row[-1]) for ctx, items in expressions.inventory(table, True) for row in items]
    outside = {key(ctx, sql) for ctx, sql in controls}
    require(not (outside & (seen | old)) and len(controls) == len(outside) == 18
            and grouping["deferred"] == (18 if archived else 0)
            and grouping["sourcesSha256"] == expressions.GROUP_SOURCES
            and grouping["syntaxSha256"] == expressions.GROUP_SYNTAX
            and grouping["nativeSha256"] == expressions.GROUP_NATIVE
            and grouping["priorReportsSha256"] == expressions.GROUP_BEFORE
            and grouping["resolvedStates"] == ({} if archived else {"00000": 18})
            and grouping["typedChecks"] == grouping["nativeChecks"] == 36 and grouping["assuranceChecks"] == 72
            and grouping["priorReasons"] == {"group_by": 18} and grouping["nativeStates"] == {"00000": 18},
            "grouping control overlap")
    require(fingerprint(sorted(seen)) == "ac7fa1690bf0be1e8a8411f6a641ed324c846df0b03ecd59ac067bab2b8f422a",
            "changed application input set")
    require(resolved == {"00000": 11321, "42725": 2649, "42803": 54, "42804": 1, "42809": 572, "42883": 1593}
            and retained == {"00000": 1516, "42809": 288, "42883": 396}, "changed decisions")
    combined = summary["combined"]
    union = dict(contexts=len(old | seen), distinctSources=len(old_sql | texts),
                 resolved=combined["resolved"] + sum(resolved.values()),
                 retained=combined["retained"] + sum(retained.values()),
                 resolvedStates=Counter(combined["resolvedStates"]) + resolved)
    require(union["resolved"] + union["retained"] == union["contexts"], "unaccounted contexts")
    return old | seen, old_sql | texts, dict(
        contexts=len(seen), distinctSources=len(texts), contextsSha256=fingerprint(sorted(seen)),
        resolved=sum(resolved.values()), resolvedStates=resolved, retained=sum(retained.values()),
        retainedStates=retained, deferred=0, groups=result, combined=union,
        separateGroupControls=dict(deferred=grouping["deferred"], contextsSha256=fingerprint(sorted(outside)),
                                   **({} if archived else {"resolved": len(outside)})))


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
    print(result["contexts"], "contexts,", result["resolved"], "new,", result["retained"], "retained")
