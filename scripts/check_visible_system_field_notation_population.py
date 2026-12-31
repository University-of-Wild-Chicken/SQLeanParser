#!/usr/bin/env python3
"""Recount field notation, repeated output labels, and nine SQL and PL/pgSQL body forms."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_visible_system_correlated_call_population as previous
import check_visible_system_duplicate_fields_cli as duplicate
import check_visible_system_field_notation_bodies_cli as bodies
import check_visible_system_field_notation_cli as direct
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key
from check_visible_system_argument_population import read

BASE = direct.BASE.with_name("population.json")
BASE_SHA = "057a3a06f91fc48b0fb108e8d50003bff08246ccc91fbf7cafcaf3ad6b28cf63"
CONTEXTS = "10e61b9b0c57fc21be6bd45abcd562f1e640296ee3656915f76137f89aae31a4"
SOURCES = "43ee68130fd4f4f9d99085e64eeb51393f8889632745cc3429ff22d40b3e025d"
INNER = "6a97977b1354c5b059a2a113811550dd5848b8851e5cbf789cfe71875cc3ae69"
DRIVERS = (("visible-system-field-notation", direct), ("visible-system-duplicate-fields", duplicate),
           ("visible-system-field-notation-bodies", bodies))


def check_driver(driver, doc, pg, binary):
    scope_field = "scopesDriverSha256" if driver is duplicate else "scopeDriverSha256"
    require(doc["serverVersion"] == 160015 and doc["postgresSha256"] == pg and doc["binarySha256"] == binary
            and doc["priorBinarySha256"] == driver.PRIOR == direct.PRIOR
            and doc["driverSha256"] == digest(Path(driver.__file__))
            and doc["matrixDriverSha256"] == digest(Path(direct.matrix.__file__))
            and doc["notationDriverSha256"] == digest(Path(direct.notation.__file__))
            and doc[scope_field] == digest(Path(direct.survey.scopes.__file__))
            and doc["sharedDriverSha256"] == digest(Path(direct.calls.__file__)),
            (driver.__name__, "mixed parser, server or driver versions"))
    require(doc["contextsSha256"] == driver.CONTEXTS and doc["sourcesSha256"] == driver.SOURCES
            and doc["syntaxSha256"] == driver.SYNTAX and doc["nativeSha256"] == driver.NATIVE
            and doc["priorReportsSha256"] == driver.BEFORE and doc["priorReasons"] == driver.REASONS
            and doc["bindingsSha256"] == driver.BINDINGS, (driver.__name__, "changed evidence"))
    if driver is not duplicate:
        require(doc["surveyDriverSha256"] == digest(Path(direct.survey.__file__)), "changed field-notation survey")
    if driver is not direct:
        require(doc["viewsSha256"] == driver.VIEWS, "changed stored view evidence")


def check_selects(driver, table, doc):
    base, _ = direct.baseline()
    inputs, kept, new, modes = [], [], [], {}
    resolved, retained, by_call, groups, enriched = Counter(), Counter(), Counter(), Counter(), Counter()
    for schema, ctx, items in driver.batches(table):
        counts = modes.setdefault(schema, Counter())
        for item in items:
            ident = key(ctx, item[-1])
            if driver is direct:
                state = direct.state(schema, item)
                earlier = direct.is_retained(len(inputs))
                if not earlier:
                    by_call[item.routine] += 1
                    groups[direct.survey.category(item)] += 1
                elif item.source == "duplicate":
                    enriched[state] += 1
            else:
                attr, label, _ = item
                state = duplicate.state(schema, label)
                earlier = duplicate.is_retained(label)
                if duplicate.legacy(label, attr):
                    require(earlier, ("new label classified as retained", label))
                    enriched[state] += 1
            inputs.append((ident, schema, *item))
            counts[state] += 1
            if earlier:
                kept.append(ident)
                retained[state] += 1
            else:
                new.append(ident)
                resolved[state] += 1
    require(fingerprint(inputs) == driver.SOURCES
            and doc["resolvedContextsSha256"] == fingerprint(sorted(new)) == driver.PENDING_IDS
            and doc["retainedContextsSha256"] == fingerprint(sorted(kept)) == driver.RETAINED_IDS
            and doc["retainedReportsSha256"] == driver.RETAINED_REPORTS
            and doc["nativeStates"] == resolved + retained == driver.STATES
            and doc["retainedStates"] == retained == driver.RETAINED and resolved == driver.RESOLVED
            and doc["enrichedStates"] == enriched == driver.ENRICHED and doc["enriched"] == sum(enriched.values()),
            (driver.__name__, "changed prior decisions or unsupported groups"))
    if driver is direct:
        require(len(new) == 276 and len(kept) == 1260 and enriched == {"42702": 11}
                and doc["baselineSha256"] == direct.BASE_SHA and doc["argumentViewsSha256"] == direct.ARGUMENTS
                and doc["resolvedByCall"] == by_call == base["deferredByCall"]
                and doc["resolvedByCategory"] == groups == base["deferredByCategory"]
                and doc["assuranceChecks"] == 4 * (len(new) + doc["enriched"])
                and doc["viewChecks"] == doc["rowChecks"] == 810 and doc["argumentViewChecks"] == 28,
                "changed survey bindings or native probes")
    else:
        require(len(new) == 1566 and len(kept) == 1026 and doc["byMode"] == modes
                and enriched == {"42702": 108, "42703": 36, "42P01": 72}
                and doc["assuranceChecks"] == 4 * len(inputs) and doc["viewChecks"] == 912
                and doc["qualifiedViewChecks"] == 168 and doc["rowChecks"] == 1080,
                "changed duplicate-label probes")
    return [(row[0], row[-1]) for row in inputs], resolved, retained


def check_bodies(table, doc):
    batches = list(bodies.inventory(table))
    prior = bodies.previous
    require(doc["correlatedCallBodyDriverSha256"] == digest(Path(prior.__file__))
            and doc["correlatedBodyDriverSha256"] == digest(Path(prior.previous.__file__))
            and doc["listBodyDriverSha256"] == digest(Path(bodies.lists.__file__))
            and doc["bodyDriverSha256"] == digest(Path(bodies.lists.joined.bodies.__file__))
            and doc["stockBodyDriverSha256"] == digest(Path(bodies.lists.joined.bodies.stock.__file__))
            and doc["groupingBodyDriverSha256"] == digest(Path(prior.previous.grouped.__file__))
            and fingerprint(batches) == bodies.SOURCES, "changed body replay drivers or inventory")
    rows, states, stages, native = [], Counter(), Counter(), Counter()
    for ctx, items in batches:
        schema, = ctx["routineRegistry"]["searchPath"]
        for _, label, kind, sql in items:
            rows.append((key(ctx, sql), sql))
            state = bodies.state(schema, label)
            states[state] += 1
            stages[kind + "/" + state] += 1
            if kind.startswith("plpgsql"):
                native["plpgsql-creation/00000"] += 2
                native["plpgsql-first-use/" + state] += 2
            else:
                native[("do/" if kind == "do" else "sql-creation/") + state] += 2
    require(len(rows) == 1350 and states == bodies.STATES and len(stages) == 27
            and doc["stages"] == stages and doc["nativeStages"] == native
            and doc["descriptorChecks"] == 300 and doc["viewChecks"] == doc["rowChecks"] == 192
            and doc["innerReportsSha256"] == INNER
            and doc["assuranceChecks"] == 5400 and doc["conflictingAstGroups"] == 0,
            "changed registration, first use or inline execution")
    return rows, states, Counter()


def replay_reports(binary, table, driver):
    """Recheck the exact static results behind each digest and preserve earlier decisions."""
    reports, kept, inner = [], [], []
    enriched = Counter()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "registry.json"
        if driver is bodies:
            for ctx, items in bodies.inventory(table):
                schema, = ctx["routineRegistry"]["searchPath"]
                queries = [sql for _, _, sql in bodies.queries(schema)]
                inner.extend(row["static"] for row in direct.calls.replay(binary, path, ctx, queries))
                for pair in bodies.lists.replay(binary, path, ctx, items):
                    for row in pair:
                        contract = bodies.previous.previous.body_contract(row["static"])
                        if contract["status"] == "valid":
                            checked = dict(contract, status="checked", assurance="executable",
                                           typePrecision="family", evidence="checker-acceptance")
                        else:
                            require(contract["status"] == "invalid", row["source"])
                            checked = dict(contract, status="rejected", assurance="executable")
                        if "creationAssurance" in contract:
                            checked["creationAssurance"] = dict(contract["creationAssurance"], assurance="executable")
                        reports.append((row["static"], contract, checked))
            return fingerprint(reports), fingerprint(inner)
        for schema, ctx, items in driver.batches(table):
            for offset in range(0, len(items), 96):
                chunk = items[offset:offset + 96]
                rows = direct.calls.replay(binary, path, ctx, [case[-1] for case in chunk])
                for item, row in zip(chunk, rows, strict=True):
                    index = len(reports)
                    doc = row["static"]
                    require(doc["status"] in ("valid", "invalid"), (item, doc))
                    reports.append(doc)
                    if driver is direct:
                        prior = direct.prior_report(index, item, doc)
                        state = direct.state(schema, item)
                    else:
                        attr, label, _ = item
                        prior = (duplicate.legacy(label, attr) or doc) if duplicate.is_retained(label) else None
                        state = duplicate.state(schema, label)
                    if prior is not None:
                        kept.append(prior)
                        if prior != doc:
                            enriched[state] += 1
    require(fingerprint(kept) == driver.RETAINED_REPORTS, (driver.__name__, "changed retained evidence"))
    return fingerprint(reports), enriched


def inventory_and_counts(folder, binary=None):
    require(digest(BASE) == BASE_SHA and digest(direct.BASE) == direct.BASE_SHA
            and digest(direct.calls.BASE) == direct.calls.BASE_SHA, "changed field-notation or table baseline")
    old, old_sql, summary = previous.inventory_and_counts(BASE.parent)
    require(summary == read(BASE.parent, "population") and len(old) == 197343 and len(old_sql) == 95348,
            "changed predecessor totals")
    base, _ = direct.baseline()
    current = read(folder, DRIVERS[0][0])["binarySha256"]
    require(current != direct.PRIOR == base["binarySha256"] and re.fullmatch("[0-9a-f]{64}", current)
            and (not binary or digest(binary) == current), "wrong parser for field-notation replay")
    table, = read(direct.calls.BASE.parent, "visible-system-row-calls")["context"]["tables"]
    controls = {key(ctx, sql) for inventory in (previous.previous.direct.control_inventory,
                                               direct.notation.collation_inventory)
                for ctx, sql in inventory(table)}
    seen, texts, groups, hashes = set(), set(), {}, []
    resolved, retained = Counter(), Counter()
    for name, driver in DRIVERS:
        doc = read(folder, name)
        check_driver(driver, doc, base["postgresSha256"], current)
        rows, new, same = check_bodies(table, doc) if driver is bodies else check_selects(driver, table, doc)
        ids = {ident for ident, _ in rows}
        sources = {sql for _, sql in rows}
        size = len(ids)
        require(size == len(rows) == doc["contexts"] == sum(new.values()) + sum(same.values())
                and len(sources) == doc["distinctSources"] and fingerprint(sorted(ids)) == driver.CONTEXTS
                and ids.isdisjoint(old) and ids.isdisjoint(seen) and ids.isdisjoint(controls)
                and sources.isdisjoint(old_sql) and sources.isdisjoint(texts)
                and sum(driver.REASONS.values()) == sum(new.values()) and doc["resolvedStates"] == new
                and doc.get("retainedStates", {}) == same and doc["nativeChecks"] == doc["typedChecks"] == 2 * size
                and doc["deferred"] == 0 and doc["priorCanonicalStateDifferences"] == doc["canonicalStateDifferences"] == 0
                and re.fullmatch("[0-9a-f]{64}", doc["reportsSha256"]) and doc["reportsSha256"] != driver.BEFORE,
                (name, "duplicate contexts, inventory or check counts changed"))
        if binary:
            detail = doc["innerReportsSha256"] if driver is bodies else doc["enrichedStates"]
            require(replay_reports(binary, table, driver) == (doc["reportsSha256"], detail),
                    (name, "changed live reports"))
        groups[name] = dict(contexts=size, contextsSha256=driver.CONTEXTS, distinctSources=len(sources),
                            resolvedStates=new, retainedStates=same)
        hashes.append(doc["reportsSha256"])
        seen.update(ids)
        texts.update(sources)
        resolved.update(new)
        retained.update(same)
    require(len(seen) == 5478 and fingerprint(sorted(seen)) == CONTEXTS and len(texts) == 2658
            and fingerprint(sorted(texts)) == SOURCES and sum(resolved.values()) == 3192
            and sum(retained.values()) == 2286, "changed field-notation population")
    require(not binary or digest(binary) == current, "changed parser during replay")
    prior = summary["combined"]
    combined = dict(contexts=len(old | seen), distinctSources=len(old_sql | texts),
                    resolved=prior["resolved"] + sum(resolved.values()),
                    retained=prior["retained"] + sum(retained.values()),
                    resolvedStates=Counter(prior["resolvedStates"]) + resolved)
    require(combined["contexts"] == combined["resolved"] + combined["retained"]
            and sum(combined["resolvedStates"].values()) == combined["resolved"], "combined replay changed")
    return old | seen, old_sql | texts, dict(
        contexts=len(seen), contextsSha256=CONTEXTS, distinctSources=len(texts), groups=groups,
        resolved=sum(resolved.values()), resolvedStates=resolved, retained=sum(retained.values()), retainedStates=retained,
        deferred=0, combined=combined, reportsSha256=fingerprint(hashes),
        priorCanonicalStateDifferences=0, canonicalStateDifferences=0,
        priorNotationControls=summary["priorNotationControls"],
        **{k: v for k, v in summary.items() if k.startswith("separate")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--binary", type=Path, help="recompute report hashes using this parser")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = inventory_and_counts(args.reports, args.binary)[2]
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "field-notation contexts,", result["resolved"], "new,", result["retained"], "retained")
