#!/usr/bin/env python3
"""Recount correlated predicate calls, prior notation controls, and embedded bodies."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_visible_system_correlated_call_bodies_cli as bodies
import check_visible_system_correlated_calls_cli as direct
import check_visible_system_correlated_notation_cli as notation
import check_visible_system_correlated_population as previous
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key
from check_visible_system_argument_population import read

BASE = direct.BASE.with_name("population.json")
BASE_SHA = "866014fe9f9d0f6c92e288318718c9bd2d99429601c85eacff15e4fd8f8b7ce7"
CONTEXTS = "5058be9780f816c5aab398d987913130d1de341af66650cdb841a6e613933318"
SOURCES = "cf8fb2850568d1a5153618f59678c15cd73ad4e7626f8503ee974a558103d5a3"
DRIVERS = (("visible-system-correlated-calls", direct), ("visible-system-correlated-notation", notation),
           ("visible-system-correlated-call-bodies", bodies))


def check_driver(driver, doc, pg, binary):
    require(doc["serverVersion"] == 160015 and doc["postgresSha256"] == pg and doc["binarySha256"] == binary
            and doc["priorBinarySha256"] == driver.PRIOR == direct.PRIOR
            and doc["driverSha256"] == digest(Path(driver.__file__))
            and doc["matrixDriverSha256"] == digest(Path(direct.matrix.__file__))
            and doc["sharedDriverSha256"] == digest(Path(direct.calls.__file__)),
            (driver.__name__, "mixed parser, server or driver versions"))
    require(doc["contextsSha256"] == driver.CONTEXTS and doc["sourcesSha256"] == driver.SOURCES
            and doc["syntaxSha256"] == driver.SYNTAX and doc["nativeSha256"] == driver.NATIVE
            and doc["priorReportsSha256"] == driver.BEFORE and doc["priorReasons"] == driver.REASONS
            and doc["bindingsSha256"] == driver.BINDINGS and doc["viewsSha256"] == driver.VIEWS,
            (driver.__name__, "changed evidence"))


def check_survey(table, doc):
    base, _ = direct.baseline()
    inputs, kept, new = [], [], []
    resolved, retained, by_call, basic = Counter(), Counter(), Counter(), Counter()
    for schema, ctx, items in direct.batches(table):
        for call, arg, sql in items:
            ident = key(ctx, sql)
            index = len(inputs)
            inputs.append((ident, schema, call, arg, sql))
            state = direct.state(schema, call, arg, sql)
            if direct.is_retained(index):
                kept.append(ident)
                retained[state] += 1
                if direct.old_basic(index, call, arg, sql):
                    basic[state] += 1
            else:
                new.append(ident)
                resolved[state] += 1
                by_call[call] += 1
    require(doc["surveyDriverSha256"] == digest(Path(direct.survey.__file__))
            and doc["correlatedDriverSha256"] == digest(Path(previous.direct.__file__))
            and doc["baselineSha256"] == direct.BASE_SHA and fingerprint(inputs) == direct.SOURCES
            and doc["resolvedContextsSha256"] == fingerprint(sorted(new)) == direct.PENDING_IDS
            and doc["retainedContextsSha256"] == fingerprint(sorted(kept)) == direct.RETAINED_IDS
            and doc["retainedReportsSha256"] == direct.RETAINED_REPORTS
            and doc["resolvedByCall"] == by_call == base["deferredByCall"]
            and doc["nativeStates"] == resolved + retained == direct.STATES and doc["retainedStates"] == retained
            and len(new) == 566 and len(kept) == 4810 and resolved == direct.RESOLVED and retained == direct.RETAINED,
            "changed survey, retained decisions or unsupported groups")
    # The 54 earlier generic errors now identify their bindings. They
    # remain in the retained cohort and never increase the resolved count.
    require(doc["enrichedStates"] == basic == {"42804": 50, "42883": 4}
            and doc["enriched"] == sum(basic.values())
            and doc["assuranceChecks"] == 4 * (len(new) + doc["enriched"])
            and doc["viewChecks"] == 2 * (len(new) + sum(basic.values())) == 1240
            and doc["argumentViewChecks"] == 2 * (resolved["42883"] + basic["42883"]) == 226
            and doc["rowChecks"] == 2 * resolved["00000"] == 172,
            "changed supplemental binding, executable or native checks")
    return [(row[0], row[-1]) for row in inputs], resolved, retained


def check_notation(table, doc, controls, binary):
    inputs, forms = [], {}
    resolved, retained = Counter(), Counter()
    for schema, ctx, items in notation.batches(table):
        for attr, label, sql in items:
            inputs.append((key(ctx, sql), schema, attr, label, sql))
            state = notation.state(schema, label)
            (retained if notation.is_retained(label) else resolved)[state] += 1
            forms.setdefault(label, Counter())["valid" if state == "00000" else "invalid"] += 1
    ids = {key(ctx, sql) for ctx, sql in previous.scopes.control_inventory(table)}
    require({row[0] for row in inputs} == ids and len(ids) == controls["contexts"] == 48
            and controls["accepted"] == retained["00000"] == 6 and controls["deferred"] == resolved["00000"] == 42
            and controls["reportsSha256"] == notation.BEFORE and doc["baselineSha256"] == notation.BASE_SHA
            and doc["scopeDriverSha256"] == digest(Path(previous.scopes.__file__))
            and doc["listDriverSha256"] == digest(Path(previous.scopes.lists.__file__))
            and doc["retainedReportsSha256"] == notation.RETAINED and doc["byForm"] == forms
            and fingerprint(inputs) == notation.SOURCES and doc["retainedStates"] == retained
            and doc["nativeStates"] == controls["nativeStates"] == notation.STATES == resolved + retained
            and doc["viewChecks"] == doc["rowChecks"] == 96 and doc["assuranceChecks"] == 192
            and doc["supplementalNative"] == dict(explicitCalls=30, explicitCallsSha256=notation.EQUIVALENTS,
                                                  precedenceChecks=8, precedenceSha256=notation.PRECEDENCE),
            "changed prior notation controls or precedence probes")
    items = list(notation.collation_inventory(table))
    collations = {key(ctx, sql) for ctx, sql in items}
    digest_static = "7b198aa4345a2d387dcb00b442818b36437c07386109bcf03546391c6b5f7203"
    require(len(items) == len(collations) == 5 and collations.isdisjoint(ids)
            and fingerprint(sorted(collations)) == notation.COLLATIONS
            and doc["collationControls"] == dict(contexts=5, contextsSha256=notation.COLLATIONS,
                                                 reportsSha256=digest_static, typedChecks=10, nativeChecks=10,
                                                 viewChecks=10, rowChecks=10, assuranceChecks=20),
            "changed collation controls")
    if binary:
        with TemporaryDirectory() as tmp:
            rows = direct.calls.replay(binary, Path(tmp) / "collations.json", items[0][0],
                                       [sql for _, sql in items])
            require(fingerprint([row["static"] for row in rows]) == digest_static, "changed collation reports")
    return [(row[0], row[-1]) for row in inputs], resolved, retained


def check_bodies(table, doc):
    batches = list(bodies.inventory(table))
    prior = bodies.previous
    require(doc["directDriverSha256"] == digest(Path(previous.direct.__file__))
            and doc["scopeDriverSha256"] == digest(Path(previous.scopes.__file__))
            and doc["correlatedBodyDriverSha256"] == digest(Path(prior.__file__))
            and doc["listBodyDriverSha256"] == digest(Path(prior.lists.__file__))
            and doc["bodyDriverSha256"] == digest(Path(prior.lists.joined.bodies.__file__))
            and doc["stockBodyDriverSha256"] == digest(Path(prior.lists.joined.bodies.stock.__file__))
            and doc["groupingBodyDriverSha256"] == digest(Path(prior.grouped.__file__))
            and fingerprint(batches) == bodies.SOURCES, "changed routine drivers or inventory")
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
    require(len(rows) == 432 and states == bodies.STATES and len(stages) == 36
            and doc["stages"] == stages and doc["nativeStages"] == native
            and doc["descriptorChecks"] == doc["viewChecks"] == 48 and doc["assuranceChecks"] == 1728
            and doc["conflictingAstGroups"] == 0, "changed registration, first use or inline execution")
    return rows, states, Counter()


def replay_reports(binary, table, driver):
    """Recompute source reports, both body spellings and the count of enriched diagnostics."""
    reports, kept = [], []
    enriched = Counter()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "registry.json"
        if driver is bodies:
            for ctx, items in bodies.inventory(table):
                for pair in bodies.previous.lists.replay(binary, path, ctx, items):
                    for row in pair:
                        contract = bodies.previous.body_contract(row["static"])
                        if contract["status"] == "valid":
                            checked = dict(contract, status="checked", assurance="executable",
                                           typePrecision="family", evidence="checker-acceptance")
                        else:
                            require(contract["status"] == "invalid", row["source"])
                            checked = dict(contract, status="rejected", assurance="executable")
                        if "creationAssurance" in contract:
                            checked["creationAssurance"] = dict(contract["creationAssurance"], assurance="executable")
                        reports.append((row["static"], contract, checked))
        else:
            for schema, ctx, items in driver.batches(table):
                for offset in range(0, len(items), 112):
                    chunk = items[offset:offset + 112]
                    rows = direct.calls.replay(binary, path, ctx, [sql for _, _, sql in chunk])
                    for (name, arg, sql), row in zip(chunk, rows, strict=True):
                        index = len(reports)
                        doc = row["static"]
                        require(doc["status"] in ("valid", "invalid"), (sql, doc))
                        reports.append(doc)
                        if driver is direct and direct.is_retained(index):
                            basic = direct.old_basic(index, name, arg, sql)
                            if basic and basic != doc:
                                enriched[direct.state(schema, name, arg, sql)] += 1
                            kept.append(basic or doc)
                        elif driver is notation and notation.is_retained(arg):
                            kept.append(doc)
    if driver is not bodies:
        expected = direct.RETAINED_REPORTS if driver is direct else notation.RETAINED
        require(fingerprint(kept) == expected, (driver.__name__, "changed retained evidence"))
    return fingerprint(reports), enriched


def inventory_and_counts(folder, binary=None):
    require(digest(BASE) == BASE_SHA and digest(direct.BASE) == direct.BASE_SHA
            and digest(notation.BASE) == notation.BASE_SHA and digest(direct.calls.BASE) == direct.calls.BASE_SHA,
            "changed correlated or table baseline")
    old, old_sql, summary = previous.inventory_and_counts(BASE.parent)
    require(summary == read(BASE.parent, "population") and len(old) == 191487 and len(old_sql) == 92198,
            "changed predecessor totals")
    base, _ = direct.baseline()
    archived = json.loads(notation.BASE.read_bytes())
    controls = summary["separateNotationControls"]
    require(archived["notationControls"] == controls and archived["binarySha256"] == base["binarySha256"]
            and archived["postgresSha256"] == base["postgresSha256"], "mixed notation and survey baselines")
    current = read(folder, DRIVERS[0][0])["binarySha256"]
    require(current != direct.PRIOR == base["binarySha256"] and re.fullmatch("[0-9a-f]{64}", current)
            and (not binary or digest(binary) == current), "wrong parser for correlated call replay")
    table, = read(direct.calls.BASE.parent, "visible-system-row-calls")["context"]["tables"]
    labels = {key(ctx, sql) for ctx, sql in previous.direct.control_inventory(table)}
    seen, texts, groups, hashes = set(), set(), {}, []
    resolved, retained = Counter(), Counter()
    for name, driver in DRIVERS:
        doc = read(folder, name)
        check_driver(driver, doc, base["postgresSha256"], current)
        if driver is direct:
            rows, new, same = check_survey(table, doc)
        elif driver is notation:
            rows, new, same = check_notation(table, doc, controls, binary)
        else:
            rows, new, same = check_bodies(table, doc)
        ids = {ident for ident, _ in rows}
        sources = {sql for _, sql in rows}
        size = len(ids)
        require(size == len(rows) == doc["contexts"] == sum(new.values()) + sum(same.values())
                and len(sources) == doc["distinctSources"] and fingerprint(sorted(ids)) == driver.CONTEXTS
                and ids.isdisjoint(old) and ids.isdisjoint(seen) and ids.isdisjoint(labels)
                and sources.isdisjoint(old_sql) and sources.isdisjoint(texts)
                and sum(driver.REASONS.values()) == sum(new.values()) and doc["resolvedStates"] == new
                and doc.get("retainedStates", {}) == same and doc["nativeChecks"] == doc["typedChecks"] == 2 * size
                and doc["deferred"] == 0 and doc["priorCanonicalStateDifferences"] == doc["canonicalStateDifferences"] == 0
                and re.fullmatch("[0-9a-f]{64}", doc["reportsSha256"]) and doc["reportsSha256"] != driver.BEFORE,
                (name, "duplicate contexts, inventory or check counts changed"))
        if binary:
            require(replay_reports(binary, table, driver) == (doc["reportsSha256"], doc.get("enrichedStates", {})),
                    (name, "changed live reports"))
        groups[name] = dict(contexts=size, contextsSha256=driver.CONTEXTS, distinctSources=len(sources),
                            resolvedStates=new, retainedStates=same)
        hashes.append(doc["reportsSha256"])
        seen.update(ids)
        texts.update(sources)
        resolved.update(new)
        retained.update(same)
    require(len(seen) == 5856 and fingerprint(sorted(seen)) == CONTEXTS and len(texts) == 3150
            and fingerprint(sorted(texts)) == SOURCES and sum(resolved.values()) == 1040
            and sum(retained.values()) == 4816, "changed correlated call population")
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
        priorCanonicalStateDifferences=0, canonicalStateDifferences=0, priorNotationControls=controls,
        **{k: v for k, v in summary.items() if k.startswith("separate") and k != "separateNotationControls"})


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
    print(result["contexts"], "correlated call contexts,", result["resolved"], "new,", result["retained"], "retained")
