#!/usr/bin/env python3
"""Recount correlated EXISTS coverage against the verified FROM-list inventory."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import check_visible_system_correlated_bodies_cli as bodies
import check_visible_system_correlated_cli as direct
import check_visible_system_correlated_scopes_cli as scopes
import check_visible_system_join_list_population as previous
from check_assurance_cli import ROOT
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key
from check_visible_system_argument_population import read

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-join-lists/population.json"
BASE_SHA = "5664425f4f2e6b73afd8c79792b4d3768ccc630620364cec9223ad080b38d3a7"
CONTEXTS = "36d1a6b8d062fd08f74f4ad7785fb6d109a1c12491482da09e5c8bb6be33fb34"
SOURCES = "204cf6cb769802b3aa6c1a803794ebe191b0b91b384843a1c52bc2db29bf88f8"
RETAINED = "825590069d758621a5aa5c1d5b76438d776ae56bdbe1e14bad161de991592b25"
DRIVERS = (("visible-system-correlated", direct), ("visible-system-correlated-scopes", scopes),
           ("visible-system-correlated-bodies", bodies))


def check_driver(driver, doc, pg, binary):
    require(doc["serverVersion"] == 160015 and doc["postgresSha256"] == pg and doc["binarySha256"] == binary
            and doc["priorBinarySha256"] == driver.PRIOR == direct.PRIOR
            and doc["driverSha256"] == digest(Path(driver.__file__))
            and doc["matrixDriverSha256"] == digest(Path(direct.matrix.__file__))
            and doc["joinDriverSha256"] == digest(Path(direct.joins.__file__)),
            (driver.__name__, "mixed parser, server or driver versions"))
    require(doc["contextsSha256"] == driver.CONTEXTS and doc["sourcesSha256"] == driver.SOURCES
            and doc["syntaxSha256"] == driver.SYNTAX and doc["nativeSha256"] == driver.NATIVE
            and doc["priorReportsSha256"] == driver.BEFORE and doc["priorReasons"] == driver.REASONS
            and doc["bindingsSha256"] == driver.BINDINGS and doc["viewsSha256"] == driver.VIEWS
            and doc["innerCallChecks"] == 24, (driver.__name__, "changed evidence"))


def check_direct(driver, table, doc):
    rows, inputs, kept = [], [], []
    resolved, retained, forms = Counter(), Counter(), {}
    for schema, ctx, items in driver.batches(table):
        for attr, label, sql in items:
            ident = key(ctx, sql)
            rows.append((ident, sql))
            inputs.append((ident, schema, attr, label, sql))
            state = driver.state(schema, label)
            if driver is direct and direct.is_retained(label):
                kept.append(ident)
                retained[state] += 1
            else:
                resolved[state] += 1
            forms.setdefault(label, Counter())["valid" if state == "00000" else "invalid"] += 1
    states = resolved + retained
    require(doc["listDriverSha256"] == digest(Path(direct.lists.__file__))
            and doc["sharedDriverSha256"] == digest(Path(direct.calls.__file__))
            and len(rows) == (408 if driver is direct else 1056)
            and fingerprint(inputs) == driver.SOURCES and doc["byForm"] == forms
            and doc["nativeStates"] == states == driver.STATES and doc["retainedStates"] == retained
            and doc["viewChecks"] == 2 * states["00000"],
            (driver.__name__, "changed SELECT inventory or observations"))
    if driver is direct:
        require(fingerprint(sorted(kept)) == RETAINED and retained == direct.RETAINED
                and doc["prefixesSha256"] == direct.PREFIXES and doc["rowChecks"] == 276
                and doc["qualifiedViewChecks"] == 108 and doc["prefixViewChecks"] == 18,
                "changed prior decisions or error-order probes")
    else:
        require(doc["qualifiedViewChecks"] == 2 * states["42883"] and
                doc["rowChecks"] == doc["viewChecks"] + doc["qualifiedViewChecks"] == 1632,
                "changed local and outer scope probes")
    return rows, resolved, retained


def check_bodies(table, doc):
    batches = list(bodies.inventory(table))
    require(doc["listBodyDriverSha256"] == digest(Path(bodies.lists.__file__))
            and doc["bodyDriverSha256"] == digest(Path(bodies.lists.joined.bodies.__file__))
            and doc["stockBodyDriverSha256"] == digest(Path(bodies.lists.joined.bodies.stock.__file__))
            and doc["groupingBodyDriverSha256"] == digest(Path(bodies.grouped.__file__))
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
    require(len(rows) == 1728 and states == bodies.STATES and len(stages) == 45
            and doc["stages"] == stages and doc["nativeStages"] == native
            and doc["descriptorChecks"] == 192 and doc["viewChecks"] == 120
            and doc["conflictingAstGroups"] == 0, "changed registration, first use or inline execution")
    return rows, states, Counter()


def replay_reports(binary, table, driver, *, controls=False):
    """Recompute each recorded static hash without a second round of CLI processes per tier."""
    reports = []
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "registry.json"
        if driver is not bodies:
            batches = driver.control_batches if controls else driver.batches
            for _, ctx, items in batches(table):
                rows = direct.calls.replay(binary, path, ctx, [sql for _, _, sql in items])
                if controls and driver is direct:
                    for (_, label, sql), row in zip(items, rows, strict=True):
                        column = "?column?" if label == "negative" else "exists"
                        native = ("42804", []) if label in ("stock", "cast") else ("00000", [(column, 16)])
                        reports.append((sql, row["canonical"], row["static"], native))
                else:
                    reports.extend(row["static"] for row in rows)
        else:
            for ctx, items in bodies.inventory(table):
                for pair in bodies.lists.replay(binary, path, ctx, items):
                    for row in pair:
                        contract = bodies.body_contract(row["static"])
                        if contract["status"] == "valid":
                            checked = dict(contract, status="checked", assurance="executable",
                                           typePrecision="family", evidence="checker-acceptance")
                        else:
                            require(contract["status"] == "invalid", row["source"])
                            checked = dict(contract, status="rejected", assurance="executable")
                        if "creationAssurance" in contract:
                            checked["creationAssurance"] = dict(contract["creationAssurance"], assurance="executable")
                        reports.append((row["static"], contract, checked))
    return fingerprint(reports)


def check_controls(driver, table, control, population, binary):
    ids = [key(ctx, sql) for ctx, sql in driver.control_inventory(table)]
    size = len(ids)
    require(size == len(set(ids)) == control["contexts"] and population.isdisjoint(ids)
            and fingerprint(sorted(ids)) == control["contextsSha256"]
            and control["typedChecks"] == control["nativeChecks"] == 2 * size
            and control["assuranceChecks"] == 4 * size and re.fullmatch("[0-9a-f]{64}", control["reportsSha256"]),
            (driver.__name__, "duplicate or changed control inventory"))
    if driver is direct:
        require(size == 24 and control["contextsSha256"] == direct.LABELS
                and control["nativeStates"] == {"00000": 12, "42804": 12},
                "changed implicit name or predicate controls")
    else:
        inputs = [(key(ctx, sql), schema, attr, label, sql)
                  for schema, ctx, items in scopes.control_batches(table) for attr, label, sql in items]
        require(size == 48 and ids == [row[0] for row in inputs]
                and control["contextsSha256"] == scopes.CONTROL_CONTEXTS
                and control["distinctSources"] == len({row[-1] for row in inputs}) == 48
                and control["sourcesSha256"] == fingerprint(inputs) == scopes.CONTROL_SOURCES
                and control["syntaxSha256"] == scopes.CONTROL_SYNTAX
                and control["nativeSha256"] == scopes.CONTROL_NATIVE
                and control["viewsSha256"] == scopes.CONTROL_VIEWS
                and control["priorReportsSha256"] == scopes.CONTROL_BEFORE
                and control["viewChecks"] == control["rowChecks"] == 96 and control["nativeStates"] == {"00000": 48}
                and control["accepted"] == 6 and control["deferred"] == 42,
                "changed field-notation controls")
    if binary:
        require(replay_reports(binary, table, driver, controls=True) == control["reportsSha256"],
                (driver.__name__, "changed control reports"))
    return set(ids)


def inventory_and_counts(folder, binary=None):
    require(digest(BASE) == BASE_SHA, "changed join-list baseline")
    old, old_sql, summary = previous.inventory_and_counts(BASE.parent)
    require(summary == read(BASE.parent, "population") and len(old) == 188295 and len(old_sql) == 90602,
            "changed predecessor totals")
    base = read(BASE.parent, "visible-system-join-lists")
    current = read(folder, DRIVERS[0][0])["binarySha256"]
    require(current != direct.PRIOR == base["binarySha256"] and re.fullmatch("[0-9a-f]{64}", current)
            and (not binary or digest(binary) == current), "wrong parser for correlated replay")
    table, = read(previous.lists.survey.joins.grouped.BASE.parent, "visible-system-row-calls")["context"]["tables"]
    seen, texts, groups, hashes = set(), set(), {}, []
    resolved, retained = Counter(), Counter()
    for name, driver in DRIVERS:
        doc = read(folder, name)
        check_driver(driver, doc, base["postgresSha256"], current)
        rows, new, same = check_bodies(table, doc) if driver is bodies else check_direct(driver, table, doc)
        ids = {ident for ident, _ in rows}
        sources = {sql for _, sql in rows}
        size = len(ids)
        require(size == len(rows) == doc["contexts"] == sum(new.values()) + sum(same.values())
                and len(sources) == doc["distinctSources"] == size // 2 and fingerprint(sorted(ids)) == driver.CONTEXTS
                and ids.isdisjoint(old | seen) and sources.isdisjoint(old_sql | texts)
                and sum(driver.REASONS.values()) == sum(new.values()) and doc["resolvedStates"] == new
                and doc.get("retainedStates", {}) == same and doc["nativeChecks"] == doc["typedChecks"] == 2 * size
                and doc["assuranceChecks"] == 4 * size and doc["deferred"] == 0
                and doc["priorCanonicalStateDifferences"] == doc["canonicalStateDifferences"] == 0
                and re.fullmatch("[0-9a-f]{64}", doc["reportsSha256"]) and doc["reportsSha256"] != driver.BEFORE,
                (name, "duplicate contexts, inventory or check counts changed"))
        if binary:
            require(replay_reports(binary, table, driver) == doc["reportsSha256"], (name, "changed live reports"))
        groups[name] = dict(contexts=size, contextsSha256=driver.CONTEXTS, distinctSources=len(sources),
                            resolvedStates=new, retainedStates=same)
        hashes.append(doc["reportsSha256"])
        seen.update(ids)
        texts.update(sources)
        resolved.update(new)
        retained.update(same)
    require(len(seen) == 3192 and fingerprint(sorted(seen)) == CONTEXTS and len(texts) == 1596
            and fingerprint(sorted(texts)) == SOURCES and sum(resolved.values()) == 3168
            and sum(retained.values()) == 24, "changed correlated population")
    labels = read(folder, DRIVERS[0][0])["labelControls"]
    separate = check_controls(direct, table, labels, old | seen, binary)
    notation = read(folder, DRIVERS[1][0])["notationControls"]
    check_controls(scopes, table, notation, old | seen | separate, binary)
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
        separateLabelControls=labels, separateNotationControls=notation,
        **{name: value for name, value in summary.items() if name.startswith("separate")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--binary", type=Path, help="recompute report hashes using this parser")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = inventory_and_counts(args.reports, args.binary)[2]
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "correlated contexts,", result["resolved"], "new,", result["retained"], "retained")
