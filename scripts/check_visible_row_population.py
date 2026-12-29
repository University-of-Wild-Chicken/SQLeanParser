#!/usr/bin/env python3
"""Reconstruct the measured whole-row inputs and check overlap and transitions offline."""
import argparse
from collections import Counter
import json
from pathlib import Path

import audit_visible_row_projections as projections
import check_visible_row_bodies_cli as bodies
import check_visible_row_fields_cli as fields
import check_visible_row_results_cli as results
import check_visible_table_expressions_cli as tables
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PATHS
from generate_postgresql_row_stock import inventory


def check(folder):
    def read(name):
        return json.loads((folder / (name + ".json")).read_bytes())

    _, names, choices = inventory()
    prior = json.loads(bodies.BASELINE.read_bytes())
    notation = read("row-notation")
    require(digest(bodies.BASELINE) == bodies.BASELINE_SHA and prior["rowLookup"] == notation["rowLookup"]
            and notation["rowLookup"]["candidates"] == choices,
            "stock whole-row candidate list changed")
    require(PATHS == fields.PATHS == bodies.PATHS == results.PATHS == projections.PATHS,
            "different path inventories")
    seen, sources, counts, gained = {}, set(), Counter(), {}
    retained, stages = Counter(), Counter()

    def add(group, registry, catalog, programs):
        for sql in programs:
            key = fingerprint([sql, sorted(registry), catalog])
            require(key not in seen, ("repeated context", sql, group, seen.get(key)))
            seen[key] = group
            sources.add(sql)
            counts[group] += len(PATHS)

    def verify(data, inputs, programs):
        require(data["binarySha256"] == notation["binarySha256"] and data["serverVersion"] == 160015
                and data["postgresSha256"] == notation["postgresSha256"] and data["programs"] == programs
                and data["contexts"] == len(PATHS) * programs and data["sourcesSha256"] == fingerprint(inputs),
                ("population or executable mismatch", data["sourcesSha256"]))
        if data is not notation and "rowNotation" not in data:
            require(data["priorBinarySha256"] == prior["binarySha256"], "prior executable changed")
        if "resolvedValid" in data:
            require(data["resolvedValid"] + data["resolvedInvalid"] == data["priorDeferred"]
                    and not data.get("deferred"), "incomplete transition counts")
            require(data["priorDeferred"] + data.get("retainedValid", 0)
                    + data.get("retainedInvalid", 0) == data["contexts"], "incomplete control counts")

    ddl, table, examples = tables.cases()
    require(ddl == prior["registryDefinitions"] == notation["registryDefinitions"]
            and table == prior["table"] == notation["table"], "changed table or application registry")
    queries = [bodies.query(name) for name in names]
    verify(notation, queries, len(names))
    require(notation["sourcesSha256"] == prior["sourcesSha256"] and notation["profiles"].keys() == PATHS.keys(),
            "original row cases changed")
    gained["notation"] = Counter()
    for mode, profile in notation["profiles"].items():
        before = prior["profiles"][mode]
        states = profile["nativeStates"]
        require(before["statuses"] == {"unsupported": len(names)} and not profile["differences"]
                and states == before["nativeStates"]
                and profile["statuses"] == {"valid": states["00000"], "invalid": len(names) - states["00000"]}
                and all(profile[k] == before[k] for k in ("effectivePath", "nativeSha256", "syntaxSha256")),
                ("unexpected transition", mode))
        gained["notation"].update(profile["nativeStates"])
    add("notation", ddl, [table], queries)

    extended = read("row-projections")
    indices = {}
    observed = Counter()
    for key, (source, lower) in projections.PROJECTIONS.items():
        p = extended["projections"][key]
        sql = [projections.query(n, source, lower) for n in names + projections.SYSTEM]
        registry, catalog = (ddl, []) if source == projections.VALUES else ([], [table])
        require(p["registryDefinitions"] == registry and p["tables"] == catalog
                and p["profiles"].keys() == PATHS.keys() and p["sourcesSha256"] == fingerprint(sql), key)
        for mode, profile in p["profiles"].items():
            require(profile["searchPath"] == PATHS[mode] and sum(profile["priorDeferrals"].values()) == len(sql)
                    and sum(profile["nativeStates"].values()) == len(sql), (key, mode))
            observed.update(profile["nativeStates"])
        indices[key] = p["sourcesSha256"]
        add("projections", registry, catalog, sql)
    verify(extended, indices, counts["projections"] // len(PATHS))
    require(extended["priorDeferred"] == extended["contexts"] and observed == extended["states"]
            and not extended["differences"], "unresolved projection cases")
    gained["projections"] = Counter(extended["states"])

    base = read("visible-table-expressions")
    verify(base, [ddl, table, examples], len(examples))
    old = json.loads(tables.TABLE_REPORT.read_bytes())
    change = base["rowNotation"]
    require(change["priorReportSha256"] == digest(tables.TABLE_REPORT)
            and change["priorReportsSha256"] == old["reportsSha256"] and change["priorDeferred"] == old["deferred"]
            and change["priorBinarySha256"] == prior["binarySha256"], "table checkpoint changed")
    gained["table"] = Counter(old["deferredNativeStates"])
    require(Counter(old["resolvedStates"]) + gained["table"] == base["resolvedStates"]
            and change["retained"] == sum(old["resolvedStates"].values()), "table decisions changed")
    retained.update(old["resolvedStates"])
    add("table", ddl, [table], examples.values())

    matrix = read("visible-row-fields")
    registry, relation, items = fields.cases()
    verify(matrix, [registry, relation, items], len(items))
    gained["fields"] = Counter()
    for profile in matrix["profiles"].values():
        for transition, count in profile["transitions"].items():
            origin, state = transition.split("/")
            require(origin in ("resolved", "retained"), transition)
            (gained["fields"] if origin == "resolved" else retained)[state] += count
    add("fields", registry, [relation], items.values())

    direct = read("visible-row-results")
    groups = results.programs()
    verify(direct, [table, groups, PATHS], sum(map(len, groups.values())))
    require(direct["table"] == table and direct["definitions"] == [] and direct["searchPaths"] == PATHS,
            "direct result registry changed")
    for label, items in groups.items():
        add("results", [], [table] if label == "table" else [], items.values())
    gained["results"] = Counter(direct["resolvedStates"])
    retained["00000"] += direct["retainedValid"]

    # A quoted SQL function or an atomic definition can occur in both
    # reports. Count a common program only once, in its own body stage.
    gained["bodies"] = Counter()
    common, programs = None, set()
    shared = None
    for full, label in ((False, "visible-row-bodies"), (True, "row-all-sql")):
        doc = read(label)
        queries, cases = bodies.cases(names, choices, full)
        verify(doc, [ddl, table, queries, cases], len(cases))
        require(doc["priorDeferred"] == doc["contexts"] and doc["allSql"] == full
                and sum(doc["states"].values()) == doc["contexts"]
                and sum(doc["sharedStates"].values()) == doc["sharedContexts"]
                and Counter(doc["states"]) >= Counter(doc["sharedStates"]), label)
        both = (doc["sharedContexts"], doc["sharedProgramsSha256"], doc["sharedStates"])
        if shared is not None:
            common = programs.intersection(cases)
            require(shared == both and both[:2] == (len(common) * len(PATHS), fingerprint(sorted(common))),
                    "incorrect overlap")
        shared = both
        programs.update(cases)
        gained["bodies"].update(doc["states"])
    gained["bodies"].subtract(shared[2])
    stages.update(kind for _, kind, _ in programs)
    add("bodies", ddl, [table], (sql for _, _, sql in sorted(programs)))

    decisions = Counter()
    for group, states in gained.items():
        require(all(n >= 0 for n in states.values()) and states.total() <= counts[group], group)
        decisions.update(states)
    require(decisions.total() + retained.total() == len(PATHS) * len(seen), "context totals differ")
    return dict(programs=len(seen), distinctSources=len(sources), contexts=len(seen) * len(PATHS),
                contextsByGroup=counts, paths=PATHS, resolved=decisions.total(), resolvedStates=decisions,
                resolvedByGroup=gained, retained=retained.total(), retainedStates=retained,
                sharedBodyContexts=len(common) * len(PATHS), bodyContexts={k: len(PATHS) * v for k, v in stages.items()},
                inputsSha256=fingerprint(sorted(seen)), separateControls=direct["missingRegistry"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, help="Write an inventory instead of checking the saved one")
    args = parser.parse_args()
    summary = check(args.reports)
    if args.report_json:
        args.report_json.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    else:
        require(summary == json.loads((args.reports / "population.json").read_bytes()), "population changed")
    print(summary["contexts"], "distinct contexts,", summary["resolved"], "new decisions")
