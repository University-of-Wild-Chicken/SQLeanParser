#!/usr/bin/env python3
"""Reconstruct the composite lookup populations and check their transitions offline."""
import argparse
from collections import Counter
import json
from pathlib import Path

import audit_visible_composite_calls as calls
import audit_visible_composite_names as names
import audit_visible_composite_precedence as priority
import check_visible_nominal_bodies_cli as bodies
import check_visible_nominal_fields_cli as fields
import check_visible_row_coercions_cli as coercions
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_visible_scalar_catalog_cli import PATHS


def check(folder):
    def read(key):
        return json.loads((folder / (key + ".json")).read_bytes())

    original, inventory = names.projection_names()
    replay = read("composite-names")
    index, sources, programs = {}, set(), set()
    counts, transitions = Counter(), {}
    retained, gained = Counter(), Counter()

    def add(group, tables, definitions, sql, paths=PATHS.values()):
        sources.add(sql)
        key = fingerprint((sql, tables, sorted(definitions)))
        programs.add(key)
        for path in paths:
            effective = path if "pg_catalog" in path else ["pg_catalog", *path]
            context = fingerprint((key, effective))
            require(context not in index, (sql, path, "duplicate context", index.get(context), group))
            index[context] = group
            counts[group] += 1

    def verify(report, inputs, total):
        require(report["binarySha256"] == replay["binarySha256"] and report["serverVersion"] == 160015
                and report["postgresSha256"] == original["postgresSha256"]
                and report.get("priorBinarySha256", bodies.PRIOR) == bodies.PRIOR
                and report["contexts"] == total and report["sourcesSha256"] == fingerprint(inputs),
                ("changed population or executable", report.get("sourcesSha256")))
        require(report["nativeChecks"] == report["typedChecks"] == 2*total,
                "missing source or canonical checks")
        if "resolvedValid" in report:
            require(report["priorDeferred"] == report["resolvedValid"] + report["resolvedInvalid"]
                    and report["priorDeferred"] + report["retainedValid"] + report["retainedInvalid"] == total
                    and sum(report["states"].values()) == total
                    and report["states"]["00000"] == report["resolvedValid"] + report["retainedValid"],
                    "inconsistent transitions")

    def record(group, new, old, corrected=0):
        require(sum(new.values()) + sum(old.values()) + corrected == counts[group]
                and all(n >= 0 for n in [*new.values(), *old.values()]), (group, new, old, counts[group]))
        gained.update(new)
        retained.update(old)
        transitions[group] = dict(resolved=new, retained=old, corrected=corrected)

    sample = read("nominal-rows")
    cases = [list(names.inputs(n)) for n in inventory]
    for group in cases:
        for _, query, definitions in group:
            add("names", [original["table"]], definitions, query)
    verify(replay, cases, counts["names"])
    verify(sample, cases[:len(original["names"])], original["contexts"])
    require(not replay["sampleOnly"] and not replay["differences"] and not replay["deferred"]
            and replay["paths"] == PATHS and replay["namesSha256"] == fingerprint(inventory)
            and sample["names"] == original["names"] and sample["sourcesSha256"] == original["sourcesSha256"],
            "different names or unsupported field")
    shared = resolved_names = retained_names = 0
    for mode in PATHS:
        baseline = original["profiles"][mode]
        now = sample["profiles"][mode]
        new = replay["profiles"][mode]["sample"]
        require(new["priorReportsSha256"] == baseline["reportsSha256"] and not now["reasons"]
                and new["reportsSha256"] == now["reportsSha256"]
                and all(new[k] == baseline[k] == now[k] for k in ("syntaxSha256", "nativeSha256"))
                and now["outcomes"] == {variant + "/matched": len(original["names"]) for variant in names.KINDS},
                (mode, "original sample mismatch"))
        shared += sum(baseline["reasons"].values())
        profile = replay["profiles"][mode]
        outcomes = Counter()
        for label, number in profile["transitions"].items():
            variant, outcome = label.split("/")
            require(outcome in ("whole_row_function", "function_signature", "retained")
                    and number > 0, (mode, label))
            outcomes[variant] += number
            if outcome == "retained":
                retained_names += number
            else:
                resolved_names += number
        require(outcomes == dict.fromkeys(names.KINDS, len(inventory)), (mode, "incomplete name sweep"))
    require(replay["priorDeferred"] == resolved_names and replay["preserved"] == retained_names,
            "changed name totals")
    record("names", {"00000": resolved_names}, {"00000": retained_names})

    lookup = read("visible-nominal-fields")
    ddl, tables, items = fields.cases()
    for sql in items.values():
        add("fields", tables, ddl, sql)
    verify(lookup, (ddl, tables, items), counts["fields"])
    require(lookup["tables"] == tables and lookup["registryDefinitions"] == ddl and not lookup["deferred"]
            and lookup["priorDeferred"] == counts["fields"], "field coverage changed")
    record("fields", lookup["states"], {})

    precedence = read("composite-precedence")
    selections = list(priority.programs())
    for _, sql, ddl in selections:
        add("precedence", [priority.TABLE], ddl, sql, priority.PATHS)
    verify(precedence, [priority.TABLE, selections], counts["precedence"])
    states = Counter()
    for path, profile in zip(priority.PATHS, precedence["profiles"], strict=True):
        effective = path if "pg_catalog" in path else ["pg_catalog", *path]
        require(profile["effectivePath"] == effective and not profile["examples"]
                and sum(profile["nativeStates"].values()) == len(selections)
                and profile["outcomes"] == {"resolved/" + k: n for k, n in profile["nativeStates"].items()},
                (path, "unresolved precedence"))
        states.update(profile["nativeStates"])
    record("precedence", states, {})

    small, large = read("visible-nominal-bodies"), read("nominal-all")
    focus, complete = list(bodies.programs(False)), list(bodies.programs(True))
    verify(small, focus, len(focus)*len(PATHS))
    verify(large, complete, len(complete)*len(PATHS))
    require(not small["allNames"] and large["allNames"] and not large["deferred"] and not small["deferred"]
            and small["sourcesSha256"] == large["sharedProgramsSha256"]
            and small["contexts"] == large["sharedContexts"]
            and set(map(fingerprint, focus)) <= set(map(fingerprint, complete)), "body sample overlap")
    stages, reasons = Counter(), Counter()
    for name, variant, kind, sql, table_list, defs in complete:
        add("bodies", table_list, defs, sql)
        reason = bodies.reason(name, variant)
        if reason:
            stages[kind] += len(PATHS)
            reasons[reason] += len(PATHS)
    new, old = Counter(), Counter()
    for profile in large["profiles"].values():
        for key, n in profile["transitions"].items():
            source, state = key.split("/")
            (old if source == "retained" else new)[state] += n
    require(new + old == large["states"] and new.total() == stages.total() == large["priorDeferred"]
            and reasons == large["priorReasons"] and new["00000"] == large["resolvedValid"]
            and old["00000"] == large["retainedValid"],
            "body transitions differ")
    record("bodies", new, old)

    identity = read("visible-row-coercions")
    rows = read("type-names")
    tests = list(coercions.contexts(names=rows))
    for mode, _, schema, items in tests:
        spec = schema["routineRegistry"]
        require(PATHS[mode] == spec["searchPath"], "coercion search path")
        for sql in items.values():
            add("coercions", schema["tables"], spec["definitions"], sql, [spec["searchPath"]])
    verify(identity, tests, counts["coercions"])
    require(len(set(rows)) == len(rows) == identity["typeNames"] and not identity["priorDeferred"]
            and identity["priorInvalid"] == identity["correctedInvalid"] + identity["retainedInvalid"]
            and identity["checkedOnlyCorrections"] == len(coercions.SOURCES)*len(PATHS)
            and not identity["deferred"] and identity["sourcesSha256"] == coercions.PROGRAMS,
            "record controls changed")
    record("coercions", {}, {"00000": identity["retainedValid"], "42703": identity["retainedInvalid"]},
           identity["correctedInvalid"])

    # A distinct input surface supplies the row as an explicit argument.
    # Keep these cases out of the field-notation totals.
    other = read("composite-calls")
    other_inputs = {form: [list(calls.programs(n, form)) for n in original["names"]] for form in calls.FORMS}
    verify(other, other_inputs, sum(len(g) for bucket in other_inputs.values() for g in bucket)*len(PATHS))
    require(other["outcomes"] == {"deferred": other["contexts"]}, "explicit calls changed")
    require(all(sql not in sources for bucket in other_inputs.values() for group in bucket for _, sql, _ in group),
            "unexpected overlap with explicit calls")
    return dict(contexts=len(index), programs=len(programs), distinctSources=len(sources), contextsByGroup=counts,
                inputsSha256=fingerprint(sorted(index)), resolved=gained.total(), resolvedStates=gained,
                retained=retained.total(), retainedStates=retained, correctedInvalid=identity["correctedInvalid"],
                checkedOnlyCorrections=identity["checkedOnlyCorrections"], groups=transitions, bodyStages=stages,
                includedSamples=dict(fieldContexts=sample["contexts"], fieldResolved=shared, bodyContexts=small["contexts"]),
                separateExplicitCalls=other["outcomes"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = check(args.reports)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    else:
        require(json.loads((args.reports / "population.json").read_bytes()) == result, "changed context inventory")
    print(result["contexts"], "contexts,", result["resolved"], "new decisions,", result["correctedInvalid"], "corrected")
