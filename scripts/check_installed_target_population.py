#!/usr/bin/env python3
"""Reconcile standalone target, VALUES, EXPLAIN and original PostgreSQL callers.

Identity is the supplied catalog plus the exact query. A second source location,
a canonical reprint or an additional assurance tier is not another decision.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_installed_call_targets_cli as targets
import check_installed_queries_cli as installed
import check_installed_query_population as previous
import check_installed_source_calls as sources
import check_installed_unqualified_cli as bare
import check_registered_caller_population as earlier
import check_registered_explain_cli as plans
import check_registered_values_cli as values
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


DRIVERS = {
    "callTargets": (targets, "installed-call-targets"),
    "values": (values, "registered-values"),
    "plans": (plans, "registered-explain"),
    "sourceCalls": (sources, "installed-source-calls"),
    "unqualified": (bare, "installed-unqualified"),
}
CONTEXTS = "3a521e1c5d1f87285228024b6cc29f36451baf73a78f9c7f4fdea67517930af9"
CUMULATIVE = "b400c5729f0ec032a09b5b5ed75cb2dfa216326c44ff219f05dfdbbe12a6bd52"
OBSERVATIONS = "953ab84a7c520da3937e3266a141927bc6862ecd111650216d97b4c7ae87bb7a"


def pairs(cases):
    return [(installed.schema(c["installed"]), c["caller"]) for c in cases]


def programs(binary):
    qualified = pairs(targets.programs(binary))
    derived = pairs(values.programs(binary))
    unqualified = bare.programs(binary)
    require(unqualified == [(s, q.replace("public.", "", 1)) for s, q in qualified + derived],
            "unpaired search path queries")
    return dict(callTargets=qualified, values=derived, plans=plans.programs(binary),
                sourceCalls=sources.programs(binary), unqualified=unqualified)


def repeated(groups, doc):
    locations = doc["locations"]
    keys = [fingerprint(pair) for pair in groups["sourceCalls"]]
    decisions = doc["decisions"]
    require(fingerprint(locations) == sources.LOCATIONS and [r["contextSha256"] for r in locations] == keys
            and set(keys) == decisions.keys() and doc["occurrences"] == len(keys), "changed caller locations")
    repeated_keys = [k for k, n in Counter(keys).items() for _ in range(n - 1)]
    require(len(repeated_keys) == 2 and all(decisions[k]["change"] == "retainedValid" for k in repeated_keys),
            "changed repeated source calls")
    # Only the generated examples recur in the search-path driver. Check the
    # predecessor classification there too, before subtracting any successes.
    generated = {r["contextSha256"] for r in locations if r["callerLine"] is None}
    unqualified = {fingerprint(pair): i for i, pair in enumerate(groups["unqualified"])}
    overlap = decisions.keys() & unqualified.keys()
    retained = {i for start, end in bare.PREVIOUS for i in range(start, end)}
    require(len(overlap) == 29 and overlap == generated and
            all(unqualified[k] not in retained and decisions[k]["change"] == "resolvedValid"
                and decisions[k]["sqlstate"] == "00000" for k in overlap), "different generated overlap")
    return len(overlap)


def validate(binary, pg, prior, reports, groups):
    require(prior["binarySha256"] == binary and prior["postgresSha256"] == pg
            and prior["serverVersion"] == 160015 and prior["driverSha256"] == digest(Path(previous.__file__)),
            "different previous replay")
    counts = earlier.distinct(groups)
    require(counts["contextsSha256"] == CONTEXTS and counts["distinctSources"] == 2987,
            "different standalone target population")
    states, changes, hazards = Counter(), Counter(), Counter()
    metrics = {}
    for key, (driver, name) in DRIVERS.items():
        doc = reports[key]
        row = counts["groups"][key]
        require(doc["binarySha256"] == binary and doc["postgresSha256"] == pg and doc["serverVersion"] == 160015
                and doc["driverSha256"] == digest(Path(driver.__file__)) and
                doc.get("predecessorSha256", doc.get("priorBinarySha256")) == targets.PRIOR,
                ("different executables or driver", name))
        require(doc["nativeSha256"] == driver.NATIVE and doc["inputsSha256"] == driver.INPUTS and
                all(row[k] == doc[k] for k in ("contexts", "contextsSha256", "distinctSources")) and
                row["occurrences"] == doc.get("occurrences", doc["contexts"]) and
                doc["installations"] == len({fingerprint(s) for s, _ in groups[key]}),
                ("different registry or query inputs", name))
        # Pin observations and classifications independently of local binaries.
        metrics[key] = {k: v for k, v in doc.items() if k not in ("binarySha256", "postgresSha256", "driverSha256")}
        current = doc.get("staticStates", doc["sqlstates"])
        if key == "plans":
            valid = doc["resolvedStates"]["00000"]
            delta = dict(resolvedValid=valid, resolvedInvalid=doc["resolved"] - valid,
                         retainedInvalid=doc["retained"], corrected=doc["corrected"])
        else:
            delta = doc["counts"]
        require(sum(current.values()) == sum(delta.values()) == row["contexts"]
                and current["00000"] == delta["resolvedValid"] + delta.get("retainedValid", 0)
                and not delta.get("unsupported"), ("incomplete static decisions", name))
        states.update(current)
        hazards.update(doc.get("staticallyValidWithExecutionError", {}))
        changes.update(delta)
    require(fingerprint(metrics) == OBSERVATIONS, ("changed observations", fingerprint(metrics)))
    overlap = repeated(groups, reports["sourceCalls"])
    states["00000"] -= overlap
    changes["resolvedValid"] -= overlap
    changes.pop("unsupported", None)
    total = counts["contexts"]
    require(total == sum(states.values()) == sum(changes.values()) == 3814 and
            changes == dict(resolvedValid=1588, resolvedInvalid=772, corrected=14,
                            retainedValid=711, retainedInvalid=729) and hazards == {"22000": 6, "22003": 18},
            ("incorrect standalone totals", changes, hazards))
    fresh = changes["resolvedValid"] + changes["resolvedInvalid"]
    retained = changes["retainedValid"] + changes["retainedInvalid"]
    return dict(counts, binarySha256=binary, postgresSha256=pg, serverVersion=160015,
                driverSha256=digest(Path(__file__)), priorBinarySha256=targets.PRIOR,
                valid=states["00000"], invalid=total - states["00000"], contractStates=states,
                staticallyValidWithExecutionError=hazards, changes=changes, retained=retained,
                newDecisions=fresh, corrected=changes["corrected"], observationsSha256=OBSERVATIONS,
                reportsSha256={"installed-query-population": fingerprint(prior),
                               **{name: fingerprint(reports[k]) for k, (_, name) in DRIVERS.items()}})


def combine(prior, current, groups):
    inventory = earlier.distinct(groups)
    # The same four SQL texts are run against different definitions in
    # the previous inventory. They contribute new contexts but no new text.
    previous_sql = {q for k, rows in groups.items() if k not in DRIVERS for _, q in rows}
    current_sql = {q for k in DRIVERS for _, q in groups[k]}
    shared = previous_sql & current_sql
    require(shared == {"SELECT public.anyctest()", "SELECT public.anyctest(1)",
                       "SELECT public.anyctest(NULL)", "SELECT public.least_accum(1)"}
            and len(previous_sql) == prior["distinctSources"] and len(current_sql) == current["distinctSources"]
            and inventory["distinctSources"] == len(previous_sql | current_sql), "changed shared SQL texts")
    require(inventory["contextsSha256"] == CUMULATIVE and
            inventory["contexts"] == current["contexts"] + prior["contexts"],
            "unexpected overlap with earlier query and registry pairs")
    states = Counter(prior["contractStates"]) + Counter(current["contractStates"])
    require(sum(states.values()) == inventory["contexts"] == 23221, "incomplete cumulative inventory")
    return dict(contexts=inventory["contexts"], distinctSources=inventory["distinctSources"],
                sharedSources=sorted(shared),
                contextsSha256=CUMULATIVE, valid=states["00000"], invalid=inventory["contexts"] - states["00000"],
                contractStates=states, newDecisions=prior["newDecisions"] + current["newDecisions"],
                retained=prior["retained"] + current["retained"], corrected=current["corrected"])


def run(args, tmp):
    def load(name):
        return json.loads((args.reports / (name + ".json")).read_bytes())

    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    old, inputs = earlier.programs(args.binary, tmp)
    registered = load("registered-caller-population")
    docs = {key: load(name) for key, (_, name) in earlier.DRIVERS.items()}
    require(registered == earlier.validate(binary, pg, docs, earlier.distinct(old), inputs),
            "stale registered caller report")
    cases = installed.matrix.programs(args.binary)
    prior = load("installed-query-population")
    checked = previous.validate(binary, pg, registered, load("installed-queries"), old, cases)
    require(prior == dict(checked, controls=dict(deferred=9, stockRejections=2), unqualifiedExamples=5),
            "stale installed query report")
    groups = programs(args.binary)
    reports = {key: load(name) for key, (_, name) in DRIVERS.items()}
    result = validate(binary, pg, prior, reports, groups)
    result["cumulative"] = combine(prior, result, dict(old, installed=pairs(cases), **groups))
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == pg, "executables changed")
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--reports", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args, Path(folder) / "input.json")
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Standalone targets", result["contexts"], "new decisions", result["newDecisions"],
          "corrected", result["corrected"], "cumulative", result["cumulative"]["contexts"])
