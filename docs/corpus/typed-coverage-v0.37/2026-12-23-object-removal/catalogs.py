#!/usr/bin/env python3
"""Compare the same SQL under four catalogs, recording conditional and concrete results separately."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "scripts"))
from audit_supplied_statements import ACCEPTED, COMMIT, compare, digest, population, replay, require, sha
from check_closed_type_drop_cli import ARRAY_NAME, GUARDED, UNOBSERVED
from check_object_removal_effects_cli import sources
from check_plpgsql_fresh_registration_cli import ENV
from check_select_requirements_cli import COMBINED, REGISTRY

PROFILES = dict(routines=REGISTRY, types=dict(tables=[], typeCatalog=COMBINED["typeCatalog"]),
                both=COMBINED, namespacesAndRoutines=ENV)


def partition(keys, data, rows, empty):
    pending = []
    families = defaultdict(Counter)
    patterns = Counter()
    decisions = Counter()
    conflicts = []
    for k in sorted(keys):
        states = [data[name][k][0] for name in PROFILES]
        patterns[" ".join(states)] += 1
        answers = set(states) - {"unsupported"}
        if not answers:
            pending.append(k)
            families[rows[k]["nativeNodeOrState"]][empty[k][1]] += 1
        elif len(answers) == 1:
            decisions.update(answers)
        else:
            conflicts.append({"sqlSha256": k, "states": states})
    return dict(inputs=len(keys), inputsSha256=sha("".join(sorted(keys))), patternOrder=list(PROFILES),
                patterns=patterns, decisionsInOneOrMore=decisions, differentDecisions=conflicts,
                deferredInAll=len(pending), deferredInAllSha256=sha("".join(pending)),
                deferredInAllByNodeAndOriginalDiagnostic=families)


def describe(values):
    ordered = [values[k] for k in sorted(values)]
    return dict(counts=Counter(x[0] for x in ordered),
                decisionsSha256=sha(json.dumps(ordered, sort_keys=True, separators=(",", ":"))))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--prior", type=Path, required=True)
    parser.add_argument("--vendored-report", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=2, choices=(1, 2, 3))
    args = parser.parse_args()
    checkpoint = json.loads((HERE / "supplied-statements.json").read_bytes())
    earlier = json.loads((HERE.parent / "2026-12-23-destinations" / "catalogs.json").read_bytes())
    rows = population(args.vendored_report)
    binaries = dict(prior=args.prior, current=args.binary)
    require(json.loads(args.vendored_report.read_bytes())["sha256"]["binary"] == digest(args.binary),
            "native report from another binary")
    fixed = {sha(sql): ("valid", None) if i in GUARDED else ("invalid", "postgresql.42704")
             for i, sql in sources().items() if sql.lower().startswith(("drop type ", "drop domain "))
             and i not in UNOBSERVED | {ARRAY_NAME}}
    require(len(fixed) == 127, "type and domain population drift")
    answers, open_sets, data, profiles = {}, {}, {k: {} for k in binaries}, {}
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        path.write_text(json.dumps({"tables": []}))
        for key, binary in binaries.items():
            require(digest(binary) == checkpoint[key]["parserSha256"], key)
            compact, answers[key] = replay(binary, path, rows, args.workers)
            require(compact == checkpoint[key], "empty table replay drift")
            open_sets[key] = {k for k, row in answers[key].items() if row[0] == "unsupported"}
        require(compare(rows, answers["prior"], answers["current"]) == checkpoint["changes"],
                "table-only differential drift")
        original, remaining = open_sets["prior"], open_sets["current"]
        require(remaining < original and len(original) == 9134 and len(remaining) == 8746,
                "changed cohort")
        require(fixed.keys() <= original - remaining, "type lookup outside the conditional cohort")
        cohort = {k: rows[k] for k in original}
        for name, schema in PROFILES.items():
            path.write_text(json.dumps(schema))
            record = profiles[name] = dict(schema=schema)
            for key, binary in binaries.items():
                report, values = replay(binary, path, cohort, args.workers)
                require(report["parserSha256"] == checkpoint[key]["parserSha256"], key)
                data[key][name] = values
                record[key] = report
            require(dict(record["prior"], schema=schema) == earlier["profiles"][name], name)
            changes = compare(cohort, data["prior"][name], data["current"][name])
            observed = {r["sqlSha256"]: (r["status"], r["diagnostic"]) for r in changes}
            require(observed == (fixed if "typeCatalog" in schema else {}), (name, len(changes)))
            record["resolved"] = Counter(r["status"] for r in changes)
            record["changedSha256"] = sha("".join(sorted(observed)))
            record["remainingCohort"] = describe({k: data["current"][name][k] for k in remaining})
            print(name, record["current"]["counts"], record["resolved"], flush=True)
    original_report = partition(original, data["prior"], rows, answers["prior"])
    for key in ("inputsSha256", "patterns", "deferredInAllSha256", "deferredInAllByNodeAndOriginalDiagnostic"):
        require(original_report[key] == earlier[key], key)
    result = dict(postgresCommit=COMMIT, acceptedSha256=ACCEPTED, profiles=profiles,
                  previous=original_report, current=partition(original, data["current"], rows, answers["prior"]),
                  remaining=partition(remaining, data["current"], rows, answers["current"]))
    for key in ("previous", "current", "remaining"):
        summary = result[key]
        require(not summary["differentDecisions"], summary["differentDecisions"])
        print(key, summary["inputs"], summary["decisionsInOneOrMore"], summary["deferredInAll"])
    for key, binary in binaries.items():
        require(digest(binary) == checkpoint[key]["parserSha256"], "binary changed")
    args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
