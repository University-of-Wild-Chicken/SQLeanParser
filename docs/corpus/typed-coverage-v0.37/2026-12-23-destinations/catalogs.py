#!/usr/bin/env python3
"""Replay the same deferred inputs under four separately supplied catalog profiles."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import json
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "scripts"))
from audit_supplied_statements import ACCEPTED, COMMIT, digest, population, replay, require, sha
from check_plpgsql_fresh_registration_cli import ENV
from check_select_requirements_cli import COMBINED, REGISTRY


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--vendored-report", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=2, choices=(1, 2, 3))
    args = parser.parse_args()
    fingerprint = digest(args.binary)
    stored = Path(__file__).with_name("supplied-statements.json")
    expected = json.loads(stored.read_bytes())["current"]
    require(fingerprint == expected["parserSha256"], "use the checkpoint binary")
    rows = population(args.vendored_report)
    require(json.loads(args.vendored_report.read_bytes())["sha256"]["binary"] == fingerprint,
            "native report from another binary")
    profiles = dict(routines=REGISTRY, types=dict(tables=[], typeCatalog=COMBINED["typeCatalog"]),
                    both=COMBINED, namespacesAndRoutines=ENV)
    data, summary = {}, {}
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        path.write_text(json.dumps({"tables": []}))
        compact, all_answers = replay(args.binary, path, rows, args.workers)
        require(compact == expected, ("baseline drift", compact, expected))
        subset = {k: rows[k] for k, a in all_answers.items() if a[0] == "unsupported"}
        require(len(subset) == 9134, len(subset))
        print("Same table-only cohort", len(subset), flush=True)
        for label, schema in profiles.items():
            path.write_text(json.dumps(schema))
            report, results = replay(args.binary, path, subset, args.workers)
            require(report["parserSha256"] == fingerprint, label)
            data[label] = results
            summary[label] = dict(report, schema=schema)
            print(label, report["counts"], flush=True)

    patterns = Counter()
    families = defaultdict(Counter)
    index = defaultdict(Counter)
    disagreement = []
    pending = []
    for k, row in subset.items():
        observed = {name: by_id[k][0] for name, by_id in data.items()}
        answers = set(observed.values()) - {"unsupported"}
        key = row["nativeNodeOrState"]
        if len(answers) > 1:
            disagreement.append(dict(sqlSha256=k, node=key, decisions=observed))
        if not answers:
            pending.append(k)
            index[key][all_answers[k][1]] += 1
        patterns[" ".join(observed.values())] += 1
        for name, status in observed.items():
            families[key][name+"."+status] += 1

    report = dict(postgresqlCommit=COMMIT, acceptedSha256=ACCEPTED, tables=compact,
                  inputs=len(subset), inputsSha256=sha("".join(sorted(subset))),
                  profiles=summary, patternOrder=list(profiles), patterns=patterns,
                  byStatement=families, differentDecisions=disagreement,
                  deferredInAll=len(pending), deferredInAllSha256=sha("".join(sorted(pending))),
                  deferredInAllByNodeAndOriginalDiagnostic=index)
    require(sum(patterns.values()) == 9134 and digest(args.binary) == fingerprint,
            "incomplete replay or changed binary")
    print("Deferred in all four", len(pending), "different decisions", len(disagreement))
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2)+"\n")


if __name__ == "__main__":
    main()
