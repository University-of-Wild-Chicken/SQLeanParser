#!/usr/bin/env python3
"""Compare the complete pinned SELECT population under two simultaneous inventories."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

# Archived next to this report under docs/corpus/typed-coverage-v0.37/<checkpoint>.
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "scripts"))

from audit_supplied_statements import ACCEPTED, EXE, population, replay, sha
from check_postgresql_grammar_cli import COMMIT, require
from check_select_requirements_cli import (
    COMBINED, EMPTY, REGISTRY, SPECIAL, PROCEDURE, changed, changed_combined,
)
from check_vendored_postgresql_cli import digest

SELECTS = "40e7db6affa02e0025b9aebfe549e13cad429c7f99b5b5c3044e164bd1977a2e"


def fingerprint(values):
    return sha(json.dumps(values, sort_keys=True, separators=(",", ":")))


def inputs(path):
    accepted = population(path)
    rows = {k: r for k, r in accepted.items() if r["nativeNodeOrState"] == "SelectStmt"}
    require(len(rows) == 13253 and sha("".join(sorted(rows))) == SELECTS,
            "changed PostgreSQL 16.15 SELECT population")
    joint = {sha(sql): answer for sql, answer in changed_combined().items()}
    compact = {sha(sql): answer for sql, answer in changed().items()}
    require(len(joint) == 3892 and len(compact) == 3 and not joint.keys() & compact.keys()
            and (joint.keys() | compact.keys()) <= rows.keys(), "SELECT gate membership changed")
    return rows, joint, compact


def run(binary, path, schema, rows, workers, label):
    path.write_text(json.dumps(schema))
    summary, decisions = replay(binary, path, rows, workers)
    print(label, len(rows), dict(summary["counts"]), summary["decisionsSha256"], flush=True)
    return summary, decisions


def compare(rows, before, after, expected, optional, label):
    changes = []
    drift = []
    for key in sorted(rows):
        old, new = before[key], after[key]
        target = expected.get(key, optional.get(key))
        if old != new:
            changes.append([key, old, new])
            if (old[0] == "unsupported" and target == tuple(new[:2])
                    and new[2:] == [None, None]):
                continue
        elif key not in expected:
            continue
        detail = dict(scope=label, sqlSha256=key, sql=rows[key]["sql"],
                      location=rows[key]["locations"][0], prior=old, current=new, expected=target)
        print("UNEXPECTED", json.dumps(detail, sort_keys=True), flush=True)
        drift.append(detail)
    return dict(changed=len(changes), unchanged=len(rows)-len(changes),
                changedInputsSha256=sha("".join(k for k, _, _ in changes)),
                changesSha256=fingerprint(changes),
                priorDiagnostic=Counter(old[1] or "none" for _, old, _ in changes),
                currentDiagnostic=Counter(new[1] or "none" for _, _, new in changes),
                transitions=Counter(f"{old[0]} to {new[0]}" for _, old, new in changes),
                alsoCompactInputs=[k for k, _, _ in changes if k in optional],
                unexpected=drift)


def narrower(binary, path, rows, joint, workers, binary_sha):
    selected = {k: rows[k] for k in joint}
    profiles = {}
    decisions = {}
    schemas = dict(tables=EMPTY, types=dict(EMPTY, typeCatalog=COMBINED["typeCatalog"]),
                   routines=REGISTRY)
    for name, schema in schemas.items():
        summary, subset = run(binary, path, schema, selected, workers, "prior " + name)
        require(summary["parserSha256"] == binary_sha, "baseline changed across schemas")
        profiles[name] = dict(schema=schema, summary=summary)
        decisions[name] = subset
    buckets = Counter()
    novel = []
    for key in sorted(selected):
        states = tuple(decisions[k][key][0] for k in schemas)
        require(set(states) <= {"invalid", "unsupported"}, (rows[key]["sql"], states))
        earlier = [key_name for key_name, state in zip(schemas, states, strict=True) if state == "invalid"]
        buckets["+".join(earlier) or "none"] += 1
        if not earlier:
            novel.append(key)
    why = Counter(joint[key][1] for key in novel)
    require(why == {SPECIAL: 38, PROCEDURE: 21} and
            buckets == {"none": 59, "types": 1235, "routines": 2394,
                        "types+routines": 159, "tables+routines": 45},
            ("single-catalog overlap changed", buckets, why))
    return dict(inputs=len(selected), profiles=profiles, priorInvalidProfiles=buckets,
                previouslyUnsupportedInAllThree=len(novel), additionalByDiagnostic=why,
                additionalInputsSha256=sha("".join(novel)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--workers", type=int, choices=(1, 2, 3), default=3)
    parser.add_argument("--vendored-report", type=Path,
                        default=Path(".lake/postgresql-vendored-statements.json"))
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    rows, joint, compact = inputs(args.vendored_report)
    prior_sha, current_sha = digest(args.baseline), digest(args.binary)
    canonical = fingerprint([(k, sha(rows[k]["canonical"])) for k in sorted(rows)])
    with TemporaryDirectory(prefix="select-replay-", dir=args.report_json.parent) as temp:
        path = Path(temp) / "schema.json"
        prior, before = run(args.baseline, path, COMBINED, rows, args.workers, "joint prior")
        current, after = run(args.binary, path, COMBINED, rows, args.workers, "joint current")
        joint_delta = compare(rows, before, after, joint, compact, "joint")
        controls = {k: rows[k] for k in compact}
        old_meta, old = run(args.baseline, path, EMPTY, controls, args.workers, "compact prior")
        new_meta, new = run(args.binary, path, EMPTY, controls, args.workers, "compact current")
        compact_delta = compare(controls, old, new, compact, {}, "compact")
        cross = narrower(args.baseline, path, rows, joint, args.workers, prior_sha)
        require(prior["parserSha256"] == old_meta["parserSha256"] == prior_sha == digest(args.baseline)
                and current["parserSha256"] == new_meta["parserSha256"] == current_sha == digest(args.binary),
                "parser changed across cohorts")
    report = dict(postgresCommit=COMMIT, postgresVersion="16.15", acceptedSha256=ACCEPTED,
                  population="Distinct accepted PostgreSQL SelectStmt slices",
                  inputs=len(rows), inputsSha256=SELECTS, canonicalSha256=canonical,
                  decisionFields=["status", "diagnostic.code", "outputColumns", "outputCollations"],
                  schema=COMBINED, prior=prior, current=current, **joint_delta,
                  compactControls=dict(inputs=len(controls), schema=EMPTY, prior=old_meta,
                                       current=new_meta, **compact_delta),
                  priorSingleCatalogOverlap=cross)
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    require(not joint_delta["unexpected"] and not compact_delta["unexpected"],
            "unexpected SELECT decision or descriptor changes")
    print("Verified", joint_delta["changed"], "joint changes and",
          compact_delta["changed"], "compact controls, including",
          cross["previouslyUnsupportedInAllThree"], "joint cases open in each narrower profile")


if __name__ == "__main__":
    main()
