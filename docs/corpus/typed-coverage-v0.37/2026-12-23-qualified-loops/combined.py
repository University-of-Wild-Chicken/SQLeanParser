#!/usr/bin/env python3
"""Replay simultaneous SELECT inventories, then check overlap with table-only decisions."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

# Archived at docs/corpus/typed-coverage-v0.37/2026-12-23-qualified-loops.
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "scripts"))

from audit_supplied_statements import ACCEPTED, EXE, population, replay, sha
from check_postgresql_grammar_cli import COMMIT, require
from check_select_obligations_cli import COMBINED, EMPTY, changed, changed_combined, conditional
from check_stock_call_inputs_cli import REGISTRY
from check_vendored_postgresql_cli import digest

PRIOR = "eaf8e1483fb92e7a7a8631768f6ca3998733e0abc352b32f928996ae852c934c"
SELECTS = "40e7db6affa02e0025b9aebfe549e13cad429c7f99b5b5c3044e164bd1977a2e"


def fingerprint(value):
    return sha(json.dumps(value, sort_keys=True, separators=(",", ":")))


def inputs(report):
    rows = {k: r for k, r in population(report).items() if r["nativeNodeOrState"] == "SelectStmt"}
    require(len(rows) == 13253 and sha("".join(sorted(rows))) == SELECTS,
            "changed PostgreSQL 16.15 SELECT population")
    joint, compact, pending = [{sha(sql): result for sql, result in group().items()}
                               for group in (changed_combined, changed, conditional)]
    require(len(joint) == 626 and len(compact) == 4 and len(pending) == 2434 and
            compact.items() <= joint.items() and joint.keys().isdisjoint(pending) and
            (joint.keys() | pending.keys()) <= rows.keys(), "SELECT gate membership changed")
    return rows, joint, compact, pending


def run(binary, path, schema, rows, workers, label):
    path.write_text(json.dumps(schema))
    summary, decisions = replay(binary, path, rows, workers)
    print(label, len(rows), dict(summary["counts"]), summary["decisionsSha256"], flush=True)
    return summary, decisions


def unexpected(label, key, row, old, new, expected):
    detail = dict(scope=label, sqlSha256=key, sql=row["sql"], location=row["locations"][0],
                  prior=old, current=new, expected=expected)
    print("UNEXPECTED", json.dumps(detail, sort_keys=True), flush=True)
    return detail


def compare(rows, before, after, expected, label, pending=None):
    changes, drift = [], []
    for key in sorted(rows):
        old, new = before[key], after[key]
        if old != new:
            changes.append([key, old, new])
            if (old[0] == "unsupported" and expected.get(key) == tuple(new[:2]) and
                    (new[0] == "valid" and isinstance(new[2], list) or
                     new[0] == "invalid" and new[2:] == [None, None])):
                continue
        elif key not in expected and (not pending or key not in pending or tuple(new[:2]) == pending[key]):
            continue
        drift.append(unexpected(label, key, rows[key], old, new, expected.get(key)))
    return dict(changed=len(changes), unchanged=len(rows)-len(changes),
                changedInputsSha256=sha("".join(k for k, _, _ in changes)),
                changesSha256=fingerprint(changes),
                priorDiagnostic=Counter(old[1] or "none" for _, old, _ in changes),
                currentDiagnostic=Counter(new[1] or "none" for _, _, new in changes),
                transitions=Counter(f"{old[0]} to {new[0]}" for _, old, new in changes),
                unexpected=drift)


def overlap(rows, joint, compact, prior, now, combined):
    drift = []
    buckets = Counter()
    for key in sorted(joint):
        old, new = prior[key], now[key]
        buckets[old[0]] += 1
        if new != combined[key] or (key in compact) != (old[0] == "unsupported"):
            drift.append(unexpected("joint vs tables", key, rows[key], old, combined[key], new))
    return dict(inputs=len(joint), priorTableDecision=buckets,
                priorTableDecided=buckets["valid"] + buckets["invalid"],
                newToBoth=len(compact), newToBothInputs=sorted(compact),
                jointAndCurrentTablesSha256=fingerprint([(k, now[k]) for k in sorted(joint)]),
                unexpected=drift)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--workers", type=int, choices=(1, 2, 3), default=3)
    parser.add_argument("--vendored-report", type=Path,
                        default=Path(".lake/postgresql-vendored-statements.json"))
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    rows, joint, compact, pending = inputs(args.vendored_report)
    prior_sha, current_sha = digest(args.baseline), digest(args.binary)
    canonical = fingerprint([(k, sha(rows[k]["canonical"])) for k in sorted(rows)])
    with TemporaryDirectory(prefix="select-replay-", dir=args.report_json.parent) as temp:
        path = Path(temp) / "schema.json"
        prior, before = run(args.baseline, path, COMBINED, rows, args.workers, "joint prior")
        require(prior["decisionsSha256"] == PRIOR, "changed prior joint decisions")
        current, after = run(args.binary, path, COMBINED, rows, args.workers, "joint current")
        joint_delta = compare(rows, before, after, joint, "joint")
        controls = {k: rows[k] for k in joint.keys() | pending.keys()}
        old_meta, old = run(args.baseline, path, EMPTY, controls, args.workers, "tables prior")
        new_meta, new = run(args.binary, path, EMPTY, controls, args.workers, "tables current")
        table_delta = compare(controls, old, new, compact, "tables", pending)
        cross = overlap(rows, joint, compact, old, new, after)
        separate = {}
        novel = {k: rows[k] for k in compact}
        for name, schema in (("types", dict(EMPTY, typeCatalog=COMBINED["typeCatalog"])),
                             ("routines", REGISTRY)):
            summary, subset = run(args.baseline, path, schema, novel, args.workers, "prior " + name)
            require(summary["parserSha256"] == prior_sha, "parser changed across inventories")
            separate[name] = dict(schema=schema, summary=summary,
                                  decisions={k: v for k, v in sorted(subset.items())})
        require(prior["parserSha256"] == old_meta["parserSha256"] == prior_sha == digest(args.baseline)
                and current["parserSha256"] == new_meta["parserSha256"] == current_sha == digest(args.binary),
                "parser changed across cohorts")
    report = dict(postgresCommit=COMMIT, postgresVersion="16.15", acceptedSha256=ACCEPTED,
                  population="Distinct accepted PostgreSQL SelectStmt slices",
                  inputs=len(rows), inputsSha256=SELECTS, canonicalSha256=canonical,
                  decisionFields=["status", "diagnostic.code", "outputColumns", "outputCollations"],
                  schema=COMBINED, prior=prior, current=current, **joint_delta,
                  compactControls=dict(inputs=len(controls), schema=EMPTY, prior=old_meta, current=new_meta,
                                       metadataOnlyInputs=len(pending),
                                       metadataOnlyInputsSha256=sha("".join(sorted(pending))), **table_delta),
                  overlap=cross, priorSeparateInventoriesOnNewCompact=separate)
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    require(not any(item["unexpected"] for item in [joint_delta, table_delta, cross]) and
            current["counts"] == {"valid": 4369, "invalid": 8420, "unsupported": 464} and
            cross["priorTableDecision"] == {"valid": 402, "invalid": 220, "unsupported": 4},
            "unexpected SELECT decision, descriptor or overlap changes")
    print("Verified", joint_delta["changed"], "joint changes,", cross["priorTableDecided"],
          "already decided with prior table list,", table_delta["changed"], "also new with tables alone")


if __name__ == "__main__":
    main()
