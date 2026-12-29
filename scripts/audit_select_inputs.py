#!/usr/bin/env python3
"""Compare deferred SELECTs before and after supplying one named set of inputs.

Each row of the report is a separate replay. Never treat their union as
the result of a single catalog or an implicit fallback in the checker.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_supplied_statements import EXE, population, replay, sha
from check_domain_production_pairs_cli import digest
from check_postgresql_grammar_cli import require
import check_required_types_cli as casts
import check_stock_call_inputs_cli as stock


def audit(args, path):
    accepted = population(args.vendored_report)
    rows = stock.corpus()
    profiles = [
        ("castTypes", casts.ENV, list(casts.indices())),
        ("rangeCalls", stock.REGISTRY, stock.ROUTINES.reviewed),
        ("textSearch", stock.SEARCH, stock.OBJECTS.reviewed),
        ("xml", stock.XML, stock.DOCUMENTS.reviewed),
    ]
    if args.required_calls:
        from check_required_calls_cli import CALLS, registry_cases
        profiles = [("requiredCalls", CALLS.schema, CALLS.reviewed)]
    compact = {rows[i]: stock.verdict(stock.COMPACT, i) for i in stock.COMPACT.reviewed
               if i not in stock.COMPACT.held}
    result = {"profiles": {}, "scope": "Distinct upstream SELECTs under separate supplied environments"}
    remaining = set()
    covered = set()
    hashes = None
    for name, schema, indices in profiles:
        keys = {sha(rows[i]): i for i in indices}
        selected = {k: accepted[k] for k in keys}
        require(len(keys) == len(indices) and all(r["nativeNodeOrState"] == "SelectStmt"
                                                  for r in selected.values()), name)
        path.write_text(json.dumps(schema))
        prior, old = replay(args.baseline, path, selected, args.workers)
        current, new = replay(args.binary, path, selected, args.workers)
        pair = (prior["parserSha256"], current["parserSha256"])
        if hashes is None:
            hashes = pair
        require(pair == hashes, "parser changed between cohorts")
        targets = {k for k in keys if new[k] != old[k]}
        require(all(old[k][0] == "unsupported" and new[k][0] in ("valid", "invalid")
                    for k in targets), name)
        expected = [(keys[k], new[k][1]) for k in targets]
        if name == "requiredCalls":
            require({keys[k]: tuple(new[k][:2]) for k in targets} == registry_cases(), name)
        elif name == "castTypes":
            require(len(expected) == 1382 and all(code == casts.MISSING for _, code in expected), name)
        else:
            group = {"rangeCalls": stock.ROUTINES, "textSearch": stock.OBJECTS, "xml": stock.DOCUMENTS}[name]
            require({keys[k]: tuple(new[k][:2]) for k in targets} ==
                    {i: stock.verdict(group, i) for i in group.reviewed if i not in group.held}, name)
        path.write_text(json.dumps(stock.EMPTY))
        summary, empty = replay(args.binary, path, {k: selected[k] for k in targets}, args.workers)
        deferred = {k for k in targets if empty[k][0] == "unsupported"}
        require(all(tuple(empty[k][:2]) == compact.get(selected[k]["sql"]) for k in targets - deferred),
                (name, "compact decisions changed"))
        covered.update(targets)
        remaining.update(deferred)
        result["profiles"][name] = dict(
            schema=schema, inputs=len(keys), inputsSha256=sha("".join(sorted(keys))),
            prior=prior, current=current, changed=len(targets), changedSha256=digest(sorted(expected)),
            changedInputCompactReplay=summary,
            compactDeferrals=Counter(empty[k][1] for k in deferred),
            decidedOnlyWithAdditionalInputs=len(deferred))
    result["distinctChanges"] = len(covered)
    result["distinctChangesDeferredWithOnlyTables"] = len(remaining)
    counts = (600, 600) if args.required_calls else (2771, 2769)
    require((len(covered), len(remaining)) == counts, "overlap across profiles changed")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--vendored-report", type=Path, default=Path(".lake/postgresql-vendored-statements.json"))
    parser.add_argument("--report-json", type=Path, required=True)
    parser.add_argument("--required-calls", action="store_true",
                        help="Replay the 702 routine lookup inputs against the prior COPY checkpoint")
    parser.add_argument("--workers", type=int, default=3)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = audit(args, Path(tmp) / "schema.json")
    args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("SELECTs decided with additional inputs", result["distinctChangesDeferredWithOnlyTables"])


if __name__ == "__main__":
    main()
