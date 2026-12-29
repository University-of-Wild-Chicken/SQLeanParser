#!/usr/bin/env python3
"""Require conditional static decisions on the full accepted raw and witness populations.

The server supplies only the syntax denominator. Native static comparisons
for the previously deferred cases run in the individual catalog checks.
"""
import argparse
import json
from pathlib import Path

from audit_supplied_probes import compare
from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require

EXPECTED = {
    "raw": {"valid": 5374, "invalid": 7039},
    "witness": {"valid": 556, "invalid": 1954, "emptyScript": 2},
}


def validate(report):
    require(report["context"] == {"tables": [], "rawModeVariables": []}
            and report["inputs"] == 15425 and report["accepted"] == 14925, "unexpected scope")
    require(not report["remaining"], report["remaining"][:3])
    actual = {group: data["current"] for group, data in report["groups"].items()}
    require(actual == EXPECTED, actual)
    require(report["currentSha256"] == report["receiptsSha256"], "expected a single parser")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    report = compare(None, args.binary.resolve(), args.local_bin.resolve(), args.workers)
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("PostgreSQL 16.15 supplied catalog", validate(report))


if __name__ == "__main__":
    main()
