#!/usr/bin/env python3
"""Require conditional static decisions on the full accepted raw and witness populations.

The server supplies the syntax denominator and independently describes
the corrected array parameter. The other catalog checks cover first errors.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_supplied_probes import compare
from check_assurance_cli import EXE
from check_fresh_static_replay import ARRAY_TYPED, populations, snapshot
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_session_parameters_cli import observe
from check_typed_production_incidence_cli import EMPTY
from check_typed_raw_modes_cli import typed

EXPECTED = {
    "raw": {"valid": 5375, "invalid": 7038},
    "witness": {"valid": 556, "invalid": 1954, "emptyScript": 2},
}
# Pin ordered (fixture ID, status) pairs so offsetting changes cannot cancel.
DECISIONS = "805da607a21f22d17cfb51ed28555e5dedf2c631701765d8c43ea3139a5f80b6"


def check_array_parameter(binary, bins):
    # r6831 is also fixture t8518. As in the fresh replay, Parse infers
    # the parameter type from its cast without a declared input vector.
    row, = [r for r in populations()[0] if r["id"] == "r6831"]
    with TemporaryDirectory() as directory, local_cluster(bins) as db:
        path = Path(directory) / "schema.json"
        path.write_text(json.dumps(EMPTY))
        result = typed(binary, row["mode"], row["sql"], "--schema", path)
        require(snapshot(result) == ARRAY_TYPED, "changed supplied text[] inference")
        item, = result["statements"]
        for text in (row["sql"], item["canonical"]):
            require(observe(db, text) == ("00000", [1009], [("text", 1009)]), text)


def validate(report):
    require(report["context"] == {"tables": [], "rawModeVariables": []}
            and report["inputs"] == 15425 and report["accepted"] == 14925, "unexpected scope")
    require(not report["remaining"], report["remaining"][:3])
    actual = {group: data["current"] for group, data in report["groups"].items()}
    require(actual == EXPECTED, actual)
    require(report["decisionsSha256"] == DECISIONS, "changed supplied raw or witness decisions")
    require(report["currentSha256"] == report["receiptsSha256"], "expected a single parser")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    check_array_parameter(args.binary, args.local_bin)
    report = compare(None, args.binary.resolve(), args.local_bin.resolve(), args.workers)
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("PostgreSQL 16.15 supplied catalog", validate(report))


if __name__ == "__main__":
    main()
