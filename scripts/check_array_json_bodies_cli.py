#!/usr/bin/env python3
"""Check the 424 earlier array/JSON programs, stock declarations and visible overloads."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import array_json_overloads
import audit_array_json_bodies as probe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PREVIOUS = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-28-scalar-inputs/array-json-bodies.json"
BASELINE = "04c959078b60ae4f36920dc2daac4c6d07607323b5c7f17a3424e44beb3c3382"
SIGNATURES = [
    (383, "array_cat", "5078 5078", 5078, 0, False),
    (3168, "array_replace", "5078 5077 5077", 5078, 0, False),
    (3176, "to_json", "2283", 114, 0, True),
    (3579, "jsonb_insert", "3802 1009 3802 16", 3802, 1, True),
    (3787, "to_jsonb", "2283", 3802, 0, True),
    (5054, "jsonb_set_lax", "3802 1009 3802 16 25", 3802, 2, False),
]


def check(binary, bins, path):
    require(digest(PREVIOUS) == BASELINE, "changed original array/JSON probe")
    old = json.loads(PREVIOUS.read_bytes())
    with local_cluster(bins) as db:
        actual = db.execute("""
            SELECT oid, proname, proargtypes::text, prorettype, pronargdefaults, proisstrict
            FROM pg_proc WHERE pronamespace = 'pg_catalog'::regnamespace AND proname = ANY(%s)
            ORDER BY oid""", ([row[1] for row in SIGNATURES],)).fetchall()
        require(actual == SIGNATURES, actual)
    report = probe.audit(binary, bins, path)
    for key in ("sourcesSha256", "syntaxSha256", "observationsSha256", "programs",
                "callsPerSpelling", "nativeTypeOids", "serverVersion"):
        require(report[key] == old[key], ("changed array/JSON population", key))
    for mode, group in report["profiles"].items():
        require(group["pending"] == 0 and group["valid"] == report["programs"] == 424, (mode, group))
        require(old["profiles"][mode]["pending"] == 154 and
                all(group["stages"][k + "/valid"] == 53 for k, _ in probe.arrays.programs("int", "1")),
                ("incomplete probe", mode))
    report.update(priorReportSha256=BASELINE, priorBinarySha256=old["binarySha256"],
                  callableSignatures=SIGNATURES, probeSha256=report["driverSha256"],
                  driverSha256=digest(Path(__file__)), overloadHelperSha256=digest(Path(array_json_overloads.__file__)),
                  overloads=array_json_overloads.check(binary, bins, path))
    require(report["binarySha256"] == digest(binary), "binary changed during controls")
    return report


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as tmp:
        result = check(args.binary.resolve(), args.local_bin.resolve(), Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["programs"], "array and JSON programs,", result["callsPerSpelling"], "calls per spelling")
