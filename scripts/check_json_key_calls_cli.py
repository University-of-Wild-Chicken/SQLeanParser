#!/usr/bin/env python3
"""Replay the JSON utility inventory and test function lookup around the variadic boundary."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_json_utilities as utilities
import json_delete_overloads as overloads
import json_delete_widths as widths
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PREVIOUS = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-28-array-json/json-utilities.json"
BASELINE = "52c5b35e8aff2d56578c7bdcdc6d8137dda26d5d1fbc36ab306b4701beeadad9"
# oid, name, declared argument OIDs, variadic element OID, result OID.
SIGNATURES = [
    (3217, "jsonb_extract_path", "3802 1009", 25, 3802),
    (3302, "jsonb_delete", "3802 25", 0, 3802),
    (3303, "jsonb_delete", "3802 23", 0, 3802),
    (3343, "jsonb_delete", "3802 1009", 25, 3802),
    (3940, "jsonb_extract_path_text", "3802 1009", 25, 25),
    (3951, "json_extract_path", "114 1009", 25, 114),
    (3953, "json_extract_path_text", "114 1009", 25, 25),
]


def limits(binary, db, path):
    """FUNC_MAX_ARGS counts supplied arguments, including the document."""
    samples = []
    for _, name, args, variadic, output in SIGNATURES:
        if not variadic:
            continue
        doc = "'{}'::jsonb" if args.startswith("3802 ") else "'{}'::json"
        for n in (99, 100):
            keys = ",".join(["'a'"] * n)
            for packed in (False, True):
                values = f"VARIADIC ARRAY[{keys}]" if packed else keys
                state = "54023" if n == 100 and not packed else "00000"
                samples.append((f"SELECT pg_catalog.{name}({doc},{values}) AS v", output, state))
    require(len(samples) == len(set(samples)) == 20, "JSON key limit samples")
    types = {25: "text", 114: "json", 3802: "jsonb"}
    reports = []
    for schema in (None, dict(tables=[])):
        rows = typed(binary, path, [r[0] for r in samples], schema)
        rendered = typed(binary, path, [r["canonical"] for r in rows], schema)
        for (sql, oid, code), a, b in zip(samples, rows, rendered, strict=True):
            require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
            for text, row in ((sql, a), (a["canonical"], b)):
                result = row["static"]
                if schema is None:
                    require(describe(db, text) == (code, [("v", oid)] if code == "00000" else []), text)
                if code == "00000":
                    require(result["status"] == "valid" and result["typePrecision"] == "exact" and
                            result["outputColumns"] == [dict(name="v", type=types[oid], nullable=True)], (text, result))
                else:
                    require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + code,
                            (text, result))
                reports.append(result)
    return dict(states=Counter(r[2] for r in samples), checks=len(reports),
                samplesSha256=fingerprint(samples), reportsSha256=fingerprint(reports))


def check(binary, bins, path):
    require(digest(PREVIOUS) == BASELINE, "changed utility baseline")
    old = json.loads(PREVIOUS.read_bytes())
    current = utilities.audit(binary, bins, path)
    for key in ("serverVersion", "programs", "callsPerSpelling", "sourcesSha256", "syntaxSha256",
                "observationsSha256", "nativeTypeOids"):
        require(current[key] == old[key], ("changed utility observations", key))
    for mode, now in current["profiles"].items():
        prior = old["profiles"][mode]
        require(prior["valid"] == 514 and len(prior["pending"]) == 38 and
                Counter(p["sqlstate"] for p in prior["pending"]) == {"00000": 30, "42883": 8}, mode)
        require(now["valid"] == 544 and now["invalid"] == 8 and not now["pending"], (mode, now))
        require(all(now["stages"][kind + "/invalid"] == 1 and now["stages"][kind + "/valid"] == 68
                    for kind, _ in utilities.base.arrays.programs("int", "1")), mode)
    with local_cluster(bins) as db:
        actual = db.execute("""
            SELECT oid,proname,proargtypes::text,provariadic,prorettype
            FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace
            AND proname=ANY(%s) AND prokind='f' AND proisstrict AND NOT proretset
            AND pronargdefaults=0 ORDER BY oid""", ([row[1] for row in SIGNATURES],)).fetchall()
        require(actual == SIGNATURES, ("JSON key catalog", actual))
        boundary = limits(binary, db, path)
    current.update(priorReportSha256=BASELINE, priorBinarySha256=old["binarySha256"],
                   utilityDriverSha256=current["driverSha256"], driverSha256=digest(Path(__file__)),
                   signatures=SIGNATURES, limits=boundary, overloads=overloads.check(binary, bins, path),
                   widths=widths.check(binary, bins, path))
    require(current["binarySha256"] == digest(binary), "binary changed during overload checks")
    return current


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as tmp:
        result = check(args.binary.resolve(), args.local_bin.resolve(), Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["programs"], "utility programs,", result["callsPerSpelling"], "routine calls per spelling")
