#!/usr/bin/env python3
"""Compare the original fixed-call sample and check overload visibility and arity."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_fixed_scalar_calls as sample
import fixed_scalar_overloads as overloads
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

PRIOR = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-28-json-variadic/fixed-scalar-screen.json"
REVIEW = "78516d07d788a017e7f237a7d6033a6d19a288387bdee0a95d658275c674aaee"


def limits(binary, bins, path):
    cases = []
    for name in ("abs", "chr", "mod", "trunc", "lower"):
        for count in (100, 101):
            for marker in ("", "VARIADIC "):
                args = ",".join(["1"] * (count - 1) + [marker + "1"])
                cases.append((f"SELECT pg_catalog.{name}({args}) AS v", "42883" if count == 100 else "54023"))
    results = []
    with local_cluster(bins) as db:
        for schema in (None, dict(tables=[])):
            rows = typed(binary, path, [q for q, _ in cases], schema)
            rendered = typed(binary, path, [r["canonical"] for r in rows], schema)
            for (sql, code), a, b in zip(cases, rows, rendered, strict=True):
                require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
                for text, row in ((sql, a), (a["canonical"], b)):
                    if schema is None:
                        require(describe(db, text) == (code, []), (text, code))
                    static = row["static"]
                    require(static["status"] == "invalid" and static["diagnostic"]["code"] == "postgresql." + code,
                            (text, static))
                    results.append(static)
    return dict(checks=len(results), states=Counter(c for _, c in cases), reportsSha256=fingerprint(results))


def check(binary, bins, path):
    require(digest(PRIOR) == REVIEW, "changed prior fixed-call sample")
    before = json.loads(PRIOR.read_bytes())
    report = sample.audit(binary, bins, path)
    for key in ("sourcesSha256", "syntaxSha256", "observationsSha256", "programs", "callsPerSpelling",
                "nativeTypeOids", "driverSha256", "helpers", "serverVersion"):
        require(report[key] == before[key], ("fixed-call sample drift", key))
    for name, counts in report["profiles"].items():
        require(before["profiles"][name]["forms"] == {"ordinary/valid": 192, "variadic/pg_scalar_operands": 192},
                "unexpected original deferrals")
        require(counts["pending"] == 0 and counts["forms"] == {"ordinary/valid": 192, "variadic/valid": 192},
                (name, counts))
    report.update(priorReportSha256=REVIEW, priorBinarySha256=before["binarySha256"],
                  sampleDriverSha256=report["driverSha256"], driverSha256=digest(Path(__file__)),
                  limits=limits(binary, bins, path), overloads=overloads.check(binary, bins, path))
    require(digest(binary) == report["binarySha256"], "parser changed during fixed-call checks")
    return report


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as tmp:
        report = check(args.binary.resolve(), args.local_bin.resolve(), Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["programs"], "fixed-call programs,", report["overloads"]["contexts"], "overload contexts")
