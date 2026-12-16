#!/usr/bin/env python3
"""Compare the two public tiers on prior open statements without promoting expanded answers."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from pathlib import Path
import subprocess

from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_initial_relation_audit_cli import digest, sha, snapshot, validate_queries
from check_postgresql_grammar_cli import require, strict_json


PRIOR_AUDIT = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-15-administration/open-assurance.tsv"
PRIOR_SHA256 = "be494cab7ac406c61bc5a9073b01299b3f3211b7a30319d1249a5a401f3da8ad"


def prior_literal_errors(report):
    """Require the original expanded false positives to stay rejected on both forms."""
    require(digest(PRIOR_AUDIT) == PRIOR_SHA256, "changed prior assurance comparison")
    with PRIOR_AUDIT.open(encoding="utf-8") as f:
        cases = [r for r in csv.DictReader(f, delimiter="\t") if r["checkedStatus"] == "checked"
                 and r["selectSqlstate"] not in ("", "00000")]
    states = Counter(r["selectSqlstate"] for r in cases)
    require(states == {"22007": 29, "22015": 12, "22008": 2, "22P02": 1}, "changed literal errors")
    by_key = {r["sqlSha256"]: r for r in report["previouslyOpenSelects"]}
    for row in cases:
        key = row["sqlSha256"]
        state = row["selectSqlstate"]
        require(row["unsupportedDiagnostic"] == "literal_input" and key in by_key and
                by_key[key]["canonicalSha256"] == row["canonicalSha256"] and
                by_key[key]["sourceNative"].get("sqlstate") == state, ("changed literal observation", key))
        require(key in report["resolvedSelects"], ("lost literal decision", key))
        forms = report["resolvedSelects"][key]
        for form in ("source", "canonical"):
            for tier in ("typed", "contract", "checked"):
                result = forms[form][tier]
                require(result["status"] == ("rejected" if tier == "checked" else "invalid") and
                        result["code"] == "postgresql." + state, ("missed literal error", key, form, tier))
    return states


def tiers(binary, row):
    """Check both spellings independently, including exit codes and profile selection."""
    contract = row["emptyCatalogContract"]
    expected = ("unsupported", contract["profile"], contract["code"])
    results = []
    for text in (row["sql"], row["canonical"]):
        pair = []
        for tier in ("contract", "checked"):
            p = subprocess.run([binary, "--assurance", tier], input=text, text=True,
                               capture_output=True, timeout=60)
            reply = strict_json(p.stdout)
            require(p.returncode == EXIT_CODES[reply["status"]] and not p.stderr, (text, tier, p.returncode))
            pair.append((reply["status"], reply["profile"], reply.get("diagnostic", {}).get("code")))
        require(pair[0] == expected, ("typed and contract disagree", text, pair[0], expected))
        results.append(pair)
    require(results[0] == results[1], ("changed public verdict after rendering", row["sql"], results))
    return results[0][1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--vendored-report", type=Path, default=Path(".lake/postgresql-vendored-statements.json"))
    parser.add_argument("--relation-report", type=Path, default=Path(".lake/initial-relation-audit.json"))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    binary = digest(args.binary)
    raw = args.vendored_report.read_bytes()
    source = strict_json(raw)
    report = strict_json(args.relation_report.read_bytes())
    require(binary == source["sha256"]["binary"] == report["parserSha256"] and
            report["postgresSha256"] == source["sha256"]["postgres"] and
            report["vendoredReportSha256"] == digest(args.vendored_report) and
            report["sourceJsonSha256"] == snapshot(source), "stale tier audit inputs")
    validate_queries(source, report)
    prior = prior_literal_errors(report)
    native = {r["sqlSha256"]: r["sourceNative"].get("sqlstate", "00000")
              for r in report["previouslyOpenSelects"]}
    pending = [r for r in source["rows"] if r["native"] == "accepted"
               and r["emptyCatalogContract"]["status"] == "unsupported"]
    require(len({sha(r["sql"]) for r in pending}) == len(pending) ==
            source["nativeAcceptedEmptyCatalogContracts"].get("unsupported", 0), "wrong pending cohort")
    counts, rows = Counter(), []
    with ThreadPoolExecutor(max_workers=4) as pool:
        for row, (status, profile, code) in zip(pending, pool.map(lambda r: tiers(args.binary, r), pending), strict=True):
            path, line, *_ = min(row["locations"])
            key = sha(row["sql"])
            pg = native[key] if row["nativeNodeOrState"] == "SelectStmt" else ""
            require(status != "checked" or pg in ("", "00000"), ("unsound checked result", key, pg))
            counts[status, "described" if pg == "00000" else "error" if pg else "unobserved"] += 1
            contract = row["emptyCatalogContract"]
            rows.append((path, line, row["nativeNodeOrState"], contract["profile"], contract["code"],
                         status, profile, code, pg, key, sha(row["canonical"])))
    require(digest(args.binary) == binary, "changed binary")
    with args.output.open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(("source", "line", "node", "contractProfile", "unsupportedDiagnostic", "checkedStatus",
                         "checkedProfile", "checkedDiagnostic", "selectSqlstate", "sqlSha256", "canonicalSha256"))
        writer.writerows(sorted(rows))
    print(json.dumps({"parserSha256": binary, "outputSha256": digest(args.output), "inputs": len(rows),
                      "priorLiteralRejections": prior, "outcomes": {"/".join(k): v for k, v in sorted(counts.items())}}, sort_keys=True))


if __name__ == "__main__":
    main()
