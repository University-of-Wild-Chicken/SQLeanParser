#!/usr/bin/env python3
"""Replay default-mode grammar witnesses through the public typed parser and contract."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path

from check_assurance_cli import EXE as TYPED, EXIT_CODES, invoke
from check_postgresql_production_coverage import EXE as GRAMMAR, WITNESSES, denominator, digest, replay, witnesses
from check_postgresql_grammar_cli import ROOT, load_cases, require, run_batch, strict_json


def outcome(entry):
    row, productions, families = entry
    proc = invoke(["--assurance", "contract"], stdin=row["sql"])
    if proc.stderr:
        require(proc.returncode == 1 and not proc.stdout and "parse error:" in proc.stderr,
                (row["id"], proc.returncode, proc.stderr))
        status = "typed-parse-rejected"
    else:
        result = strict_json(proc.stdout)
        status = result["status"]
        require(status in ("valid", "invalid", "unsupported", "inconclusive")
                and proc.returncode == EXIT_CODES[status], (row["id"], result))
        evidence = "declarative-derivation" if status == "valid" else "none"
        require(result["evidence"] == evidence, (row["id"], result))
    return row["id"], status, productions, families


def corpus_replay(rows):
    for i in range(0, len(rows), 128):
        batch = rows[i:i + 128]
        for row, result in zip(batch, run_batch(batch, GRAMMAR), strict=True):
            yield row, result.get("productionIds", []), result.get("statementFamilies", [])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report-json", required=True, type=Path)
    parser.add_argument("--corpus", action="store_true", help="replay the full pinned default-mode fixture population")
    args = parser.parse_args()
    if args.corpus:
        rows = load_cases()
        entries = corpus_replay(rows)
        fixtures = sorted({ROOT / r["fixture"] for r in rows})
        source = f"{len(fixtures)} pinned PostgreSQL grammar fixtures, default mode"
    else:
        rows = [r for r in witnesses(WITNESSES.read_bytes()) if r["mode"] == "default"]
        rules, family_rules, domain = denominator()
        entries = replay(GRAMMAR, rows, rules, family_rules, domain)
        fixtures = [WITNESSES]
        source = "pinned grammar witness suite, default mode"

    def fingerprints():
        if args.corpus:
            return {str(path.relative_to(ROOT)): digest(path) for path in [TYPED, GRAMMAR, Path(__file__).resolve(), *fixtures]}
        return {path.name: digest(path) for path in (TYPED, GRAMMAR, WITNESSES)}

    inputs = fingerprints()
    fixtures_by_id = {r["id"]: r.get("fixture") for r in rows}
    fixture_outcomes = {}
    observed = {status: {} for status in ("raw", "typed_ast", "static_valid")}
    statuses = Counter()
    outcomes_by_family = {}
    with ThreadPoolExecutor(max_workers=4) as pool:
        for row_id, status, ids, families in pool.map(outcome, entries):
            statuses[status] += 1
            if args.corpus:
                fixture_outcomes.setdefault(fixtures_by_id[row_id], Counter())[status] += 1
            for family in set(families):
                outcomes_by_family.setdefault(family, Counter())[status] += 1
            for stage, hits in observed.items():
                if stage == "static_valid" and status != "valid":
                    continue
                if stage == "typed_ast" and status == "typed-parse-rejected":
                    continue
                for prod in ids:
                    hits.setdefault(prod, row_id)
    require(inputs == fingerprints(),
            "a replay input changed")
    report = {"sql_source": source, "environment": "empty table catalog, no parameters, idle transaction",
              "scope": "Production IDs are observations in accepted source texts. An occurrence does not certify a production's general semantics.",
              "input_sha256": inputs, "statement_inputs": len(rows), "outcomes": statuses,
              "production_counts": {k: len(v) for k, v in observed.items()}, "first_witness": observed,
              "family_outcomes": outcomes_by_family}
    if args.corpus:
        report["fixture_outcomes"] = fixture_outcomes
        report["distinct_inputs"] = len({r["sql"] for r in rows})
        report["raw_statuses"] = Counter(r["expected"] for r in rows)
    args.report_json.parent.mkdir(parents=True, exist_ok=True)
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"{len(rows)} source inputs, {dict(statuses)}, distinct observed reductions {report['production_counts']}")


if __name__ == "__main__":
    main()
