#!/usr/bin/env python3
"""Compare the fixed prior-positive SELECT cohort with PostgreSQL 16.15 PREPARE.

The spelling filter screens distinct unchanged slices. It is intentionally
lexical and descriptive, not a claim of complete SELECT or literal coverage.
An optional prior CLI independently regenerates the exact cohort membership.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
from functools import partial
import hashlib
import json
from pathlib import Path
import subprocess

from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_extended_types_cli import prepare_inputs
from check_postgresql_cli import connection, run
from check_postgresql_raw_actions_cli import contract, digest
from check_vendored_postgresql_cli import collect

REGISTRY = ROOT / "fixtures/statement_families/select-literal-inputs.tsv"
REGISTRY_SHA256 = "65cbb693c75351c754fa358da8e4ca9e0404df42e6d45a2e15594b0e637e8e81"
MARKERS = ("::", "cast(", "date ", "time ", "timestamp ", "interval ", "jsonb ", "json ")


# PREPARE binds these typed inputs without evaluating the SELECT.
# Keep spelling variants and adjacent successful values beside each failure.
BOUNDARY_CASES = [
    ("SELECT date '28-Feb-08'", "00000"),
    ("SELECT date '32-Feb-08'", "22008"),
    ("SELECT date '32 Feb 08'", "22007"),
    ("SELECT date '2024 32 Jan'", "22007"),
    ("SELECT date '2024 29 Feb'", "00000"),
    ("SELECT date '2024-29-Feb'", "22007"),
    ("SELECT timestamp 'epoch 09:58:00'", "22007"),
    ("SELECT timestamptz 'today infinity'", "22007"),
    ("SELECT timestamp '2000-03-03 J J'", "22007"),
    ("SELECT date 'J J 2459900'", "22007"),
    ("SELECT time 'T12'", "22007"),
    ("SELECT timetz 'T122010.12 America/New_York'", "22007"),
    ("SELECT timestamptz 'J2459900.25-06'", "00000"),
    ("SELECT timestamptz '2004-01-20 04:15:45 MET DST'", "00000"),
    ("SELECT timestamptz 'Y2004M01D20H04M15S45-06'", "22007"),
    ("SELECT timestamp '294276-12-31 23:59:59'", "00000"),
    ("SELECT interval 'PT2562047788.0152155019444'", "00000"),
    ("SELECT interval 'PT2562047788.1H54.775807S'", "22015"),
    ("SELECT interval 'P1-2147483647-2147483647'", "22008"),
    ("SELECT interval '1:20:05 5 microseconds'", "22007"),
    ("SELECT interval '1 day -1:60'", "22007"),
    ("SELECT interval '1 day 1:60'", "22015"),
    ("SELECT interval '1 ago'", "22007"),
    ("SELECT interval '1-2 3 -04:05:06.789'", "00000"),
    ("SELECT interval 'PT'", "00000"),
    ("SELECT interval 'P1D '", "22007"),
    (r"SELECT '{a\,b,\{c\}}'::text[]", "00000"),
    (r"SELECT '{{a,b},\{c,d}}'::text[]", "22P02"),
    (r"SELECT E'{\f,a\\,b}'::text[]", "22P02"),
    ("SELECT '[1999-12-31 23:30:00 -04, 2000-01-01 01:30:00 -03)'::tstzrange", "00000"),
    ("SELECT '[2000-02-29 23:30:00 -04, 2000-03-01 01:30:00 -01)'::tstzrange", "22000"),
    ("SELECT 'cat <-> dog | bird'::tsquery", "00000"),
    ("SELECT hash_range('[2, 3)'::int8range)", "00000"),
    ("SELECT hash_multirange_extended('{[1,2),[3,4)}'::int4multirange, 1)", "00000"),
    ("SELECT ts_headline('simple','test', to_tsquery('not_registered','cat'))", "42704"),
]


def check_boundaries(binary, pg):
    prepare_inputs(pg, BOUNDARY_CASES)
    for sql, state in BOUNDARY_CASES:
        for tier, positive, negative in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
            result = contract(binary, sql, tier)
            expected = (positive, None) if state == "00000" else (negative, "postgresql." + state)
            assert (result["status"], result["code"]) == expected, (sql, state, tier, result)


def candidate(sql):
    lower = sql.lower()
    return lower.startswith("select") and "'" in sql and any(marker in lower for marker in MARKERS)


def registry():
    assert digest(REGISTRY) == REGISTRY_SHA256, "fixed SELECT input registry changed"
    with REGISTRY.open() as stream:
        rows = list(csv.DictReader((line for line in stream if not line.startswith("#")), delimiter="\t"))
    records = {row["sourceSha256"]: (row["nativeSqlstate"], row["referenceStatus"]) for row in rows}
    assert len(rows) == len(records) == 971
    return records


def baseline_valid(binary, sql):
    proc = subprocess.run([binary, "--assurance", "contract"], input=sql,
                          capture_output=True, text=True, timeout=30)
    if proc.returncode == 1 and not proc.stdout and proc.stderr.startswith("parse error:"):
        return False
    doc = json.loads(proc.stdout)
    assert proc.returncode == EXIT_CODES[doc["status"]], (sql, proc)
    return doc["status"] == "valid"


def agrees(state, reference, report):
    if report["status"] == "unsupported":
        return reference == "unsupported" and report["code"] == "literal_input"
    if state == "00000":
        return report["status"] == "valid" and report["code"] is None
    return report["status"] == "invalid" and report["code"] == "postgresql." + state


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--exe", type=Path, default=EXE)
    parser.add_argument("--baseline-exe", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    commit, _, sources, _ = collect()
    records = registry()
    candidates = {hashlib.sha256(sql.encode()).hexdigest(): sql for sql in sources if candidate(sql)}
    assert len(candidates) == 3450 and records.keys() <= candidates.keys()
    selected = [candidates[key] for key in records]
    with ThreadPoolExecutor(args.jobs) as pool:
        if args.baseline_exe:
            prior = pool.map(partial(baseline_valid, args.baseline_exe), candidates.values())
            assert {key for key, ok in zip(candidates, prior, strict=True) if ok} == records.keys()
        observed = list(pool.map(partial(contract, args.exe), selected))
    with connection(args) as pg:
        version = run([*pg, "-XqAt", "-c", "SHOW server_version_num"]).stdout.strip()
        assert version == "160015", version
        check_boundaries(args.exe, pg)
        prepare_inputs(pg, [(sql, state) for sql, (state, _) in zip(selected, records.values(), strict=True)])

    results = []
    for (key, (state, reference)), sql, report in zip(records.items(), selected, observed, strict=True):
        results.append({"sourceSha256": key, "origins": sources[sql], "nativeSqlstate": state,
                        "referenceStatus": reference, "current": report, "agrees": agrees(state, reference, report)})
    totals = Counter((row["nativeSqlstate"] == "00000", row["current"]["status"]) for row in results)
    failures = [row for row in results if not row["agrees"]]
    if args.report:
        args.report.write_text(json.dumps({"postgresCommit": commit, "serverVersion": version,
            "parserSha256": digest(args.exe), "registrySha256": REGISTRY_SHA256, "results": results},
            indent=2) + "\n")
    print(f"{len(candidates)} distinct candidates, {len(results)} prior valid SELECTs, {len(failures)} discrepancies")
    for (success, status), count in sorted(totals.items()):
        print(f"PostgreSQL {'accepted' if success else 'rejected'}, SQLean {status}: {count}")
    assert not failures, failures[:5]
    print(f"{len(BOUNDARY_CASES)} literal boundary checks passed in both tiers")


if __name__ == "__main__":
    main()
