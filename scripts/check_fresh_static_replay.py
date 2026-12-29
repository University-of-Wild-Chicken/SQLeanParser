#!/usr/bin/env python3
"""Replay the two fixed PostgreSQL 16.15 raw-parser populations.

The server only receives fixture text as data for raw_parser. All static
judgments come from fresh, isolated invocations of the public typed parser.
PostgreSQL supplies the syntax denominator. This check measures static
decision coverage under the initial catalog and preserves earlier outcomes.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_postgresql_grammar_cli import COMMIT, load_cases, require, strict_json
from check_typed_production_incidence_cli import (
    DEFAULT_BRIDGE, MODES_BRIDGE, WITNESSES, classify, digest, native_observations, witnesses,
)

FRAGMENT_SCHEMA = {"tables": [], "rawModeInitialTypes": True, "rawModeVariables": []}
STATUSES = ("valid", "invalid", "unsupported", "inconclusive", "emptyScript")
TAGS = {
    "type-name": "TypeName", "plpgsql-expr": "SelectStmt",
    **{f"plpgsql-assign{i}": f"PLAssignStmt/{i}" for i in range(1, 4)},
}
RAW_SOURCE_SHA = "508a85c8f21a1b66831f87f30d1cd470505e704b1519cbdbf9ca62d6eced2838"
WITNESS_SHA = "ef37852443f6f4bf023e1950f1c37647a1253f8bf729e389ac278573ad8dd61f"
SOURCE_SHA = "bba26426d8e4ca90c499674df9720b03c518529a947babb79586c63259038e01"
ACCEPTED_SHA = "c3e0ee44dcccb64f5991db2077dac7d15e0173ba2a8397c415cf65247c7bf86d"
EMPTY = {"production-witness-0001": "", "production-witness-0007": ";"}

# Compare decisions by input ID, so two opposite changes cannot cancel out.
# The baseline came from inventory-6d00454a.json. IDs r<N> refer to distinct
# raw SQL strings in first-occurrence order, before PostgreSQL filtering.
BASELINE_BINARY = "6d00454a9b9aaf3650c832501c643d944eb134255f6c64466cb9158a250d04dd"
BASELINE_INVENTORY = "acb306132bed86df3a30e0e9e34a9f3ecedd4e77f0a39d47eda8a8d65527f998"
BASELINE_DECISIONS = "9b63f7bb8b47b1f35edc7d82ebdd624e6667fdff0010d17429da7aa66cb1eb89"
OPEN_RANGES = (
    (106, 106), (371, 371), (610, 610), (618, 619), (623, 624), (713, 713), (721, 722),
    (726, 727), (741, 741), (749, 749), (827, 829), (853, 854), (1214, 1214), (1219, 1219),
    (1311, 1313), (1315, 1321), (1327, 1329), (1331, 1337), (1346, 1348), (1392, 1392),
    (1394, 1394), (1464, 1464), (1562, 1562), (1811, 1812), (1972, 1980), (1982, 1984),
    (1986, 1987), (1989, 1992), (1998, 1998), (2072, 2080), (2082, 2084), (2086, 2086),
    (2089, 2092), (2217, 2217), (2282, 2282), (2612, 2620), (2622, 2624), (2626, 2626),
    (2629, 2632), (2644, 2650), (2709, 2709), (2983, 2983), (2985, 2987), (3170, 3170),
    (3194, 3194), (3662, 3662), (3666, 3666), (3669, 3670), (3676, 3676), (3679, 3681),
    (3724, 3724), (3793, 3794), (3864, 3868), (3870, 3878), (3887, 3891), (3893, 3901),
    (3924, 3924), (3974, 3974), (4485, 4485), (4488, 4489), (5133, 5134), (5224, 5225),
    (5953, 5953), (6035, 6035), (6049, 6049), (6141, 6142), (6249, 6249), (6360, 6360),
    (6362, 6362), (6410, 6414), (6420, 6420), (6577, 6578), (6580, 6580), (6582, 6583),
    (7068, 7068), (7093, 7096), (7625, 7626), (7628, 7628), (7715, 7715), (7759, 7759),
    (7789, 7789), (7792, 7792), (7797, 7799), (7963, 7964), (8168, 8168), (8185, 8185),
    (8204, 8204), (9783, 9784), (9791, 9791), (11826, 11826), (11860, 11860), (12457, 12457),
)
BASELINE_OPEN = {f"r{i}" for start, end in OPEN_RANGES for i in range(start, end+1)}


def snapshot(data):
    payload = json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(payload.encode()).hexdigest()


def populations():
    corpus = load_cases()
    raw_hash = snapshot([(r["id"], r["sql"]) for r in corpus])
    require(raw_hash == RAW_SOURCE_SHA and digest(WITNESSES) == WITNESS_SHA, "source population changed")
    distinct = dict.fromkeys(item["sql"] for item in corpus)
    rows = [{"id": f"r{i}", "mode": "default", "origin": "raw", "sql": query}
            for i, query in enumerate(distinct)]
    rows.extend({**item, "origin": "witness"} for item in witnesses(WITNESSES.read_bytes()))
    require(len(corpus) == 12978 and len(distinct) == 12844 and len(rows) == 15425, "input denominator changed")
    require(len({row["id"] for row in rows}) == len(rows) and snapshot(rows) == SOURCE_SHA,
            "input IDs, SQL, modes or order changed")
    return rows, raw_hash


def accepted(rows, observations):
    require(set(observations) == {r["id"] for r in rows}, "native observation IDs changed")
    selected = []
    for row in rows:
        mode = row["mode"]
        reply = observations[row["id"]]
        if mode == "default" and reply in ("00000|0", "00000|1"):
            selected.append(row)
        elif mode in TAGS and reply == TAGS[mode]:
            selected.append(row)
        else:
            require(re.fullmatch("[A-Z0-9]{5}", reply) and reply != "00000",
                    ("unexpected raw_parser result", row["id"], reply))
    require(Counter(r["origin"] for r in selected) == {"raw": 12413, "witness": 2512},
            "native-accepted denominator changed")
    require(snapshot([(r["id"], observations[r["id"]]) for r in selected]) == ACCEPTED_SHA,
            "native acceptance, statement count or node tag changed")
    require(len({(r["mode"], r["sql"]) for r in selected}) == 14925, "repeated accepted mode and SQL")
    return selected


def inspect(binary, schema, row, native):
    mode = row["mode"]
    argv = [binary, "--postgres-typed", "--mode", mode]
    if mode != "default":
        argv.extend(["--schema", schema])
    proc = subprocess.run(argv, input=row["sql"].encode(), capture_output=True, timeout=60)
    require(proc.returncode == 0 and not proc.stderr, ("parser failed", row["id"], proc.returncode, proc.stderr))
    result = strict_json(proc.stdout)
    require(result.get("status") == "typed" and result.get("parseMode" if mode == "default" else "mode") == mode,
            ("not typed in the requested mode", row["id"], result))
    if mode == "default":
        require(result["profile"] == "postgresql-16.15-typed-script" and
                result["contextMode"] == "shared-snapshot" and result["staticValidity"] == "per-statement",
                ("unexpected script profile", row["id"]))
    else:
        require(result["profile"] == "postgresql-16.15-typed-modes-v0.1", ("unexpected mode profile", row["id"]))
    stage, status = classify(row, native, result)
    require(stage == "nativeAcceptedTyped" and status in STATUSES,
            ("unknown or mixed static status", row["id"], stage, status))
    require((status == "emptyScript") == (row["id"] in EMPTY), ("unexpected empty script", row["id"]))
    if status == "emptyScript":
        require(row["sql"] == EMPTY[row["id"]], ("empty script changed", row["id"]))
    item = (result["statements"][0] if mode == "default" else result) if status != "emptyScript" else {}
    static = item.get("static", {})
    return {"id": row["id"], "origin": row["origin"], "mode": mode,
            "sqlSha256": hashlib.sha256(row["sql"].encode()).hexdigest(), "native": native,
            "status": status, "typedSha256": snapshot(result),
            "diagnostic": static.get("diagnostic", {}).get("code", static.get("code"))}


def replay(binary, schema, rows, observations, jobs):
    def run(row):
        return inspect(binary, schema, row, observations[row["id"]])
    with ThreadPoolExecutor(jobs) as pool:
        return list(pool.map(run, rows))


def counts(items):
    outcomes = Counter(item["status"] for item in items)
    require(set(outcomes) <= set(STATUSES), ("unknown status", outcomes))
    return {"nativeAccepted": len(items), "decided": outcomes["valid"] + outcomes["invalid"],
            **{key: outcomes[key] for key in STATUSES}}


# Check the two corrections against the frozen witness replay. The
# PL/pgSQL stock-relation gate checks the view. Local fixture t8518
# independently describes the array parameter and output on PostgreSQL.
PREVIOUS = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-16-witnesses/fresh-static-replay.json"
PREVIOUS_SHA = "2ec2874f208b55a0218c7ff2064c79f4b22013db7e4eca3c2c66ee6a483ea8de"
ACTIVITY_SOURCE = "0d616077dae1482f4f2d03ec7bd9522e83b8f6a73bf5e27c716373b490c5accc"
ACTIVITY_TYPED = "66423fa72949982e288288e0fc72e6e09d1aa373a6428eecaf7708207f73d3a8"
ARRAY_SOURCE = hashlib.sha256(b"SELECT $1::TEXT[];").hexdigest()
ARRAY_TYPED = "d03bc8193d16132c30d44a53d7e147e60a53f562781c5f2da70c5714c3dda674"


def corrections(results):
    previous = PREVIOUS.read_bytes()
    require(hashlib.sha256(previous).hexdigest() == PREVIOUS_SHA, "changed prior replay")
    earlier = json.loads(previous)["receipts"]
    changes = []
    for old, new in zip(earlier, results, strict=True):
        require(all(old[k] == new[k] for k in ("id", "origin", "mode", "sqlSha256", "native")),
                ("previous replay input mismatch", old["id"]))
        if old["status"] != new["status"]:
            changes.append((old, new))
    ids = [old["id"] for old, _ in changes]
    require(ids == ["r6831", "r11262"], ("unexpected changed decisions", ids))
    (before, after), (old, new) = changes
    require(before["sqlSha256"] == ARRAY_SOURCE and before["diagnostic"] == "parameter_binding"
            and before["status"] == "invalid" and after["status"] == "valid"
            and after["diagnostic"] is None and after["typedSha256"] == ARRAY_TYPED,
            ("changed inferred text[] parameter correction", after))
    require(old["sqlSha256"] == ACTIVITY_SOURCE and old["diagnostic"] == "relation_binding"
            and old["status"] == "invalid" and new["status"] == "valid"
            and new["diagnostic"] is None and new["typedSha256"] == ACTIVITY_TYPED,
            ("changed PL/pgSQL stock relation correction", new))
    return {"priorReportSha256": PREVIOUS_SHA, "preservedDecisions": len(results) - len(EMPTY) - len(changes),
            "changes": [{"prior": before, "current": after, "parameterOids": [1009], "fixture": "t8518"},
                        {"prior": old, "current": new, "relation": "pg_catalog.pg_stat_activity"}]}


def summarize(rows, selected, observations, results, hashes):
    require(len(results) == len(selected) == 14925, "partial static replay")
    require(len(BASELINE_OPEN) == 212 and BASELINE_OPEN <= {r["id"] for r in selected},
            "incomplete prior-open cohort")
    for row, result in zip(selected, results, strict=True):
        require(all(row[key] == result[key] for key in ("id", "mode", "origin")) and
                result["native"] == observations[row["id"]] and
                result["sqlSha256"] == hashlib.sha256(row["sql"].encode()).hexdigest(),
                ("unaligned result", row["id"]))
    require({r["id"] for r in results if r["status"] == "emptyScript"} == set(EMPTY),
            "changed empty scripts")
    previous = [(r["id"], r["status"]) for r in results if r["id"] not in BASELINE_OPEN and r["id"] not in EMPTY]
    require(len(previous) == 14711, "incomplete prior decisions")
    reviewed = corrections(results)
    prior_status = {change["prior"]["id"]: change["prior"]["status"] for change in reviewed["changes"]}
    preserved = snapshot([(key, prior_status.get(key, status)) for key, status in previous]) == BASELINE_DECISIONS
    open_rows = [r for r in results if r["status"] in ("unsupported", "inconclusive")]
    totals = counts(results)
    groups = {}
    for origin in ("raw", "witness"):
        cohort = [r for r in results if r["origin"] == origin]
        submitted = sum(r["origin"] == origin for r in rows)
        groups[origin] = {**counts(cohort), "submitted": submitted, "nativeRejected": submitted - len(cohort),
                          "byMode": {mode: counts([r for r in cohort if r["mode"] == mode])
                                     for mode in sorted({r["mode"] for r in cohort})}}
    accepted_ids = {r["id"] for r in selected}
    rejected = [{"id": r["id"], "mode": r["mode"], "sqlstate": observations[r["id"]]}
                for r in rows if r["id"] not in accepted_ids]
    return {
        "format": "sqlean-pg16-fresh-static-replay-v1",
        "passed": preserved and not open_rows and totals["decided"] == 14923,
        "postgresqlVersion": 160015,
        "postgresqlCommit": COMMIT,
        "sha256": {**hashes, "orderedInputs": SOURCE_SHA, "nativeAccepted": ACCEPTED_SHA,
                   "nativeObservations": snapshot(observations), "typedReceipts": snapshot(results)},
        "scope": {
            "raw": "First occurrence of each distinct SQL string from load_cases().",
            "witness": "One input per production witness ID across six raw-parser modes.",
            "native": "PostgreSQL raw parser only. No fixture SQL execution or server static-validity comparison.",
            "default": "One fresh CLI process per script without schema or session overrides.",
            "fragments": FRAGMENT_SCHEMA,
            "emptyScripts": sorted(EMPTY),
        },
        "counts": {**totals, "submitted": len(rows), "nativeRejected": len(rejected)},
        "populations": groups,
        "baseline": {
            "binarySha256": BASELINE_BINARY, "inventorySha256": BASELINE_INVENTORY,
            "previouslyDecided": len(previous), "unchangedAfterReviewedCorrections": preserved,
            "previousDecisionsSha256": BASELINE_DECISIONS, "replayedDecisionsSha256": snapshot(previous),
            "previouslyOpen": counts([r for r in results if r["id"] in BASELINE_OPEN]),
        },
        "sinceDecember16Witnesses": reviewed,
        "open": open_rows,
        "openByCode": dict(Counter(r["diagnostic"] or "(unclassified)" for r in open_rows)),
        "nativeRejections": rejected,
        "receipts": results,
    }


def file_hashes(binary, bins):
    return {"binary": digest(binary), "postgres": digest(bins / "postgres"), "witnesses": digest(WITNESSES),
            "defaultBridge": digest(DEFAULT_BRIDGE), "modesBridge": digest(MODES_BRIDGE),
            "checker": digest(Path(__file__))}


def validate_report(report, parser_sha, postgres_sha):
    """Reconstruct both populations and all counts from the per-input receipts."""
    rows, raw_hash = populations()
    observations = {}
    for row in report["receipts"]:
        require(re.fullmatch("[0-9a-f]{64}", row["typedSha256"]), "missing typed receipt")
        observations[row["id"]] = row["native"]
    for row in report["nativeRejections"]:
        require(row["id"] not in observations, "repeated native observation")
        observations[row["id"]] = row["sqlstate"]
    selected = accepted(rows, observations)
    hashes = {"binary": parser_sha, "postgres": postgres_sha, "witnesses": digest(WITNESSES),
              "defaultBridge": digest(DEFAULT_BRIDGE), "modesBridge": digest(MODES_BRIDGE),
              "checker": digest(Path(__file__)), "rawCorpus": raw_hash}
    rebuilt = summarize(rows, selected, observations, report["receipts"], hashes)
    require(rebuilt["passed"] and rebuilt == report, "inconsistent or incomplete static replay")
    return {key: value for key, value in rebuilt.items()
            if key not in ("receipts", "nativeRejections", "open", "openByCode")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True, help="Private PostgreSQL 16.15 binary directory")
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--report-json", type=Path, help="Write the complete report, including per-input receipts")
    args = parser.parse_args()
    require(args.jobs > 0, "positive --jobs required")
    binary = args.binary.resolve()
    bins = args.local_bin.resolve()
    hashes = file_hashes(binary, bins)
    rows, raw_hash = populations()
    with TemporaryDirectory(prefix="sqlean-fresh-static-") as tmp:
        observations, version = native_observations(bins, rows, Path(tmp))
        require(version == "160015", "PostgreSQL 16.15 required")
        selected = accepted(rows, observations)
        schema = Path(tmp) / "fresh-fragments.json"
        schema.write_text(json.dumps(FRAGMENT_SCHEMA, sort_keys=True))
        results = replay(binary, schema, selected, observations, args.jobs)
    require(hashes == file_hashes(binary, bins) and (rows, raw_hash) == populations(),
            "binary, PostgreSQL, bridge or inputs changed during replay")
    report = summarize(rows, selected, observations, results, {**hashes, "rawCorpus": raw_hash})
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("nativeRejections", "receipts", "open")},
                     sort_keys=True))
    if not report["passed"]:
        raise SystemExit("fresh static coverage failed: unresolved inputs or changed prior decisions")


if __name__ == "__main__":
    main()
