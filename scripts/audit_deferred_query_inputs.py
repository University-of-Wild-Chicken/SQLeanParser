#!/usr/bin/env python3
"""Observe the remaining literal queries under PostgreSQL 16.15 Parse and Describe.

Recover each query from the whole script so identical substrings or semicolons
in quoted text cannot change its identity. Never Bind or Execute these inputs.
"""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path

from audit_cli_literal_contexts import sources
from check_assurance_cli import EXE
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_postgresql_typed_script_cli import typed

BASE = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-27-parameters-and-catalog"
INDEX = "c3f124a4f98685dce625ad70ff2c690392d80b355bc2a3fab3407c913868ce09"
DEFERRED = "3398f5a8b977c3e9291dbffab57f2749ce64f70a9f406a424f1ac78954eb93c2"
INPUTS = "fa5d28a95d861cdc62f6576012d797bc2ff13dcead96a8531f2e0e36ad33e9c3"


def queries(binary):
    index, deferred = BASE / "literal-contexts.tsv", BASE / "literal-contexts-deferred.tsv"
    require(digest(index) == INDEX and digest(deferred) == DEFERRED, "changed script or deferred inventory")
    scripts = {sha(sql): sql for sql in sources(index)[0]}
    groups = defaultdict(list)
    with deferred.open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            groups[row["sqlSha256"]].append(row)
    pairs = []
    for key, rows in groups.items():
        doc = typed(binary, scripts[key])
        require(doc["status"] == "typed", ("script not typed", key))
        for row in rows:
            ordinal = int(row["ordinal"])
            require(1 <= ordinal <= len(doc["statements"]), (key, ordinal))
            item = doc["statements"][ordinal - 1]
            require(sha(item["source"]) == row["statementSha256"] and
                    fingerprint(item["ast"]) == row["astSha256"] and
                    sha(item["canonical"]) == row["canonicalSha256"], ("statement drift", key, ordinal))
            if "query" in item["ast"]:
                pairs.append((f"{key}:{ordinal}", item["source"], item["canonical"]))
    pairs.sort()
    require(len(pairs) == 134 and fingerprint(pairs) == INPUTS, "changed query population")
    return pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    pairs = queries(args.binary)
    records = []
    with local_cluster(args.local_bin) as db:
        for key, source, canonical in pairs:
            state, fields = describe(db, source)
            rendered = describe(db, canonical)
            records.append(dict(occurrence=key, source=source, canonical=canonical,
                                sqlstate=state, fields=fields, renderedSqlstate=rendered[0],
                                renderedFields=rendered[1]))
    states = Counter(r["sqlstate"] for r in records)
    differences = [r["occurrence"] for r in records
                   if (r["sqlstate"], r["fields"]) != (r["renderedSqlstate"], r["renderedFields"])]
    report = dict(driverSha256=digest(Path(__file__)), binarySha256=digest(args.binary),
                  postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                  indexSha256=INDEX, deferredSha256=DEFERRED, inputsSha256=INPUTS,
                  nativeStates=states, differences=differences, records=records)
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(len(records), "query pairs,", len(differences), "rendered differences,", dict(states))


if __name__ == "__main__":
    main()
