#!/usr/bin/env python3
"""Gate the two standalone catalog profiles against the pinned PG16 extension audit."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path

from audit_postgresql_extension_statements import FILES
from check_assurance_cli import EXE
from check_initial_extension_lookup_cli import BASE, INDEX
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest

MODES = ("default", "explicit")
# Seven upgrade-script DO blocks now retain comma-separated FROM items.
# Pin the exact source, ordinal and old/new spelling hashes against the index.
JOIN_LIST_CHANGES = "2f3dfdd8f60eb3effe490dc4a473953fcd5aed6f5e14c2f1c9fc4fe10c70859a"


def check(report, binary):
    require(report["binarySha256"] == digest(binary) and report["inventorySha256"] == FILES
            and fingerprint(report["files"]) == FILES and report["postgresCommit"] == COMMIT
            and report["version"].startswith("160015|"), "wrong parser or server inventory")
    rows = report["rows"]
    require(len(rows) == report["rowsTotal"] == report["accepted"] == 3121
            and fingerprint(rows) == report["rowsSha256"], "incomplete extension audit")
    require(digest(INDEX) == BASE, "previous occurrence index changed")
    with INDEX.open() as f:
        before = list(csv.DictReader(f, delimiter="\t"))
    resolved = {m: Counter() for m in MODES}
    changes = []
    for prior, row in zip(before, rows, strict=True):
        key = (row["source"], row["ordinal"])
        require(all(str(row[k]) == prior[k] for k in ("source", "ordinal", "line", "startChar", "endChar",
                    "sqlSha256", "nodeOrState", "declarationLanguage", "sameRawTree")), key)
        if prior["canonicalSha256"] != row["canonicalSha256"]:
            changes.append((*key, prior["canonicalSha256"], row["canonicalSha256"]))
        require(row["native"] == row["nativeCanonical"] == "accepted"
                and row["syntax"] == row["canonicalSyntax"] == "typed"
                and row["nodeOrState"] == row["canonicalNodeOrState"] and row["sameAst"] and row["fixedPoint"], key)
        for mode in MODES:
            require(row[mode] in ("valid", "invalid") and row[mode + "Body"] != "unsupported"
                    and all(row[mode + k] == row[mode + "Rendered" + k] for k in ("", "Reason", "Body")),
                    (key, mode, row[mode + "Reason"]))
            if prior[mode] == "unsupported":
                resolved[mode][row[mode]] += 1
            else:
                require(all(prior[mode + k] == row[mode + k] for k in ("", "Reason")),
                        (key, mode, prior[mode + "Reason"], row[mode + "Reason"]))
    require(len(changes) == 7 and fingerprint(changes) == JOIN_LIST_CHANGES, "extension renderings changed")
    for mode in MODES:
        counts = Counter(r[mode] for r in rows)
        require(counts == report["summary"][mode] and report["unsupported"][mode]["occurrences"] == 0, mode)
        print(mode, "totals", dict(counts), "new decisions", dict(resolved[mode]))
    return resolved


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    check(json.loads(args.report_json.read_bytes()), args.binary)
