#!/usr/bin/env python3
"""Compare direct INSERT with the INSERT arm of MERGE on PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "scripts/check_initial_database_transitions_cli.py").is_file())
sys.path.insert(0, str(ROOT / "scripts"))

from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require


SETUP = [
    "CREATE TYPE cell AS (x int)",
    "CREATE TABLE demo (arr int[], c cell, a cell[])",
    "CREATE TABLE src (n int)",
    "INSERT INTO src VALUES (3)",
]
PREFIX = "MERGE INTO demo USING src ON false WHEN NOT MATCHED THEN INSERT"
CASES = [
    ("arr", "ARRAY[3]", "arr[1]"),
    ("c", "ROW(3)", "(c).x"),
    ("a", "ARRAY[ROW(3)::cell]", "(a[1]).x"),
    ("arr[1]", "3", "arr[1]"),
    ("c.x", "3", "(c).x"),
    ("a[1].x", "3", "(a[1]).x"),
]


def native(db, text, projection):
    with db.transaction(force_rollback=True):
        require(db.execute(text, prepare=True).rowcount == 1, text)
        require(db.execute("SELECT " + projection + " FROM demo").fetchall() == [(3,)], text)


def evaluate(db, binary, text, projection, family):
    def run(flag, source):
        proc = subprocess.run([binary, flag], input=source, text=True, capture_output=True, timeout=30)
        require(proc.returncode in (0, 3) and not proc.stderr, (source, proc.stderr))
        return proc.returncode, json.loads(proc.stdout)

    status, raw = run("--postgres-grammar", text)
    require(status == 0 and raw["status"] == "grammar-accepted" and raw["sql"] == text and
            raw["statementFamilies"] == [family] and raw["postgresqlCommit"] == COMMIT, raw)
    status, report = run("--postgres-typed", text)
    if status == 3:
        require(report["status"] == "typed-unavailable", report)
        return {"status": report["status"], "diagnostic": report["diagnostic"]}
    require(report["status"] == "typed", report)
    item, = report["statements"]
    native(db, item["canonical"], projection)
    status, rendered = run("--postgres-typed", item["canonical"])
    require(status == 0 and rendered["status"] == "typed", rendered)
    second, = rendered["statements"]
    require(item["canonical"] == second["canonical"] and item["ast"] == second["ast"], text)
    return {"status": "typed", "roundTrip": True, "canonical": item["canonical"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("--prior", "--first", "--local-bin", "--output"):
        parser.add_argument(name, type=Path, required=True)
    args = parser.parse_args()
    binaries = {"prior": args.prior.resolve(), "first": args.first.resolve()}

    def ids():
        return {key: sha256(p.read_bytes()).hexdigest() for key, p in binaries.items()}

    identities = ids()
    rows = []
    with local_cluster(args.local_bin.resolve()) as db, db.transaction(force_rollback=True):
        version = db.info.server_version
        require(version == 160015, version)
        for cmd in SETUP:
            db.execute(cmd, prepare=True)
        for target, value, projection in CASES:
            for family, head in [("InsertStmt", "INSERT INTO demo"), ("MergeStmt", PREFIX)]:
                text = f"{head} ({target}) VALUES ({value})"
                native(db, text, projection)
                row = {"sql": text, "target": target, "family": family, "native": "00000",
                       "projection": projection, "observed": 3, "grammar": "grammar-accepted"}
                for key, binary in binaries.items():
                    row[key] = evaluate(db, binary, text, projection, family)
                rows.append(row)
    require(ids() == identities, "parser changed during replay")
    counts = {key: dict(Counter(row[key]["status"] for row in rows)) for key in binaries}
    result = {
        "scope": "Six targets repeated in direct INSERT and MERGE. No static verdict is scored.",
        "serverVersionNum": version, "postgresqlCommit": COMMIT, "nativeSetup": SETUP,
        "nativeMode": "Execute each source and available rendering separately, read the stored value and roll back.",
        "binarySha256": identities, "probeSha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "typedCounts": counts, "cases": rows,
    }
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(counts)


if __name__ == "__main__":
    main()
