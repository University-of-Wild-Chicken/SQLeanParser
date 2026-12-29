#!/usr/bin/env python3
"""Compare grouped assignments in direct and wrapped PostgreSQL 16.15 commands."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

import psycopg

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "scripts/check_initial_database_transitions_cli.py").is_file())
sys.path.insert(0, str(ROOT / "scripts"))

from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require, strict_json

SETUP = [
    "CREATE TYPE cell AS (x int)",
    "CREATE TABLE dst(id int PRIMARY KEY, c cell, a cell[])",
    "INSERT INTO dst(id) VALUES (1)",
]
COMMANDS = {
    "update": "UPDATE dst SET ",
    "upsert": "INSERT INTO dst(id) VALUES (1) ON CONFLICT(id) DO UPDATE SET ",
    "withUpsert": "WITH v(i) AS (VALUES (1)) INSERT INTO dst(id) SELECT i FROM v WHERE true ON CONFLICT(id) DO UPDATE SET ",
}
WRITES = {
    "wholeColumns": "c = ROW(2), a = ARRAY[ROW(3)::cell]",
    "separateFields": "c.x=2, a[1].x=3",
    "groupRow": "(c.x,a[1].x) = ROW(2,3)",
    "groupSelect": "(c.x,a[1].x) = (SELECT 2,3)",
}
WRAPPERS = {
    "direct": "{}",
    "prepare": "PREPARE grouped_probe AS {}",
    "explain": "EXPLAIN (COSTS OFF) {}",
    "copy": "COPY ({}) TO STDOUT",
}


def cases():
    for command, start in COMMANDS.items():
        for assignment, writes in WRITES.items():
            body = start + writes + " RETURNING (c).x,(a[1]).x"
            for wrapper, template in WRAPPERS.items():
                yield dict(command=command, assignment=assignment, wrapper=wrapper, sql=template.format(body))


def native(db, wrapper, sql):
    """Execute one statement and observe RETURNING, COPY output or a plan."""
    require(";" not in sql.removesuffix(";"), sql)
    try:
        with db.transaction(force_rollback=True):
            if wrapper == "copy":
                require(re.fullmatch(r"COPY\s*\(.+\)\s+TO\s+STDOUT;?", sql, re.I | re.S), sql)
                with db.cursor().copy(sql) as transfer:
                    payload = b"".join(bytes(chunk) for chunk in transfer)
                require(payload == b"2\t3\n", (sql, payload))
            else:
                cursor = db.execute(sql, prepare=True)
                if wrapper == "prepare":
                    cursor = db.execute("EXECUTE grouped_probe")
                if wrapper == "explain":
                    require(cursor.fetchall(), sql)
                else:
                    require(cursor.fetchall() == [(2, 3)], sql)
            stored = db.execute("SELECT (c).x,(a[1]).x FROM dst").fetchall()
            require(stored == ([(None, None)] if wrapper == "explain" else [(2, 3)]), (sql, stored))
        return "00000"
    except psycopg.Error as e:
        return e.sqlstate
    finally:
        # Named SQL plans outlive a rolled-back transaction.
        if wrapper == "prepare" and db.execute(
                "SELECT 1 FROM pg_prepared_statements WHERE name='grouped_probe'").fetchone():
            db.execute("DEALLOCATE grouped_probe")


def typed(binary, sql):
    proc = subprocess.run([binary, "--postgres-typed"], input=sql, text=True, capture_output=True, timeout=30)
    require(proc.returncode in (0, 1, 3, 4) and not proc.stderr, (sql, proc.stderr))
    report = strict_json(proc.stdout)
    require((report["status"] == "typed") == (proc.returncode == 0), report)
    if proc.returncode:
        return {"status": report["status"], "exit": proc.returncode, "diagnostic": report.get("diagnostic")}
    item, = report["statements"]
    return {"status": "typed", "canonical": item["canonical"], "ast": item["ast"]}


def evaluate(db, binary, case):
    row = typed(binary, case["sql"])
    if row["status"] != "typed":
        return row
    canonical = row["canonical"]
    rendered = typed(binary, canonical)
    state = native(db, case["wrapper"], canonical)
    return dict(status="typed", canonical=canonical, roundTrip=row == rendered, canonicalNative=state)


def compare(binaries, bins):
    def identities():
        return {key: sha256(p.read_bytes()).hexdigest() for key, p in binaries.items()}

    before = identities()
    rows = []
    with local_cluster(bins.resolve()) as db, db.transaction(force_rollback=True):
        version = db.info.server_version
        require(version == 160015, version)
        for text in SETUP:
            db.execute(text, prepare=True)
        for row in cases():
            row["native"] = native(db, row["wrapper"], row["sql"])
            for key, binary in binaries.items():
                row[key] = evaluate(db, binary, row)
            rows.append(row)
    require(identities() == before, "parser changed during replay")
    ok = [row for row in rows if row["native"] == "00000"]
    counts = {k: dict(Counter(r[k]["status"] for r in ok)) for k in binaries}
    replay = {k: sum(r[k].get("roundTrip", False) and r[k]["canonicalNative"] == "00000" for r in ok)
              for k in binaries}
    return {
        "scope": "Three commands by four assignment forms by four wrappers. Only native successes enter typed counts. No static verdict is scored.",
        "serverVersionNum": version, "nativeSetup": SETUP,
        "nativeMode": "Rollback per spelling. Direct and executed PREPARE return (2,3). COPY streams 2, tab, 3, newline. EXPLAIN plans without changing the row.",
        "binarySha256": before, "probeSha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "nativeCounts": dict(Counter(row["native"] for row in rows)),
        "typedCounts": counts, "canonicalNativeRoundTrips": replay, "cases": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("--prior", "--first", "--local-bin", "--output"):
        parser.add_argument(name, type=Path, required=True)
    args = parser.parse_args()
    result = compare({"prior": args.prior.resolve(), "first": args.first.resolve()}, args.local_bin)
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(result["nativeCounts"], result["typedCounts"], result["canonicalNativeRoundTrips"])


if __name__ == "__main__":
    main()
