#!/usr/bin/env python3
"""Compare registration and body reports for the fixed closed-inventory sample."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "scripts"))
from check_signature_inventory_cli import (ENV, INDICES, MISSING, SOURCES, WITNESSES,
                                           checked_statement, code, corpus, digest, inspect, require)


def binary_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def direct(binary, schema, sql, tier):
    proc = subprocess.run([binary, "--assurance", tier, "--schema", schema],
                          input=sql, text=True, capture_output=True, timeout=60)
    row = json.loads(proc.stdout)
    require(not proc.stderr and proc.returncode == {
        "unsupported": 3, "valid": 0, "checked": 0, "invalid": 1, "rejected": 1,
    }[row["status"]], (proc.returncode, proc.stderr, row))
    creation = row.pop("creationAssurance", None)
    return (creation, row) if creation is not None else (row, None)


def compare(binaries, schema, case):
    i, sql = case
    before, after = [checked_statement(b, schema, sql) for b in binaries]
    old, new = [s.pop("static") for s in (before, after)]
    require(before == after and old["status"] == "unsupported", i)
    slot = inspect(new)
    require(old.get("bodyAssurance") == new.get("bodyAssurance"), (i, "typed body changed"))
    lang = "plpgsql" if "bodyAssurance" in new else "sql"
    contract = dict(new)
    expected_body = contract.pop("bodyAssurance", None)
    traces = []
    for spelling in (sql, after["canonical"]):
        for tier in ("contract", "checked"):
            a, b = [direct(p, schema, spelling, tier) for p in binaries]
            expected = "invalid" if tier == "contract" else "rejected"
            require(b[0]["status"] == expected and code(b[0]) == MISSING and
                    b[0]["signatureRefusal"] == new["signatureRefusal"] and
                    b[0]["stage"] == lang + "-creation", (i, tier, b))
            if tier == "contract":
                require(b == (contract, expected_body), (i, "typed and direct views disagree", b))
            require(a[1] == b[1] and (b[1] is not None) == (lang == "plpgsql"),
                    (i, tier, "body drift"))
            traces.append((a, b))
    require(traces[:2] == traces[2:], (i, "canonical result changed"))
    return ((i, sql, after["canonical"]), lang, slot["site"], new["signatureRefusal"],
            traces[1][0][0]["status"], digest(traces))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for field in ("baseline", "binary", "report-json"):
        ap.add_argument("--" + field, required=True, type=Path)
    args = ap.parse_args()
    binaries = [args.baseline, args.binary]
    hashes = list(map(binary_hash, binaries))
    texts = corpus()
    cases = [(i, texts[i]) for i in map(int, INDICES.split())]
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=2) as pool:
        schema = Path(tmp) / "schema.json"
        schema.write_text(json.dumps(ENV))
        rows = list(pool.map(lambda case: compare(binaries, schema, case), cases))
    require(hashes == list(map(binary_hash, binaries)), "binary changed")
    names, langs, sites, reports, checked, traces = zip(*rows, strict=True)
    require(len(rows) == 102 and digest(names) == SOURCES and digest(reports) == WITNESSES,
            "source or missing type changed")
    result = dict(priorSha256=hashes[0], currentSha256=hashes[1], schema=ENV,
                  declarations=Counter(langs), missingType=Counter(sites),
                  priorContract={"unsupported": len(rows)}, currentContract={"invalid": len(rows)},
                  priorChecked=Counter(checked), currentChecked={"rejected": len(rows)},
                  preservedPlpgsqlBodyReports=langs.count("plpgsql"),
                  sqlPairsSha256=SOURCES, missingSlotsSha256=WITNESSES, directReportsSha256=digest(traces))
    args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Verified", len(rows), "routine signatures in both assurance modes", Counter(checked))


if __name__ == "__main__":
    main()
