#!/usr/bin/env python3
"""Compare two public parsers on each PostgreSQL-accepted slice with an explicit table list."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_grammar_cli import COMMIT, require
from check_vendored_postgresql_cli import collect, digest


# Concatenated, sorted SQL SHA-256 values from PostgreSQL 16.15 raw parsing.
ACCEPTED = "ff43a5e83590127e31107be47dd1d30814398d2274112ca00af2ef27579acf7a"


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def population(report):
    data = json.loads(report.read_bytes())
    commit, _, sources, _ = collect()
    rows = {sha(r["sql"]): r for r in data["rows"] if r["native"] == "accepted"}
    require(commit == data["sourceCommit"] == COMMIT and data["nativeVersion"].startswith("160015|"),
            "Expected a pinned PostgreSQL 16.15 replay")
    require(len(rows) == 37385 and sha("".join(sorted(rows))) == ACCEPTED, "Changed accepted cohort")
    for row in rows.values():
        require(row["locations"] == [list(ref) for ref in sources[row["sql"]]], "Changed source locations")
    return rows


def decision(item):
    value = item["static"]
    require(value["status"] in {"valid", "invalid", "unsupported"}, value)
    return [value["status"], value.get("diagnostic", {}).get("code"),
            value.get("outputColumns"), value.get("outputCollations")]


def replay(binary, path, rows, workers):
    before = digest(binary)

    def batch(group):
        # The CLI checks every statement against the same snapshot. Check
        # the rendering against the isolated source replay to bind each
        # position. Re-run separately if a client boundary interferes.
        source = "\n;\n".join(r["sql"] for r in group)
        result = subprocess.run([binary, "--postgres-typed", "--schema", path], input=source,
                                text=True, capture_output=True, timeout=90)
        doc = json.loads(result.stdout) if not result.returncode else {}
        values = doc.get("statements", [])
        if (doc.get("contextMode") != "shared-snapshot" or len(values) != len(group) or
                any(v["canonical"] != r["canonical"] for r, v in zip(group, values))):
            require(len(group) > 1, ("could not replay a source slice", group[0]["locations"], result.stderr))
            split = len(group) // 2
            return batch(group[:split]) + batch(group[split:])
        return [decision(v) for v in values]

    entries = [rows[k] for k in sorted(rows)]
    groups = (entries[i:i+16] for i in range(0, len(entries), 16))
    with ThreadPoolExecutor(workers) as pool:
        values = [entry for completed in pool.map(batch, groups) for entry in completed]
    require(before == digest(binary), "Binary changed during replay")
    summary = {"parserSha256": before, "counts": Counter(v[0] for v in values),
               "decisionsSha256": sha(json.dumps(values, sort_keys=True, separators=(",", ":"))),
               "deferredByReason": Counter(v[1] for v in values if v[0] == "unsupported")}
    return summary, dict(zip(sorted(rows), values, strict=True))


def compare(rows, before, after):
    changes = []
    for key, old in before.items():
        new = after[key]
        if new == old:
            continue
        row = rows[key]
        # text.sql:15 was already rejected. PostgreSQL reports no matching
        # overload on both spellings. Keep this out of the deferral count.
        refined = (row["sql"] == "select length(42);" and row["canonical"] == 'SELECT "length"(42);'
                   and old == ["invalid", "function_signature", None, None]
                   and new == ["invalid", "postgresql.42883", None, None])
        require(refined or (old[0] == "unsupported" and new[0] in {"valid", "invalid"}),
                ("Changed decision, diagnostic or descriptor", row["locations"], old, new))
        source, line, *_ = row["locations"][0]
        changes.append({"sqlSha256": key, "canonicalSha256": sha(row["canonical"]), "source": source,
                        "line": line, "node": row["nativeNodeOrState"], "priorDiagnostic": old[1],
                        "status": new[0], "diagnostic": new[1], "columns": new[2], "collations": new[3]})
        if refined:
            changes[-1]["diagnosticRefinement"] = True
    return changes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--vendored-report", type=Path, default=Path(".lake/postgresql-vendored-statements.json"))
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    rows = population(args.vendored_report)
    schema = {"tables": []}
    with TemporaryDirectory(prefix="sqlean-table-list-") as temp:
        path = Path(temp) / "tables.json"
        path.write_text(json.dumps(schema))
        prior, before = replay(args.baseline, path, rows, args.workers)
        current, after = replay(args.binary, path, rows, args.workers)
    changes = compare(rows, before, after)
    report = {"schema": schema, "postgresCommit": COMMIT, "acceptedSha256": ACCEPTED, "inputs": len(rows),
              "prior": prior, "current": current, "unchanged": len(rows) - len(changes),
              "resolved": Counter(item["status"] for item in changes if not item.get("diagnosticRefinement")),
              "changes": changes}
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(len(rows), "accepted SQL slices with an explicit empty table list", prior["counts"],
          "to", current["counts"], "resolved", report["resolved"])


if __name__ == "__main__":
    main()
