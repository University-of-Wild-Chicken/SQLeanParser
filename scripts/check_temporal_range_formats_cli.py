#!/usr/bin/env python3
"""Compare temporal range conversion with PostgreSQL 16.15 Parse and Describe.

Zoned timestamps use explicit offsets, UTC or Z. None of the finite bounds
depends on the local time zone, a relative date or an application object.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_range_literal_cli import KINDS
from literal_input_pairs import replay

PRIOR = "c8e02279e8c654f785adde3fea7a03bfe57234f0e4244cc6e9ae1ed69323e206"
SOURCES = "8a0192a26b70b79af481c1e0cb2645cfd052c7792a975fc063d42cb4ba362b2a"
NATIVE = "cc9485725272b2e57454bf71947c63e275e083f9dff6b2e14e973b1ee0767db1"
BEFORE = "549594c65458e499d04b62ec30426953f31fb94e24d91ba6710f27f1cfc87970"
# The earlier parser decided four infinity comparisons and the three
# ranges with trailing input. BEFORE pins all prior reports in order.
DECIDED = {46, 47, 59, 106, 107, 174, 282}


def dates():
    # Compare each input to the leap day in an unambiguous
    # spelling. Reversing the order tests equality as well as precedence.
    pivot = "2024-02-29"
    for day in ("2024-2-9", "2024-2-29", "2024-3-1", "2023-2-29", "2024-13-1",
                "2024/02/28", "2024/2/29", "2024/03/01", "2024/4/31",
                "2024.059", "2024.060", "2024.061", "2024-060", "2024-366",
                "20240228", "20240229", "20240301", "19000229", "20000229"):
        yield f"[{day},{pivot}]"
        yield f"[{pivot},{day}]"
    for x, y in (("0002-12-31 BC", "0001-01-01 BC"), ("0001-12-31 BC", "0001-01-01"),
                 ("0001-2-29 BC", "0001-03-01 BC"), ("-infinity", "0001-01-01 BC"),
                 ("infinity", "5874897-12-31"), ("5874897/12/31", "infinity")):
        yield f"[{x},{y})"
        yield f"[{y},{x})"
    yield from ("[,5874897/12/31]", "(5874897/12/31,)", "(5874897/12/31,5874897-12-31]",
                '["2024/2/29","20240301")', "[{}2024-02-29,20240301)", "[2024-02-29x,)",
                "[2024-02-30+,)", "[2024/2/30,2024-01-01+)", "[2024-01-01+,2024/2/30)")


def timestamps(zoned):
    # In tsrange a numeric zone is parsed but does not shift the wall
    # clock. The same offset can reverse the ordering in tstzrange.
    pivot = "2024-02-29 00:00:00Z"
    for zone in ("Z", " UTC", "+00", "-01", "+0130", "-01:30", "+00:00:01",
                 "-00:00:01", "+15:59:59", "+16:00", "+00:60", "+00:00:60"):
        instant = "2024-2-29 00:00:00" + zone
        yield f"[{instant},{pivot}]"
        yield f"[{pivot},{instant}]"
    for day in ("2024-2-29", "2024/02/29", "2024.060", "20240229", "2023/2/29"):
        yield f"[{day}T00:00:00Z,{pivot})"
        yield f"[{pivot},{day} 00:00:00.000001 UTC)"
    for clock in ("23:59:59.999999", "23:59:59.9999999", "24:00:00", "24:00:00.000001",
                  "23:59:60", "23:60:00"):
        yield f"[2024-2-28 {clock}+00,{pivot})"
    yield from ("[0001-12-31 23:59:59+00 BC,0001-01-01 00:00:00+00)",
                "[0001-01-01 00:00:00+00,0001-12-31 23:59:59+00 BC)",
                "[-infinity,0001-01-01 00:00:00 UTC BC)",
                "[infinity,2024-2-29 00:00:00Z)",
                "[2024-02-29 00:00:00+00:00:01,2024-02-28 23:59:59.999999Z)",
                "[2024-02-29 00:00:00-00:00:01,2024-02-29 00:00:00.999999Z)",
                "[2024/02/30 25:00:00+16,)", "[2024/02/29 25:00:00+16,)",
                "[2024-02-29 12:00:00Z+,)", "[2024-02-29 12:00:00++00,)",
                "[2024/02/30 12:00:00Z,2024-02-29 12:00:00+16)",
                "[2024-02-29 12:00:00+16,2024/02/30 12:00:00Z)")
    if not zoned:
        yield from ("[2024/2/29 1:02:03,20240301)", "[2024-2-29,2024-02-28 24:00)")


def cases():
    for kind, spans, bad in (("date", dates(), "2024/2/30"), ("ts", timestamps(False), "2024/2/30 00:00:00Z"),
                            ("tstz", timestamps(True), "2024/2/29 00:00:00+16")):
        ordered = list(spans)
        for multi, oid in enumerate(KINDS[kind]):
            name = kind + ("multirange" if multi else "range")
            for i, bounds in enumerate(ordered):
                raw = "{empty, " + bounds + ", (,)}" if multi else bounds
                prefix = "pg_catalog." if i % 2 else ""
                yield name, oid, f"SELECT '{raw}'::{prefix}{name} AS v"
            # A range checks for trailing junk before input conversion.
            # A multirange converts an entire member before its separator.
            malformed = f"[{bad},)tail"
            raw = "{" + malformed + "}" if multi else malformed
            yield name, oid, f"SELECT '{raw}'::{name} AS v"


def earlier(i, _sql, report):
    if i in DECIDED:
        return report
    issue = dict(code="literal_input", message="This spelling requires additional PostgreSQL type input rules")
    return dict(assurance="declarative", profile="sqlean-basic-select-v0.37", evidence="none",
                status="unsupported", diagnostic=issue)


def run(args, path):
    return replay(args, path, driver=__file__, prior=PRIOR, items=list(cases()),
                  expected=(SOURCES, NATIVE, BEFORE), earlier=earlier,
                  transitions={"unchanged": 7, "unsupported/valid": 180, "unsupported/invalid": 149},
                  group=lambda name, sql: ("pg_catalog." in sql, " BC" in sql, "tail" in sql))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = run(opts, Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "temporal range queries,", report["assuranceChecks"], "direct checks,",
          report["transitionsPerProfile"])
