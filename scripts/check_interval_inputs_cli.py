#!/usr/bin/env python3
"""Check typed interval literal decisions against PostgreSQL 16.15 analysis."""
import argparse
from collections import Counter
from pathlib import Path

from check_assurance_cli import EXE
from check_extended_types_cli import prepare_inputs
from check_postgresql_cli import connection, run, sql_literal
from check_postgresql_raw_actions_cli import contract
from check_prepared_materialization_cli import canon


def inputs():
    for unit, limit in (("months", 2**31), ("days", 2**31), ("microseconds", 2**63)):
        for n in (-limit - 1, -limit, -limit + 1, limit - 1, limit):
            for ago in (False, True):
                ok = -limit <= n < limit and (not ago or n != -limit)
                yield f"{n} {unit}" + (" ago" if ago else ""), "00000" if ok else "22015"
    for number, unit, contribution in (
        ("1 week", "days", 7), ("0.1 month", "days", 3),
        ("0.5 weeks", "days", 3), ("1 yr", "months", 12),
        ("0.1 yrs", "months", 1), ("0.1 century", "months", 120),
        ("0.1 decade", "months", 12), ("0.1 millennium", "months", 1200),
        ("0.01 months", "microseconds", 25920000000),
        ("0.1 days", "microseconds", 8640000000),
    ):
        limit = 2**63 if unit == "microseconds" else 2**31
        for sign, edge in (("", limit - 1), ("-", limit)):
            for extra in (0, 1):
                left = sign + number
                right = f"{sign}{edge - contribution + extra} {unit}"
                for a, b in ((left, right), (right, left)):
                    overflow = "22008" if number == "1 yr" else "22015"
                    yield f"{a} {b}", overflow if extra else "00000"
    for value in ("178956971 years", "2147483647 years", "-2147483648 years",
                  "P178956971Y", "P1Y2147483647M"):
        yield value, "22008"
    for value in ("1 day 2 days", "10 milliseconds 20 ms", "3 seconds 1 second",
                  "1.5 seconds 2 milliseconds", "2 microseconds 1.5 seconds"):
        yield value, "22007"
    for value in ("P0Y", "P1Y2M3DT4H5M6S", "P.1Y", "P1.1Y", "P1.Y", "P2147483647D",
                  "P-2147483648D", "PT2562047788H54.775807S", "PT-2562047788H-54.775808S",
                  "1 second 2 milliseconds 3 microseconds", "1 year -12 months", "1 month 1 year",
                  "3 weeks 4 days ago", "1 year 2 mons 3 days 4 hours 5 minutes 6.7 seconds",
                  "9223372036854.775807 seconds", "-9223372036854.775808 seconds"):
        yield value, "00000"
    for value in ("P2147483648", "P-2147483649", "P1W2147483647D", "P-2147483648D-1W",
                  "P0.1Y2147483647M", "PT2562047789", "PT-2562047789",
                  "PT2562047788H54.775808S", "PT-2562047788H-54.775809S",
                  "P0.1DT2562047788H54.775807S", "9223372036854.775808 seconds",
                  "-9223372036854.775809 seconds", "1 century 2147483647 years"):
        yield value, "22015"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    originals = [("SELECT INTERVAL " + sql_literal(s), state) for s, state in inputs()]
    cases = originals + [(canon(args.binary, sql), state) for sql, state in originals]
    with connection(args) as pg:
        version = run([*pg, "-XqAt", "-c", "SHOW server_version_num"]).stdout.strip()
        assert version == "160015", version
        prepare_inputs(pg, cases)
    for sql, state in cases:
        report = contract(args.binary, sql)
        expected = ("valid", None) if state == "00000" else ("invalid", "postgresql." + state)
        assert (report["status"], report["code"]) == expected, (sql, expected, report)
    print(f"PASS: {len(originals)} source and {len(originals)} canonical interval inputs, "
          f"{dict(Counter(s for _, s in cases))}")


if __name__ == "__main__":
    main()
