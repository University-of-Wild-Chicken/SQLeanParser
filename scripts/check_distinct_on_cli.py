#!/usr/bin/env python3
"""Check the projected-output DISTINCT ON contract against PostgreSQL 16 analysis."""
import argparse
from collections import Counter
from dataclasses import dataclass

from check_assurance_cli import assert_report
from check_pagination_cli import replay
from check_postgresql_cli import connection, run
from check_set_order_sequences import native_script, validate_native


@dataclass(frozen=True)
class Case:
    sql: str
    status: str
    sqlstate: str
    labels: tuple = ()
    rows: tuple = ()
    profile: str | None = None


TARGETS = "1 AS x, 2 AS y, 3 AS z"
DATA = "a AS x, b AS y FROM (VALUES (1, 11), (1, 12), (2, 23), (2, 21)) AS v(a, b)"
CASES = [
    Case(f"SELECT DISTINCT ON (x) {TARGETS}", "valid", "00000", ("x", "y", "z")),
    Case(f"SELECT DISTINCT ON (x, y) {TARGETS} ORDER BY y", "valid", "00000", ("x", "y", "z")),
    Case(f"SELECT DISTINCT ON (2, 1, y) {TARGETS} ORDER BY x, y DESC, z", "valid", "00000", ("x", "y", "z")),
    Case(f"SELECT DISTINCT ON (x, 2) {TARGETS} ORDER BY 2, 1, 3", "valid", "00000", ("x", "y", "z")),
    Case(f"SELECT DISTINCT ON (x) {DATA} ORDER BY 1, y DESC", "valid", "00000", ("x", "y"), ("1|12", "2|23")),
    Case(f"SELECT DISTINCT ON (1) {DATA} ORDER BY x, 2", "valid", "00000", ("x", "y"), ("1|11", "2|21")),
    Case('SELECT DISTINCT ON ("Case") 1 AS "Case" ORDER BY 1', "valid", "00000", ("Case",)),
    Case(f"SELECT DISTINCT ON (x) {TARGETS} ORDER BY y, x", "invalid", "42P10"),
    Case(f"SELECT DISTINCT ON (x, y) {TARGETS} ORDER BY y, z", "invalid", "42P10"),
    Case(f"SELECT DISTINCT ON (x, y) {TARGETS} ORDER BY y, z, x", "invalid", "42P10"),
    # Two positions stay distinct even if the projected expressions are identical.
    Case("SELECT DISTINCT ON (a) 1 AS a, 1 AS b ORDER BY b", "invalid", "42P10"),
    Case("SELECT DISTINCT ON (1) 1 AS x FOR UPDATE", "invalid", "0A000"),
    Case(f"SELECT DISTINCT ON (a + 0) {DATA}", "unsupported", "00000"),
    Case(f"SELECT DISTINCT ON (x) {DATA} ORDER BY x, b + 1", "unsupported", "00000"),
    # PostgreSQL can merge ambiguous aliases when the expressions are equal.
    Case("SELECT DISTINCT ON (x) 1 AS x, 1 AS x", "valid", "00000", ("x", "x"),
         profile="sqlean-pg16-query-scopes-v0.1"),
    Case("SELECT DISTINCT ON (x) 1 AS x, 2 AS x", "invalid", "42702",
         profile="sqlean-pg16-query-scopes-v0.1"),
]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    target = p.add_mutually_exclusive_group(required=True)
    target.add_argument("--local-bin")
    target.add_argument("--dsn")
    p.add_argument("--psql")
    args = p.parse_args()
    rendered = []
    for case in CASES:
        canonical = replay("postgres", case.sql)["sql"]
        rendered.append(canonical)
        columns = tuple((label, "int32", False) for label in case.labels) if case.labels else None
        for sql in (case.sql, canonical):
            result = assert_report(["--assurance", "contract", sql], case.status, "contract", columns,
                                   profile=case.profile)
            if case.profile and case.status == "invalid":
                assert result["diagnostic"]["code"] == "postgresql." + case.sqlstate, (sql, result)

    records = [{"id": str(i), "sql": case.sql, "postgres_sqlstate": case.sqlstate,
                "postgres_columns": [(label, "integer") for label in case.labels] if case.labels else None}
               for i, case in enumerate(CASES)]
    script, expected = native_script(records, rendered)
    with connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version"]).stdout.strip()
        assert version.startswith("16."), version
        output = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=script)
        validate_native(output.stdout, expected)
        captures = 0
        for case, canonical in zip(CASES, rendered):
            if case.rows:
                for sql in (case.sql, canonical):
                    result = run([*psql, "-XAt", "-F", "|", "-c", sql]).stdout.splitlines()
                    assert tuple(result) == case.rows, (sql, result, case.rows)
                    captures += 1
    print(f"PASS: {len(CASES)} DISTINCT ON cases {dict(Counter(c.status for c in CASES))}; "
          f"{2 * len(CASES)} source/canonical contract and PostgreSQL {version} PREPARE results; "
          f"{2 * sum(bool(c.labels) for c in CASES)} native result descriptions; {captures} ordered row captures")


if __name__ == "__main__":
    main()
