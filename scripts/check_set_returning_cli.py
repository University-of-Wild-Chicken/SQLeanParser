#!/usr/bin/env python3
"""Check target-list UNNEST placement, element metadata, and result rows on PostgreSQL 16."""
import argparse
from dataclasses import dataclass

from check_assurance_cli import EXIT_CODES, invoke
from initial_catalog_calls import CALL_CONTEXT_PROFILE
from check_postgresql_cli import connection, run, sql_literal
from check_postgresql_grammar_cli import require, strict_json

PROFILE = "sqlean-pg16-set-returning-select-v0.1"


@dataclass(frozen=True)
class Case:
    sql: str
    # Name, SQLean type, nullable, collation, PostgreSQL wire type.
    columns: tuple = ()
    rows: tuple = ()
    status: str = "valid"
    state: str = "00000"
    profile: str = PROFILE


INT = ("unnest", "int32", True, None, "integer")
CASES = [
    Case("SELECT unnest(ARRAY[1,2]), pg_catalog.unnest(ARRAY['a']::varchar(3)[]) AS label",
         (INT, ("label", "varchar", True, "default", "character varying")), ("1|a", "2|")),
    Case("SELECT 1 AS id, unnest(ARRAY[2]::numeric(7,2)[]) AS value",
         (("id", "int32", False, None, "integer"), ("value", "numeric", True, None, "numeric")), ("1|2.00",)),
    Case("SELECT unnest(NULL::integer[])", (INT,), ()),
    Case("SELECT unnest(ARRAY[]::integer[])", (INT,), ()),
    Case("SELECT unnest(ARRAY[NULL,2])", (INT,), ("", "2")),
    Case('SELECT unnest(ARRAY[\'a\',\'b\'] COLLATE "C") AS value',
         (("value", "text", True, "C", "text"),), ("a", "b")),
    Case("SELECT e.id, unnest(ARRAY[e.id, e.id+1]) FROM (VALUES (2),(9)) AS e(id) WHERE e.id>2",
         (("id", "int32", False, None, "integer"), INT), ("9|9", "9|10")),
    Case("SELECT unnest(1)", status="invalid", state="42883", profile="sqlean-pg16-initial-scalar-call-v0.1"),
    Case("SELECT unnest(ARRAY[1],ARRAY[2])", status="invalid", state="42883",
         profile="sqlean-pg16-query-scopes-v0.1"),
    Case("SELECT unnest(ARRAY[1]) WHERE unnest(ARRAY[true])", status="invalid", state="0A000",
         profile=CALL_CONTEXT_PROFILE),
    Case("SELECT unnest(ARRAY[1]) ORDER BY 1", (INT,), ("1",), profile="sqlean-pg16-query-scopes-v0.1"),
]


def check(psql, case):
    rendered = invoke(["--postgres"], stdin=case.sql)
    require(rendered.returncode == 0 and not rendered.stderr, (case.sql, rendered.stderr))
    for sql in [case.sql, rendered.stdout.strip()]:
        actual = invoke(["--assurance", "contract"], stdin=sql)
        result = strict_json(actual.stdout)
        require(not actual.stderr and actual.returncode == EXIT_CODES[case.status]
                and result["status"] == case.status and result["profile"] == case.profile, (sql, result))
        if case.status == "invalid":
            require(result["diagnostic"]["code"] == "postgresql." + case.state, (sql, result))
        commands = ["BEGIN;", "CREATE FUNCTION pg_temp.prepare_state(q text) RETURNS text LANGUAGE plpgsql "
                    "AS $$BEGIN EXECUTE q; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END$$;",
                    "SELECT pg_temp.prepare_state(" + sql_literal("PREPARE checked AS " + sql) + ");"]
        expected = [case.state]
        if case.status == "valid":
            require(result["evidence"] == "declarative-derivation" and result["outputColumns"] == [
                {"name": n, "type": t, "nullable": b} for n, t, b, _, _ in case.columns]
                and result["outputCollations"] == [c for _, _, _, c, _ in case.columns], (sql, result))
            commands += ["EXECUTE checked", "\\gdesc", "EXECUTE checked;"]
            expected += [n + "|" + t for n, _, _, _, t in case.columns] + list(case.rows)
        commands.append("ROLLBACK;")
        lines = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(commands)).stdout.splitlines()
        require(lines == expected, (sql, lines, expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as psql:
        version = int(run([*psql, "-XAtc", "SHOW server_version_num"]).stdout)
        require(160000 <= version < 170000, "PostgreSQL 16 required")
        for case in CASES:
            check(psql, case)
    print(f"PASS: {len(CASES)} UNNEST cases, {2*len(CASES)} original/canonical checks on PostgreSQL {version}")


if __name__ == "__main__":
    main()
