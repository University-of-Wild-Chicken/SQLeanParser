#!/usr/bin/env python3
"""Compare bounded EXPLAIN options, result descriptions and child checks to PostgreSQL 16."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import BASIC_SCHEMA, EXIT_CODES, invoke
from check_postgresql_cli import connection, run, sql_literal, table_setup
from check_postgresql_grammar_cli import require, strict_json
from check_postgresql_raw_actions_cli import compile_oracle


@dataclass(frozen=True)
class Case:
    sql: str
    status: str = "valid"
    sqlstate: str = "00000"
    result_type: str = "text"


def cases():
    defaults = [
        "", "VERBOSE", "ANALYZE", "ANALYSE VERBOSE", "(BUFFERS)",
        "(ANALYZE, WAL, TIMING, VERBOSE, BUFFERS, SETTINGS, COSTS, SUMMARY)",
        "(ANALYZE false, TIMING OFF, WAL false, BUFFERS ON)",
        "(GENERIC_PLAN TRUE)", "(GENERIC_PLAN, GENERIC_PLAN FALSE, ANALYZE)",
        "(TIMING, TIMING FALSE)", "(WAL, WAL OFF)", "(ANALYZE, ANALYZE FALSE, BUFFERS)",
    ]
    return [
        *(Case("EXPLAIN " + options + " SELECT 1") for options in defaults),
        Case("EXPLAIN (FORMAT YAML) SELECT 1"),
        Case("EXPLAIN (FORMAT XML) SELECT 1", result_type="xml"),
        Case("EXPLAIN (FORMAT JSON) SELECT 1", result_type="json"),
        Case("EXPLAIN (FORMAT JSON, FORMAT TEXT) SELECT 1"),
        Case("EXPLAIN (FORMAT XML, FORMAT JSON) SELECT 1", result_type="json"),
        Case("EXPLAIN (TIMING) SELECT 1", "invalid", "22023"),
        Case("EXPLAIN (WAL) SELECT 1", "invalid", "22023"),
        Case("EXPLAIN (ANALYZE, ANALYZE OFF, WAL) SELECT 1", "invalid", "22023"),
        Case("EXPLAIN (ANALYZE, GENERIC_PLAN) SELECT 1", "invalid", "22023"),
        Case("EXPLAIN (FORMAT JSON) SELECT absent FROM users", "invalid", "42703"),
        Case("EXPLAIN SELECT city FROM users GROUP BY city"),
        Case("EXPLAIN SELECT city,COUNT(*) FROM users GROUP BY city HAVING COUNT(*) > 1"),
        Case("EXPLAIN SELECT ROW_NUMBER() OVER (ORDER BY id) FROM users"),
        Case("EXPLAIN (FORMAT XML) SELECT unnest(ARRAY[1,2])", result_type="xml"),
        Case("EXPLAIN SELECT id FROM users u WHERE EXISTS (SELECT 1 FROM flags f WHERE f.id=u.id)"),
        Case("EXPLAIN SELECT city,age FROM users GROUP BY city","unsupported","42803"),
        Case("EXPLAIN (FORMAT 'JSON') SELECT 1","invalid","22023"),
        Case("EXPLAIN (FORMAT) SELECT 1","invalid","42601"),
        Case("EXPLAIN (COSTS 1.0) SELECT 1","invalid","42601"),
        Case("EXPLAIN (FORMAT JSON) VALUES (1), (2)", result_type="json"),
        Case("EXPLAIN WITH c AS (SELECT 1 AS x) SELECT x FROM c"),
        Case("EXPLAIN SELECT 1 UNION ALL SELECT 2"),
        Case("EXPLAIN (FORMAT teapot, FORMAT TEXT) SELECT 1", "invalid", "22023"),
        Case("EXPLAIN (COSTS 2) SELECT 1", "invalid", "42601"),
        Case("EXPLAIN (COSTS '0') SELECT 1", "invalid", "42601"),
        Case("EXPLAIN (COSTS yes, COSTS on) SELECT 1", "invalid", "42601"),
        Case("EXPLAIN (nosuchoption) SELECT 1", "invalid", "42601"),
    ]


def check_static(case):
    proc = invoke(["--assurance", "contract", "--schema", str(BASIC_SCHEMA)], stdin=case.sql)
    if case.status == "parse-error":
        require(proc.returncode == 1 and not proc.stdout and proc.stderr.startswith("parse error: "),
                f"{case.sql}: expected a positioned parse error")
        return
    report = strict_json(proc.stdout)
    require(not proc.stderr and proc.returncode == EXIT_CODES[case.status]
            and report["profile"] == "sqlean-pg16-explain-v0.1" and report["assurance"] == "declarative"
            and report["status"] == case.status, f"{case.sql}: {report}")
    if case.status == "valid":
        require(report["evidence"] == "declarative-derivation" and report["typePrecision"] == "exact"
                and report["outputColumns"] == [{"name": "QUERY PLAN", "type": case.result_type, "nullable": False}]
                and report["outputCollations"] == ["default" if case.result_type == "text" else None],
                f"{case.sql}: {report}")
    else:
        require(report["evidence"] == "none" and report["diagnostic"]["code"] and
                "outputColumns" not in report, f"{case.sql}: {report}")


def native(psql, rows):
    commands = ["BEGIN;", "CREATE SCHEMA sqlean_explain;", "SET LOCAL search_path=sqlean_explain,pg_catalog;",
                "SET LOCAL statement_timeout='5s';", *table_setup(json.loads(BASIC_SCHEMA.read_text()), False),
                "CREATE FUNCTION pg_temp.explain_state(q text) RETURNS text LANGUAGE plpgsql AS $$ "
                "BEGIN EXECUTE q; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;"]
    expected = []
    for i, case in enumerate(rows):
        tag = f"explain-{i}"
        commands += ["SAVEPOINT test_row;", "\\echo " + tag,
                     "SELECT pg_temp.explain_state(" + sql_literal(case.sql) + ");"]
        expected += [tag, case.sqlstate]
        if case.status == "valid":
            # Describe the utility itself. EXPLAIN cannot be the body of a SQL PREPARE.
            commands += [case.sql.rstrip(";"), "\\gdesc"]
            expected.append("QUERY PLAN|" + case.result_type)
        commands.append("ROLLBACK TO SAVEPOINT test_row;")
    commands.append("ROLLBACK;")
    output = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(commands)).stdout.splitlines()
    require(output == expected, f"native EXPLAIN mismatch: "
            f"{[(a, b) for a, b in zip(output, expected) if a != b][:3]} ({len(output)} / {len(expected)} lines)")


def compare_option_trees(psql, binaries, rows):
    # Hold the child fixed so native equal() compares the complete ordered
    # option list independently of any SELECT printing conventions.
    cases = [r.sql for r in rows if r.sql.upper().endswith(" SELECT 1")]
    cases.extend("EXPLAIN (COSTS " + value + ") SELECT 1" for value in
                 ("0", "1", "-1", "OFF", "ON", "'OFF'", "'tRuE'", "'FALSE'"))
    with TemporaryDirectory() as tmp:
        library = compile_oracle(binaries, Path(tmp))
        commands = ["CREATE FUNCTION pg_temp.same_options(text,text) RETURNS bool AS " +
                    sql_literal(str(library)) + ", 'sqlean_raw_statement_equal' LANGUAGE C STRICT;"]
        for source in cases:
            proc = invoke(["--postgres"], stdin=source)
            require(proc.returncode == 0, (source, proc.stderr))
            commands.append("SELECT pg_temp.same_options(" + sql_literal(source) + "," + sql_literal(proc.stdout) + ");")
        output = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(commands)).stdout.splitlines()
    require(len(output) == len(cases) and all(row == "t" for row in output),
            [(sql, result) for sql, result in zip(cases, output) if result != "t"])
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    rows = cases()
    for case in rows:
        check_static(case)
    with connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version_num"]).stdout.strip()
        require(160000 <= int(version) < 170000, "PostgreSQL 16 required")
        native(psql, rows)
        checked_options = compare_option_trees(psql, Path(args.local_bin).resolve(), rows)
    print(f"PASS: {len(rows)} EXPLAIN cases on PostgreSQL {version}, "
          f"{dict(Counter(case.status for case in rows))}, {checked_options} equal native option trees")


if __name__ == "__main__":
    main()
