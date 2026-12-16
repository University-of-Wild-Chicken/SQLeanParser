#!/usr/bin/env python3
"""Compare PL/pgSQL exception scopes, rethrows and handler flow with PostgreSQL 16."""
import argparse
import json
from pathlib import Path

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection
from check_procedure_call_cli import canonical, native


def declared(sql, expected, diagnostic=None):
    for tier in ["contract", "checked"]:
        status = {"valid": "checked", "invalid": "rejected"}.get(expected, expected) if tier == "checked" else expected
        check(sql, status, diagnostic, tier)


def check(sql, expected, diagnostic, tier):
    result = invoke(["--assurance", tier], stdin=sql)
    report = json.loads(result.stdout)
    assert (report["status"], result.returncode) == (expected, EXIT_CODES[expected]), (sql,report)
    if diagnostic:
        assert report["diagnostic"]["code"] == diagnostic, (sql, report)
    if expected == "valid":
        assert report["outputColumns"] == [] and report["evidence"] == "declarative-derivation"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    cases = [
        ("BEGIN PERFORM 1/0; EXCEPTION WHEN data_exception THEN ASSERT SQLSTATE = '22012'; END", "valid", None),
        ("BEGIN PERFORM 1/0; EXCEPTION WHEN SQLSTATE '22000' OR no_data_found THEN ASSERT SQLSTATE = '22012'; END", "valid", None),
        ("BEGIN RAISE EXCEPTION 'detail'; EXCEPTION WHEN OTHERS THEN ASSERT SQLERRM = 'detail'; END", "valid", None),
        ("BEGIN ASSERT FALSE; EXCEPTION WHEN OTHERS THEN RAISE EXCEPTION 'wrong match'; WHEN assert_failure THEN RETURN; END", "valid", None),
        ("BEGIN BEGIN RAISE EXCEPTION 'original'; EXCEPTION WHEN raise_exception THEN RAISE; END; "
         "EXCEPTION WHEN OTHERS THEN ASSERT SQLERRM = 'original'; ASSERT SQLSTATE = 'P0001'; END", "valid", None),
        ("BEGIN RAISE EXCEPTION 'ordinary'; EXCEPTION WHEN raise_exception THEN RAISE; WHEN OTHERS THEN RETURN; END", "valid", "P0001"),
        ("DECLARE sqlstate text := 'outer'; BEGIN BEGIN PERFORM 1/0; EXCEPTION WHEN OTHERS THEN "
         "ASSERT SQLSTATE = '22012'; END; ASSERT sqlstate = 'outer'; END", "valid", None),
        ("BEGIN NULL; EXCEPTION WHEN unknown_handler_name THEN NULL; END", "invalid", "42704"),
        ("BEGIN NULL; EXCEPTION WHEN SQLSTATE 'abc12' THEN NULL; END", "invalid", "42601"),
        ("BEGIN NULL; EXCEPTION WHEN OTHERS THEN SQLERRM := 'fail'; END", "invalid", "22005"),
        ("BEGIN RAISE; END", "invalid", "0Z002"),
        ("BEGIN RAISE; EXCEPTION WHEN OTHERS THEN NULL; END", "valid", None),
        ("BEGIN RAISE; EXCEPTION WHEN diagnostics_exception THEN ASSERT SQLSTATE = '0Z002'; END", "valid", None),
        ("BEGIN RAISE; EXCEPTION WHEN SQLSTATE '0Z000' THEN NULL; END", "valid", None),
        ("BEGIN RAISE; EXCEPTION WHEN division_by_zero OR SQLSTATE '0Z002' THEN NULL; END", "valid", None),
        ("BEGIN RAISE; EXCEPTION WHEN data_exception THEN RAISE; "
         "WHEN stacked_diagnostics_accessed_without_active_handler THEN NULL; END", "valid", None),
        ("BEGIN RAISE; EXCEPTION WHEN data_exception THEN NULL; END", "invalid", "0Z002"),
        ("BEGIN BEGIN RAISE; EXCEPTION WHEN data_exception THEN NULL; END; "
         "EXCEPTION WHEN OTHERS THEN ASSERT SQLSTATE = '0Z002'; END", "valid", None),
        ("BEGIN IF FALSE THEN RAISE; END IF; END", "valid", None),
        ("BEGIN IF NULL THEN RAISE; END IF; END", "valid", None),
        ("BEGIN IF TRUE THEN NULL; ELSE RAISE; END IF; END", "valid", None),
        ("BEGIN IF TRUE THEN RAISE; END IF; END", "invalid", "0Z002"),
        ("BEGIN IF NULL THEN NULL; ELSE RAISE; END IF; END", "invalid", "0Z002"),
        ("BEGIN IF FALSE THEN RAISE; END IF; RAISE; END", "invalid", "0Z002"),
        ("BEGIN PERFORM 1; NULL; RAISE; END", "invalid", "0Z002"),
        ("BEGIN PERFORM 1/0; RAISE; END", "unsupported", "22012"),
        ("DECLARE x text; BEGIN GET STACKED DIAGNOSTICS x = RETURNED_SQLSTATE; "
         "EXCEPTION WHEN diagnostics_exception THEN ASSERT SQLSTATE = '0Z002'; END", "valid", None),
        ("DECLARE x text; BEGIN IF FALSE THEN GET STACKED DIAGNOSTICS x = MESSAGE_TEXT; END IF; END",
         "valid", None),
        ("BEGIN IF FALSE THEN RAISE NOTICE '%%', 1; END IF; END", "invalid", "42601"),
    ]
    with connection(args) as psql:
        assert int(native(psql,"SHOW server_version_num")) // 10000 == 16
        for body, status, state in cases:
            sql = "DO $block$" + body + "$block$"
            for spelling in (sql, canonical(sql)):
                declared(spelling, status, "postgresql.0Z002" if state == "0Z002" else None)
                native(psql, spelling, state)
        functions = [
            ("BEGIN RETURN 1/0; EXCEPTION WHEN division_by_zero THEN RETURN 7; END", '7', None),
            ("BEGIN RETURN 1/0; EXCEPTION WHEN division_by_zero THEN NULL; END", None, '2F005'),
            ("BEGIN RETURN 1/0; EXCEPTION WHEN data_exception THEN NULL; WHEN division_by_zero THEN RETURN 9; END", None, '2F005'),
            ("BEGIN RETURN 1/0; EXCEPTION WHEN data_exception THEN RETURN 8; WHEN division_by_zero THEN NULL; END", '8', None),
            ("BEGIN PERFORM 1/0; EXCEPTION WHEN SQLSTATE '22000' THEN RETURN 9; WHEN OTHERS THEN NULL; END", '9', None),
            ("BEGIN PERFORM 1/0; EXCEPTION WHEN division_by_zero THEN NULL; WHEN OTHERS THEN RETURN 6; END", None, '2F005'),
            ("BEGIN RAISE; EXCEPTION WHEN OTHERS THEN NULL; END", None, '2F005'),
            ("BEGIN RAISE; EXCEPTION WHEN data_exception THEN NULL; WHEN diagnostics_exception THEN RETURN 4; END", '4', None),
            ("BEGIN RAISE; EXCEPTION WHEN data_exception THEN RETURN 7; END", None, '0Z002'),
        ]
        for body, result, state in functions:
            sql = "CREATE FUNCTION public.caught() RETURNS int LANGUAGE plpgsql AS $$" + body + "$$"
            for spelling in (sql, canonical(sql)):
                declared(spelling, "invalid" if state else "valid", "postgresql." + state if state else None)
                actual = native(psql, "BEGIN; " + spelling + "; SELECT public.caught(); ROLLBACK;", state)
                if result is not None:
                    assert actual == result, (sql, actual)
        for stmt in ["RETURN 1/1", "RETURN 3", "PERFORM 1"]:
            sql = ("CREATE FUNCTION public.caught() RETURNS int LANGUAGE plpgsql AS $$BEGIN " + stmt +
                   "; EXCEPTION WHEN division_by_zero THEN NULL; END$$")
            for spelling in (sql, canonical(sql)):
                declared(spelling, "unsupported")
        # Pinned assertion intentionally escapes OTHERS in PostgreSQL.
        rows = [json.loads(l) for l in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
        [record] = [r for r in rows if r["grammar_family"] == "DoStmt" and "unhandled assertion" in r["sql"]]
        assert record["sql"] == record["raw_sql"]
        for spelling in (record["sql"], canonical(record["sql"])):
            declared(spelling, "valid")
            native(psql, spelling, "P0004")
    print(f"Passed {len(cases)} original/canonical native handler pairs, {len(functions)} function pairs and three guards, "
          "and the unchanged upstream assertion that escapes OTHERS.")


if __name__ == "__main__":
    main()
