#!/usr/bin/env python3
"""Compare PL/pgSQL exception scopes, rethrows and handler flow with PostgreSQL 16."""
import argparse
import json
from pathlib import Path

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection
from check_procedure_call_cli import canonical, native


def declared(sql, expected):
    result = invoke(["--assurance", "contract"], stdin=sql)
    report = json.loads(result.stdout)
    assert (report["status"], result.returncode) == (expected, EXIT_CODES[expected]), (sql,report)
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
        ("BEGIN RAISE; END", "unsupported", "0Z002"),
        ("BEGIN IF FALSE THEN RAISE; END IF; END", "unsupported", None),
    ]
    with connection(args) as psql:
        assert int(native(psql,"SHOW server_version_num")) // 10000 == 16
        for body, status, state in cases:
            sql = "DO $block$" + body + "$block$"
            for spelling in (sql, canonical(sql)):
                declared(spelling, status)
                native(psql, spelling, state)
        body = "BEGIN RETURN 1/0; EXCEPTION WHEN division_by_zero THEN RETURN 7; END"
        sql = "CREATE FUNCTION public.caught() RETURNS int LANGUAGE plpgsql AS $$" + body + "$$"
        for spelling in (sql, canonical(sql)):
            declared(spelling, "valid")
            assert native(psql, "BEGIN; " + spelling + "; SELECT public.caught(); ROLLBACK;") == "7"
        fall = sql.replace("RETURN 7;", "NULL;")
        declared(fall, "unsupported")
        native(psql, "BEGIN; " + fall + "; SELECT public.caught();", "2F005")
        # Pinned assertion intentionally escapes OTHERS in PostgreSQL.
        rows = [json.loads(l) for l in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
        [record] = [r for r in rows if r["grammar_family"] == "DoStmt" and "unhandled assertion" in r["sql"]]
        assert record["sql"] == record["raw_sql"]
        for spelling in (record["sql"], canonical(record["sql"])):
            declared(spelling, "valid")
            native(psql, spelling, "P0004")
    print(f"Passed {len(cases)} original/canonical native handler pairs, scalar return and fallthrough checks, "
          "and the unchanged upstream assertion that escapes OTHERS.")


if __name__ == "__main__":
    main()
