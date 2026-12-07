#!/usr/bin/env python3
"""Compare PL/pgSQL RAISE diagnostics at validation and invocation with PostgreSQL 16."""
import argparse
from dataclasses import dataclass
import json
import subprocess

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


@dataclass(frozen=True)
class Case:
    statement: str
    message: str = ""
    status: str = "valid"
    reason: str = ""
    creation_error: str = ""
    declaration: str = ""
    arg: str = "NULL"
    fields: tuple[str, ...] = ()

    def definition(self):
        return ("CREATE FUNCTION raise_probe(input text) RETURNS integer LANGUAGE plpgsql AS $$ "
                + self.declaration + " BEGIN RAISE " + self.statement + "; RETURN 7; END $$")


CASES = [
    Case("EXCEPTION 'pair: % / %% / %', 1, NULL", "ERROR:  P0001: pair: 1 / % / <NULL>"),
    Case("division_by_zero", "ERROR:  22012: division_by_zero"),
    Case("SQLSTATE 'A9B0C'", "ERROR:  A9B0C: A9B0C"),
    Case("SQLSTATE '00000'", "ERROR:  P0001: 00000"),
    Case("WARNING SQLSTATE '00000'", "WARNING:  01000: 00000"),
    Case("SQLSTATE '00000' USING ERRCODE='PZ001'", "ERROR:  PZ001: PZ001"),
    Case("USING ERRCODE='00000', ERRCODE='00000'", "ERROR:  P0001: 00000"),
    Case("USING ERRCODE='00000', ERRCODE='PZ001'", "ERROR:  PZ001: PZ001"),
    Case("USING ERRCODE='division_by_zero', MESSAGE := 2 + 3", "ERROR:  22012: 5"),
    Case("SQLSTATE '22012' USING MESSAGE='failed', DETAIL='bad value', HINT='retry', "
         "SCHEMA='s', TABLE='t', COLUMN='c', DATATYPE='int4', CONSTRAINT='limit'",
         "ERROR:  22012: failed", fields=("DETAIL:  bad value", "HINT:  retry", "SCHEMA NAME:  s",
         "TABLE NAME:  t", "COLUMN NAME:  c", "DATATYPE NAME:  int4", "CONSTRAINT NAME:  limit")),
    Case("WARNING division_by_zero", "WARNING:  22012: division_by_zero"),
    Case("INFO 'value'", "INFO:  00000: value"),
    Case("LOG 'value'", "LOG:  00000: value"),
    Case("DEBUG 'value'", "DEBUG:  00000: value"),
    Case("NOTICE 'value'", "NOTICE:  00000: value"),
    Case("WARNING USING DETAIL=3", "WARNING:  01000: 00000", fields=("DETAIL:  3",)),
    Case("SQLSTATE '22012' USING MESSAGE='still a keyword'", "ERROR:  22012: still a keyword",
         declaration="DECLARE sqlstate text; message text;"),
    Case("others", status="invalid", reason="plpgsql_condition", creation_error="42704"),
    Case("successful_completion", status="invalid", reason="plpgsql_condition", creation_error="42704"),
    Case("SQLSTATE 'A9b0C'", status="invalid", reason="plpgsql_condition", creation_error="42601"),
    Case("SQLSTATE '1234'", status="invalid", reason="plpgsql_condition", creation_error="42601"),
    Case("division_by_zero", status="invalid", reason="plpgsql_condition", creation_error="42601",
         declaration="DECLARE division_by_zero text;"),
    Case("'missing %'", status="invalid", reason="plpgsql_raise_format", creation_error="42601"),
    Case("'extra %%', 3", status="invalid", reason="plpgsql_raise_format", creation_error="42601"),
    Case("USING ERRCODE='others'", 'ERROR:  42704: unrecognized exception condition "others"',
         "invalid", "plpgsql_condition"),
    Case("USING ERRCODE='Aa111'", 'ERROR:  42704: unrecognized exception condition "Aa111"',
         "invalid", "plpgsql_condition"),
    Case("'x' USING MESSAGE='y'", "ERROR:  42601: RAISE option already specified: MESSAGE",
         "invalid", "plpgsql_raise_conflict"),
    Case("division_by_zero USING ERRCODE='PZ001'", "ERROR:  42601: RAISE option already specified: ERRCODE",
         "invalid", "plpgsql_raise_conflict"),
    Case("USING ERRCODE='PZ001', ERRCODE='00000'", "ERROR:  42601: RAISE option already specified: ERRCODE",
         "invalid", "plpgsql_raise_conflict"),
    Case("USING DETAIL='x', DETAIL='y'", "ERROR:  42601: RAISE option already specified: DETAIL",
         "invalid", "plpgsql_raise_conflict"),
    Case("USING MESSAGE='x', MESSAGE=NULL", "ERROR:  22004: RAISE statement option cannot be null",
         "invalid", "plpgsql_raise_null"),
    Case("USING ERRCODE=NULL", "ERROR:  22004: RAISE statement option cannot be null",
         "invalid", "plpgsql_raise_null"),
    Case("USING MESSAGE=input", "ERROR:  22004: RAISE statement option cannot be null",
         "unsupported", "plpgsql_raise_nullable"),
    Case("USING MESSAGE=input", "ERROR:  P0001: evaluated",
         "unsupported", "plpgsql_raise_nullable", arg="'evaluated'"),
    Case("USING ERRCODE=input", "ERROR:  22012: division_by_zero",
         "unsupported", "plpgsql_raise_dynamic_code", arg="'division_by_zero'"),
    Case("USING ERRCODE=input", 'ERROR:  42704: unrecognized exception condition "unknown"',
         "unsupported", "plpgsql_raise_dynamic_code", arg="'unknown'"),
]


def contract(sql, case):
    result = invoke(["--assurance", "contract"], stdin=sql)
    doc = json.loads(result.stdout)
    assert (result.returncode, doc["status"]) == (EXIT_CODES[case.status], case.status), (sql, doc)
    if case.reason:
        assert doc["diagnostic"]["code"] == case.reason, (sql, doc)
    else:
        assert doc["evidence"] == "declarative-derivation", (sql, doc)


def exercise_native(pg, sql, case):
    if case.creation_error:
        native(pg, sql, case.creation_error)
        return
    # Creating in a separate transaction prevents confusing definition-time and call-time errors.
    native(pg, sql)
    try:
        result = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose"],
                                input="SET client_min_messages=debug1; SELECT raise_probe(" + case.arg + ");",
                                text=True, capture_output=True, timeout=30)
        assert case.message in result.stderr.splitlines(), (sql, case.message, result.stderr)
        for diagnostic in case.fields:
            assert diagnostic in result.stderr.splitlines(), (sql, diagnostic, result.stderr)
        if case.message.startswith("ERROR:"):
            assert result.returncode != 0, sql
        else:
            assert result.returncode == 0 and result.stdout.strip() == "7", (sql, result)
    finally:
        native(pg, "DROP FUNCTION raise_probe(text)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    with connection(parser.parse_args()) as pg:
        assert int(native(pg, "SHOW server_version_num")) // 10000 == 16
        for case in CASES:
            sql = case.definition()
            rewritten = canonical(sql)
            assert canonical(rewritten) == rewritten, (sql, rewritten)
            for spelling in (sql, rewritten):
                contract(spelling, case)
                exercise_native(pg, spelling, case)
    print(f"Passed {len(CASES)} original/canonical RAISE pairs with declaration and invocation checks.")


if __name__ == "__main__":
    main()
