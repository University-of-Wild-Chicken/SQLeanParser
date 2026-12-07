#!/usr/bin/env python3
"""Replay CREATE and OR REPLACE against one evolving PostgreSQL routine namespace."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import invoke, EXIT_CODES
from check_postgresql_cli import connection, run, sql_literal
from check_postgresql_grammar_cli import require, strict_json

# SQL, PostgreSQL SQLSTATE and successful replacement flag.
COMMANDS = [
    ("CREATE FUNCTION f(int) RETURNS int LANGUAGE sql RETURN $1", "00000", False),
    ("CREATE FUNCTION f(integer) RETURNS int LANGUAGE sql RETURN 3", "42723", None),
    ("CREATE OR REPLACE FUNCTION f(x integer) RETURNS int LANGUAGE plpgsql AS $$BEGIN RETURN x+1; END$$", "00000", True),
    ("CREATE OR REPLACE FUNCTION f(y int) RETURNS int LANGUAGE sql RETURN y+2", "42P13", None),
    ("CREATE OR REPLACE FUNCTION f(x int) RETURNS bigint LANGUAGE sql RETURN x", "42P13", None),
    ("CREATE OR REPLACE FUNCTION f(x int) RETURNS SETOF int LANGUAGE sql RETURN x", "42P13", None),
    ("CREATE OR REPLACE PROCEDURE f(x integer) LANGUAGE sql RETURN x", "42809", None),
    ("CREATE FUNCTION f(x text) RETURNS SETOF text LANGUAGE sql RETURN x", "00000", False),
    ("CREATE OR REPLACE FUNCTION f(x text) RETURNS SETOF text LANGUAGE sql RETURN upper(x)", "00000", True),
    ("CREATE PROCEDURE p(x int) LANGUAGE sql RETURN x", "00000", False),
    ("CREATE FUNCTION rc2.f(integer) RETURNS int LANGUAGE SQL RETURN $1+8", "00000", False),
]


def exercise(psql, path, canonical):
    schema = {"tables": [], "routineRegistry": {"definitions": [], "searchPath": ["rc1", "rc2"]},
              "routineCreation": {"currentSchema": "rc1", "namespaces": ["rc1", "rc2"],
                                  "writableSchemas": ["rc1", "rc2"], "mayReplaceAll": True}}
    cmds = ["BEGIN;", "CREATE SCHEMA rc1; CREATE SCHEMA rc2;", "SET LOCAL search_path=rc1,rc2,pg_catalog;",
            "CREATE FUNCTION pg_temp.observe(q text) RETURNS text LANGUAGE plpgsql AS $$BEGIN EXECUTE q; "
            "RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END$$;",
            "CREATE TEMP TABLE installed(oid oid);"]
    expected = []
    for i, (source, state, replaced) in enumerate(COMMANDS):
        sql = source
        if canonical:
            rendered = invoke(["--postgres"], stdin=source)
            require(rendered.returncode == 0 and not rendered.stderr, source)
            sql = rendered.stdout.strip()
        path.write_text(json.dumps(schema))
        result = invoke(["--assurance", "contract", "--schema", str(path)], stdin=sql)
        rep = strict_json(result.stdout)
        status = "valid" if replaced is not None else "invalid"
        require(rep["status"] == status and result.returncode == EXIT_CODES[status] and not result.stderr, (sql, rep))
        expected.append(state)
        cmds.append("SELECT pg_temp.observe(" + sql_literal(sql) + ");")
        if replaced is not None:
            after = rep["outputRoutineRegistry"]
            require(rep["routineReplaced"] is replaced and rep["evidence"] == "declarative-derivation", (sql, rep))
            expected_count = len(schema["routineRegistry"]["definitions"]) + (0 if replaced else 1)
            require(len(after["definitions"]) == expected_count, (sql, after))
            schema["routineRegistry"] = after
            cmds.append("SELECT count(*) FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace "
                        "WHERE n.nspname IN ('rc1','rc2');")
            expected.append(str(expected_count))
        if i == 0:
            cmds.append("INSERT INTO installed SELECT 'f(integer)'::regprocedure::oid;")
        if i == 2:
            cmds.append("SELECT f(4), oid='f(integer)'::regprocedure::oid FROM installed;")
            expected.append("5|t")
    cmds.extend(["SELECT rc1.f(3), rc2.f(3), rc1.f('hi'::text);", "CALL p(3);", "ROLLBACK;"])
    expected.append("4|11|HI")
    got = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(cmds)).stdout.splitlines()
    require(got == expected, (got, expected))
    for key, value, sql, want in [
            ("mayReplaceAll", False, COMMANDS[2][0], "unsupported"),
            ("currentSchema", None, COMMANDS[0][0], "invalid"),
            ("writableSchemas", ["rc2"], COMMANDS[0][0], "invalid")]:
        context = {**schema["routineCreation"], key: value}
        path.write_text(json.dumps({**schema, "routineCreation": context}))
        result = invoke(["--assurance", "contract", "--schema", str(path)], stdin=sql)
        require(result.returncode == EXIT_CODES[want] and strict_json(result.stdout)["status"] == want, (key, result.stdout))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as psql, TemporaryDirectory() as tmp:
        version = int(run([*psql, "-XAtc", "SHOW server_version_num"]).stdout)
        require(160000 <= version < 170000, "PostgreSQL 16 required")
        for canonical in (False, True):
            exercise(psql, Path(tmp) / "schema.json", canonical)
    print(f"PASS: {len(COMMANDS)} evolving routine definitions, {2*len(COMMANDS)} native comparisons, "
          f"six creation-context checks on PostgreSQL {version}")


if __name__ == "__main__":
    main()
