#!/usr/bin/env python3
"""Check PostgreSQL prepared mutations, registry replay and explained mutation bodies."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_create_schema_cli import native
from check_mutation_targets_cli import descriptor
from check_postgresql_cli import ROOT, connection, run, sql_literal
from check_postgresql_raw_actions_cli import compile_oracle, oracle, typed

SETUP = "CREATE TABLE mw_target(a integer,b integer,arr integer[]); CREATE TABLE mw_source(a integer);"
PLANS = [
    ("PREPARE row_change(integer) AS UPDATE ONLY mw_target SET (a,b)=ROW($1,2) RETURNING a,b",
     "EXECUTE row_change(8)"),
    ("PREPARE array_change AS UPDATE ONLY mw_target SET arr[2]=3 RETURNING arr", "EXECUTE array_change"),
    ("PREPARE add_row(integer) AS INSERT INTO mw_target(a,b) VALUES($1,2) RETURNING b", "EXECUTE add_row(3)"),
    ("PREPARE take_rows AS DELETE FROM ONLY mw_target RETURNING a", "EXECUTE take_rows"),
    ("PREPARE combine AS WITH d AS (SELECT 1 AS a) MERGE INTO mw_target USING d ON mw_target.a=d.a WHEN MATCHED THEN DELETE",
     "EXECUTE combine"),
]
INTO = "PREPARE saved_into AS SELECT 1 AS a INTO mw_target"
EXPLAINS = [
    "EXPLAIN (VERBOSE, COSTS OFF) UPDATE ONLY mw_target SET (a,b)=ROW(1,2) RETURNING a",
    "EXPLAIN UPDATE ONLY mw_target SET arr[2]=3 RETURNING arr",
    "EXPLAIN (COSTS OFF) DELETE FROM ONLY mw_target WHERE CURRENT OF missing_cursor",
    "EXPLAIN WITH d AS MATERIALIZED (SELECT 1 AS a) MERGE INTO mw_target USING d ON mw_target.a=d.a WHEN MATCHED THEN DELETE",
    "EXPLAIN INSERT INTO mw_target(arr[1]) VALUES(5)",
]
INVALID = [
    ("PREPARE omitted_arbiter AS INSERT INTO mw_target VALUES (1) ON CONFLICT DO UPDATE SET a=1", "42601"),
    ("PREPARE omitted_arbiter AS INSERT INTO absent VALUES (1) ON CONFLICT DO UPDATE SET a=1", "42P01"),
    ("PREPARE no_target AS UPDATE ONLY missing SET (a)=DEFAULT", "42P01"),
    ("PREPARE no_match AS UPDATE ONLY mw_target SET (a,b)=ROW(1)", "42601"),
    ("PREPARE bad_body AS WITH d AS (MERGE INTO mw_target USING mw_source ON true WHEN MATCHED THEN DELETE) DELETE FROM mw_target", "0A000"),
    ("EXPLAIN UPDATE ONLY missing SET (a)=DEFAULT", "42P01"),
    ("EXPLAIN WITH d AS (SELECT INTO x) DELETE FROM mw_target", "42601"),
]


def statement_cases():
    generated = json.loads((ROOT / "fixtures/postgresql_grammar/synthetic.json").read_text())
    upstream = [json.loads(line) for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    rows = []
    for cohort in [generated, upstream]:
        prep = [r["sql"] for r in cohort if r["grammar_family"] == "PrepareStmt"]
        assert len(prep) == 50
        rows.extend(prep)
        rows.extend(r["sql"] for r in cohort if r["grammar_family"] == "ExplainStmt" and re.search(
            r"\b(?:insert\s+into|delete\s+from|merge\s+into|update\s+\w+\s+set)\b", r["sql"], re.I))
    return rows


def states(pg, sqls):
    capture = """CREATE FUNCTION pg_temp.command(q text) RETURNS text LANGUAGE plpgsql AS $$
      BEGIN EXECUTE q; RAISE EXCEPTION USING ERRCODE='ZX001';
      EXCEPTION WHEN SQLSTATE 'ZX001' THEN RETURN '00000'; WHEN OTHERS THEN RETURN SQLSTATE; END$$;"""
    queries = "\n".join("SELECT pg_temp.command(" + sql_literal(s) + "); DEALLOCATE ALL;" for s in sqls)
    return run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=capture + "\n" + queries).stdout.splitlines()


def assurance(binary, schema, sql, status, registry=None):
    argv = [binary, "--assurance", "contract", "--schema", schema]
    if registry is not None:
        argv += ["--prepared-state", registry]
    p = subprocess.run(argv, input=sql, capture_output=True, text=True, timeout=30)
    got = json.loads(p.stdout)
    assert got["status"] == status and p.returncode == {"valid": 0, "invalid": 1, "unsupported": 3}[status], (sql, got)
    return got


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    args = p.parse_args()
    cohort = statement_cases()
    with TemporaryDirectory() as temp, connection(args) as pg:
        tmp = Path(temp)
        lib = compile_oracle(args.local_bin.resolve(), tmp)
        forms = [(s, typed(args.binary, s)) for s in cohort]
        sqls = [v for s, c in forms for v in ([s] if c is None else [s, c])]
        version, raw = oracle(pg, lib, sqls)
        for s, c in forms:
            assert (raw[s] == "00000") == (c is not None), (s, raw[s])
            if c is not None:
                assert raw[c] == "00000" and typed(args.binary, c) == c, (s, c)
        analyzed = states(pg, sqls)
        index = 0
        for s, c in forms:
            if c is not None:
                assert analyzed[index] == analyzed[index + 1], (s, c, analyzed[index:index+2])
                index += 2
            else:
                index += 1

        native(pg, SETUP)
        schema, registry = tmp / "schema.json", tmp / "registry.json"
        schema.write_text(json.dumps({"tables": [
            {"name": "mw_target", "columns": [{"name": k, "type": t} for k, t in [
                ("a", "integer"), ("b", "integer"), ("arr", "integer[]")]]},
            {"name": "mw_source", "columns": [{"name": "a", "type": "integer"}]}]}))
        prepared = [s for s, _ in PLANS] + [INTO]
        native_commands = "BEGIN;\n" + ";\n".join(prepared) + ";\n"
        descriptors = []
        for sql, execute in PLANS:
            checked = assurance(args.binary, schema, sql, "valid", registry if registry.exists() else None)
            registry.write_text(json.dumps(checked["outputPreparedState"]))
            report = assurance(args.binary, schema, execute, "valid", registry)
            returned = report["outputColumns"]
            descriptors.extend([c["name"] + "|" + {"int32": "integer"}.get(c["type"], c["type"]) for c in returned]
                               or ["The command has no result, or the result has no columns."])
            native_commands += execute + "\n\\gdesc\n"
        into = assurance(args.binary, schema, INTO, "valid", registry)
        registry.write_text(json.dumps(into["outputPreparedState"]))
        assert into["outputPreparedState"]["statements"][0]["outputColumns"] == []
        reported = assurance(args.binary, schema, "EXECUTE saved_into", "unsupported", registry)
        assert reported["diagnostic"]["code"] == "prepared_select_into.execution"
        native_commands += "EXECUTE saved_into\n\\gdesc\nROLLBACK;"
        descriptors.append("The command has no result, or the result has no columns.")
        got = run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=native_commands).stdout.splitlines()
        assert got == descriptors, (got, descriptors)
        check_execution = "BEGIN; " + INTO + "; DO $$BEGIN EXECUTE 'EXECUTE saved_into'; RAISE EXCEPTION 'expected duplicate'; " \
            "EXCEPTION WHEN duplicate_table THEN NULL; END$$; ROLLBACK;"
        native(pg, check_execution)
        for sql in EXPLAINS:
            checked = assurance(args.binary, schema, sql, "valid")
            assert len(checked["outputColumns"]) == 1 and descriptor(pg, sql) == [["QUERY PLAN", "text"]]
        errors = states(pg, [s for s, _ in INVALID])
        for (sql, code), observed in zip(INVALID, errors, strict=True):
            assert observed == code and assurance(args.binary, schema, sql, "invalid")["diagnostic"]["code"] == "postgresql." + code
    count = Counter(c is not None for _, c in forms)
    print(f"PostgreSQL {version}: {len(cohort)} PREPARE/EXPLAIN fixtures, {count[True]} typed round trips, "
          f"{len(sqls)} source/canonical analysis observations, {len(PLANS)+1} registry and descriptor replays, "
          f"{len(EXPLAINS)} checked utility plans and {len(INVALID)} matching rejection codes.")


if __name__ == "__main__":
    main()
