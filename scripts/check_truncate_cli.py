#!/usr/bin/env python3
"""Check TRUNCATE binding, options, physical target rows and identity sequence behavior on PostgreSQL 16."""
import argparse
from copy import deepcopy
from dataclasses import dataclass
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection, run, sql_identifier, sql_literal
from check_postgresql_grammar_cli import require, strict_json

PROFILE = "sqlean-pg16-truncate-v0.1"
TABLES = (("front", "items"), ("back", "items"), ("front", "select"), ("front", "Mixed Name"))
CATALOG = {"tables": [
    {"schema": schema, "name": name, "exposeUnqualified": schema == "front",
     "columns": [{"name": "id", "type": "int"}]} for schema, name in TABLES]}
CATALOG["tables"][0].update(primaryKey=["id"], namedKeys={"items_pkey": ["id"]})


@dataclass(frozen=True)
class Case:
    sql: str
    targets: tuple = (0,)
    restart: bool = False
    cascade: bool = False
    status: str = "valid"
    sqlstate: str = "00000"
    depth: int = 1024


def cases():
    return [
        Case("TRUNCATE items"), Case("TRUNCATE TABLE ONLY(items) RESTRICT"),
        Case("TRUNCATE TABLE front.items * CONTINUE IDENTITY CASCADE", cascade=True),
        Case("TRUNCATE back.items, items RESTART IDENTITY RESTRICT", (1, 0), True),
        Case("TRUNCATE items, back.items, front.items, ONLY (items), back.items * CASCADE", (0, 1),
             cascade=True),
        Case("TRUNCATE TABLE ONLY (back.items), front.select, front.\"Mixed Name\" RESTART IDENTITY CASCADE",
             (1, 2, 3), True, True),
        Case('/* ☃ */ TRUNCATE "select", U&"Mixed!0020Name" UESCAPE \'!\' CONTINUE IDENTITY;', (2, 3)),
        Case("TRUNCATE front.items_pkey", status="invalid", sqlstate="42809"),
        Case("TRUNCATE items, absent", status="invalid", sqlstate="42P01"),
        Case("TRUNCATE nowhere.items", status="invalid", sqlstate="3F000"),
        Case("TRUNCATE pg_catalog.pg_class", status="unsupported", sqlstate="42501"),
        Case("TRUNCATE pg_temp.items", status="unsupported", sqlstate="42P01"),
        Case("TRUNCATE postgres.front.items", status="unsupported"),
        Case("TRUNCATE otherdb.front.items", status="unsupported", sqlstate="0A000"),
        Case("TRUNCATE items, back.items", status="inconclusive", depth=1),
        Case("TRUNCATE items", status="inconclusive", depth=0),
        *(Case(sql, status="parse-error", sqlstate="42601") for sql in (
            "TRUNCATE", "TRUNCATE TABLE", "TRUNCATE ONLY (items) *", "TRUNCATE front.*",
            "TRUNCATE items,", "TRUNCATE items, ONLY", "TRUNCATE items CASCADE RESTART IDENTITY",
            "TRUNCATE items RESTART CONTINUE IDENTITY", "TRUNCATE items RESTART",
            "TRUNCATE items AS x", "TRUNCATE select", "TRUNCATE items; TRUNCATE back.items")),
    ]


def static(case, schema):
    proc = invoke(["--assurance", "contract", "--schema", str(schema), "--max-depth", str(case.depth)], stdin=case.sql)
    if case.status == "parse-error":
        require(proc.returncode == 1 and not proc.stdout and proc.stderr.startswith("parse error: "),
                f"{case.sql}: expected a positioned syntax failure")
        return
    report = strict_json(proc.stdout)
    require(not proc.stderr and proc.returncode == EXIT_CODES[case.status] and report["status"] == case.status
            and report["profile"] == PROFILE and report["assurance"] == "declarative", f"{case.sql}: {report}")
    if case.status == "valid":
        targets = [{"schema": TABLES[i][0], "name": TABLES[i][1]} for i in case.targets]
        require(report["targetTables"] == targets and report["identityMode"] == ("restart" if case.restart else "continue")
                and report["dropBehavior"] == ("cascade" if case.cascade else "restrict")
                and report["outputColumns"] == [] and report["outputCollations"] == []
                and report["catalogUnchanged"] is True and report["evidence"] == "declarative-derivation"
                and any("foreign keys" in c for c in report["externalConditions"]), f"{case.sql}: {report}")
        rendered = invoke(["--postgres"], stdin=case.sql)
        require(rendered.returncode == 0 and rendered.stdout.strip(), f"{case.sql}: failed to render")
        reparsed = invoke(["--assurance", "contract", "--schema", str(schema)], stdin=rendered.stdout)
        require(strict_json(reparsed.stdout) == report, f"TRUNCATE round trip changed binding: {case.sql}")
    else:
        require(report["evidence"] == "none" and report["diagnostic"]["code"] and
                "targetTables" not in report and "outputColumns" not in report, f"{case.sql}: {report}")


def native(psql, rows):
    names = [".".join(map(sql_identifier, ref)) for ref in TABLES]
    stmts = ["BEGIN;", "CREATE SCHEMA front;", "CREATE SCHEMA back;", "SET LOCAL search_path=front,back,pg_catalog;",
             "SET LOCAL statement_timeout='5s';", "CREATE FUNCTION pg_temp.observe(q text) RETURNS text LANGUAGE plpgsql "
             "AS $$ BEGIN EXECUTE q; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;"]
    for j, name in enumerate(names):
        key = " PRIMARY KEY" if j == 0 else ""
        stmts += [f"CREATE TABLE {name} (id integer GENERATED ALWAYS AS IDENTITY{key});",
                  f"INSERT INTO {name} DEFAULT VALUES;"]
    expected = []
    for i, case in enumerate(rows):
        # Dynamic SQL accepts a command sequence. The typed CLI deliberately takes one statement.
        if case.sql == "TRUNCATE items; TRUNCATE back.items":
            continue
        tag = f"case-{i}"
        stmts += ["SAVEPOINT one_case;", "\\echo " + tag]
        expected.append(tag)
        for name in names:
            stmts.append(f"ALTER TABLE {name} ALTER id RESTART WITH 2;")
        stmts.append("SELECT pg_temp.observe(" + sql_literal(case.sql) + ");")
        expected.append(case.sqlstate)
        if case.status == "valid":
            for j, name in enumerate(names):
                stmts += [f"SELECT count(*) FROM {name};", f"INSERT INTO {name} DEFAULT VALUES RETURNING id;"]
                expected += ["0" if j in case.targets else "1", "1" if case.restart and j in case.targets else "2"]
        stmts.append("ROLLBACK TO SAVEPOINT one_case;")
    # These native worlds lie outside the claimed standalone-table precondition.
    # Demonstrate why foreign key, inheritance and partition metadata matter.
    stmts += ["CREATE TABLE parent(id int PRIMARY KEY);", "CREATE TABLE child() INHERITS(parent);",
              "INSERT INTO parent VALUES(1);", "INSERT INTO child VALUES(2);",
              "TRUNCATE ONLY parent;", "SELECT count(*) FROM child;", "TRUNCATE parent *;",
              "SELECT count(*) FROM child;", "CREATE TABLE ref(id int REFERENCES parent);",
              "SELECT pg_temp.observe('TRUNCATE parent');", "TRUNCATE parent CASCADE;",
              "CREATE TABLE partitioned(id int) PARTITION BY RANGE(id);",
              "SELECT pg_temp.observe('TRUNCATE ONLY partitioned');", "ROLLBACK;"]
    expected += ["1", "0", "0A000", "42809"]
    seen = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(stmts)).stdout.splitlines()
    for n, want in enumerate(expected):
        if seen[n:n+1] != [want]:
            tag = next((v for v in reversed(expected[:n+1]) if v.startswith("case-")), "setup")
            raise AssertionError(f"{tag} at line {n}: expected {want}, got {seen[n:n+1]}")
    require(len(seen) == len(expected), "unexpected trailing TRUNCATE output")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    rows = cases()
    with tempfile.TemporaryDirectory() as tmp, connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version_num"]).stdout.strip()
        require(160000 <= int(version) < 170000, "PostgreSQL 16 required")
        native(psql, rows)
        schema = Path(tmp) / "catalog.json"
        schema.write_text(json.dumps(CATALOG))
        for case in rows:
            static(case, schema)
        schema.write_text(json.dumps({**CATALOG, "rawModeVariables": []}))
        for case in rows:
            static(case, schema)
        for variables in (None, ["undeclared"]):
            schema.write_text(json.dumps({**CATALOG, "rawModeVariables": variables}))
            static(Case("TRUNCATE items CASCADE", status="unsupported"), schema)
        for key, val in [("inherits", ["parent"]), ("foreignKeys", [{"references": "other"}]),
                         ("partitionBy", "id"), ("kind", "view")]:
            snapshot = deepcopy(CATALOG)
            snapshot["tables"][0][key] = val
            schema.write_text(json.dumps(snapshot))
            static(Case("TRUNCATE items CASCADE", status="unsupported"), schema)
    print(f"PASS: {len(rows)} typed TRUNCATE cases, {sum(c.status == 'valid' for c in rows)} native "
          f"row and owned-sequence observations across four tables, PostgreSQL {version}")


if __name__ == "__main__":
    main()
