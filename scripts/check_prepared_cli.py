#!/usr/bin/env python3
"""Replay SQL PREPARE, EXECUTE and DEALLOCATE with exact descriptors in a private PostgreSQL 16 session."""
import argparse
from copy import deepcopy
from dataclasses import dataclass
import json
from pathlib import Path
import tempfile

from check_assurance_cli import BASIC_SCHEMA, EXIT_CODES, invoke
from check_postgresql_cli import connection, run, sql_literal, table_setup
from check_postgresql_grammar_cli import require, strict_json

PROFILE = "sqlean-pg16-prepared-v0.1"
PREP = "PREPARE p(int,text) AS SELECT $1 AS id, $2 AS label"
SECOND = 'PREPARE "Case Plan" AS SELECT age FROM users WHERE id=1'
MODDED = "PREPARE modded(varchar(4)) AS SELECT $1"
COLS = (("id", "int32", True, "integer"), ("label", "text", True, "text"))
AGE = (("age", "int32", False, "integer"),)


@dataclass(frozen=True)
class Case:
    sql: str
    after: tuple
    status: str = "valid"
    sqlstate: str = "00000"
    cols: tuple = ()
    rows: tuple = ()
    native_only_change: bool = False


def chain():
    p = (PREP,)
    both = (SECOND, PREP)
    quoted = 'PREPARE "prepare" AS SELECT 7 AS seven'
    return [
        Case(PREP, p), Case(SECOND, both),
        Case("EXECUTE p(1+2, 'hello')", both, cols=COLS, rows=("3|hello",)),
        Case("EXECUTE p(NULL,NULL)", both, cols=COLS, rows=("|",)),
        Case('EXECUTE "Case Plan"', both, cols=AGE, rows=("24",)),
        Case("EXECUTE p(1)", both, "invalid", "42601"),
        Case("EXECUTE p(1, 'x', NULL)", both, "invalid", "42601"),
        Case("EXECUTE p((SELECT 1),'x')", both, "unsupported", "0A000"),
        Case("EXECUTE p(1.4,TRUE)", both, "unsupported"),
        Case("EXECUTE p(no_such_col,'x')", both, "unsupported", "42703"),
        Case("PREPARE p AS SELECT 9", both, "invalid", "42P05"),
        Case("EXECUTE missing", both, "invalid", "26000"),
        Case("DEALLOCATE missing", both, "invalid", "26000"),
        Case("PREPARE bad AS SELECT absent FROM users", both, "invalid", "42703"),
        Case("PREPARE untyped AS SELECT $1::int", both, "unsupported", native_only_change=True),
        Case("PREPARE inferred(int) AS SELECT $2::int", both, "unsupported", native_only_change=True),
        Case(MODDED, (MODDED, *both)), Case("DEALLOCATE modded", both),
        Case("PREPARE placeholders(int) AS SELECT ?", both, "invalid", "42601"),
        Case("DEALLOCATE PREPARE p", (SECOND,)),
        Case("EXECUTE p(1,'x')", (SECOND,), "invalid", "26000"),
        Case(quoted, (quoted, SECOND)), Case("DEALLOCATE prepare", (SECOND,)),
        Case("DEALLOCATE PREPARE ALL", ()), Case("DEALLOCATE ALL", ()),
    ]


def report(sql, state_path, status="valid", depth=1024):
    args = ["--assurance", "contract", "--schema", str(BASIC_SCHEMA), "--max-depth", str(depth)]
    if state_path is not None:
        args += ["--prepared-state", str(state_path)]
    proc = invoke(args, stdin=sql)
    require(not proc.stderr, f"{sql}: {proc.stderr}")
    obj = strict_json(proc.stdout)
    require((proc.returncode, obj["status"], obj["profile"], obj["assurance"]) ==
            (EXIT_CODES[status], status, PROFILE, "declarative"), f"{sql}: {obj}")
    if status != "valid":
        require(obj["evidence"] == "none" and obj["diagnostic"]["code"]
                and "outputPreparedState" not in obj and "outputColumns" not in obj, f"{sql}: {obj}")
    else:
        require(obj["evidence"] == "declarative-derivation" and obj["catalogUnchanged"] is True, f"{sql}: {obj}")
    return obj


def static(rows, tmp):
    path = tmp / "registry.json"
    path.write_text('{"statements":[]}')
    original = None
    for row in rows:
        out = report(row.sql, path, row.status)
        if row.status == "valid":
            state = out["outputPreparedState"]
            require([item["sql"] for item in state["statements"]] == list(row.after), f"{row.sql}: {state}")
            require(out["outputColumns"] == [{"name": n, "type": t, "nullable": null}
                    for n,t,null,_ in row.cols] and out["outputCollations"] ==
                    ["default" if t == "text" else None for _,t,_,_ in row.cols], f"{row.sql}: {out}")
            path.write_text(json.dumps(state))
            if row.sql == PREP:
                original = state
                entry = original["statements"][0]
                require(entry["parameterTypes"] == ["INTEGER", "TEXT"] and
                        entry["outputCollations"] == [None, "default"] and len(entry["outputColumns"]) == 2,
                        f"missing prepared signature: {entry}")
    for key,value in (("outputColumns", []), ("outputCollations", []), ("parameterTypes", ["TEXT", "TEXT"]),
                      ("sql", "PREPARE p(int,text) AS SELECT true AS result")):
        changed = deepcopy(original)
        changed["statements"][0][key] = value
        path.write_text(json.dumps(changed))
        report("EXECUTE p(1,'v')", path, "invalid")
    path.write_text(json.dumps({"statements": 2 * original["statements"]}))
    report("DEALLOCATE ALL", path, "invalid")
    path.write_text(json.dumps(original))
    report("EXECUTE p(1,'v')", path, "inconclusive", 0)
    syntax = ["PREPARE p() AS SELECT 1", "EXECUTE p()", "DEALLOCATE ALL other"]
    require(invoke(["--postgres"], stdin="PREPARE p AS DELETE FROM users").returncode == 0,
            "expected typed PostgreSQL mutation preparation")
    for sql in syntax:
        proc = invoke(["--assurance", "syntax"], stdin=sql)
        require(proc.returncode == 1 and proc.stderr.startswith("parse error:"), f"expected typed rejection for {sql}")


def native(psql, rows):
    cmd = ["BEGIN;", "CREATE SCHEMA prep;", "SET LOCAL search_path=prep,pg_catalog;",
           "SET LOCAL statement_timeout='5s';", *table_setup(json.loads(BASIC_SCHEMA.read_text()), False),
           "INSERT INTO users(id, age, name, city) VALUES (1,24,'first','here');",
           "CREATE FUNCTION pg_temp.state(q text) RETURNS text LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; "
           "RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;"]
    expected = []
    all_names = {MODDED: "modded", PREP: "p", SECOND: "Case Plan", 'PREPARE "prepare" AS SELECT 7 AS seven': "prepare"}
    for i,row in enumerate(rows):
        tag = f"row-{i}"
        cmd += ["\\echo " + tag, "SELECT pg_temp.state(" + sql_literal(row.sql) + ");"]
        expected += [tag, row.sqlstate]
        if row.native_only_change:
            name = row.sql.split()[1].split("(")[0]
            cmd.append("DEALLOCATE " + name + ";")
        if row.cols:
            cmd += [row.sql, "\\gdesc", row.sql + ";"]
            expected.extend(n + "|" + pgtype for n,_,_,pgtype in row.cols)
            expected.extend(row.rows)
        cmd.append("SELECT name||'|'||parameter_types::text FROM pg_prepared_statements ORDER BY name COLLATE \"C\";")
        expected.extend(name + "|" + {"p": "{integer,text}", "modded": '{"character varying"}'}.get(name,"{}")
                        for name in sorted(all_names[definition] for definition in row.after))
    cmd.append("ROLLBACK;")
    actual = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(cmd)).stdout.splitlines()
    for i,want in enumerate(expected):
        if actual[i:i+1] != [want]:
            prev = next((s for s in reversed(expected[:i+1]) if s.startswith("row-")), "setup")
            raise AssertionError(f"native prepared session {prev}: expected {want}, got {actual[i:i+1]}")
    require(len(actual) == len(expected), "unexpected trailing PostgreSQL session output")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    rows = chain()
    with tempfile.TemporaryDirectory() as tmp, connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version_num"]).stdout.strip()
        require(160000 <= int(version) < 170000, "PostgreSQL 16 required")
        native(psql, rows)
        static(rows, Path(tmp))
    print(f"PASS: {len(rows)} PREPARE/EXECUTE/DEALLOCATE session transitions and native registries, "
          f"3 execution descriptors and results, 6 registry/budget guards, 4 parser boundaries, PostgreSQL {version}")


if __name__ == "__main__":
    main()
