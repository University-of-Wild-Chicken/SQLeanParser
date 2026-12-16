#!/usr/bin/env python3
"""Replay SQL PREPARE, EXECUTE and DEALLOCATE with exact descriptors in a private PostgreSQL 16 session."""
import argparse
from copy import deepcopy
from dataclasses import dataclass, replace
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
UNTYPED = "PREPARE untyped AS SELECT $1::int"
INFERRED = "PREPARE inferred(int) AS SELECT $2::int"
REPEATED = "PREPARE repeat_arg AS SELECT $1::int, $1::text"
INT4 = (("int4", "int32", True, "integer"),)
AGE = (("age", "int32", False, "integer"),)


@dataclass(frozen=True)
class Case:
    sql: str
    after: tuple
    status: str = "valid"
    sqlstate: str = "00000"
    cols: tuple = ()
    rows: tuple = ()


def chain():
    p = (PREP,)
    both = (SECOND, PREP)
    quoted = 'PREPARE "prepare" AS SELECT 7 AS seven'
    return [
        Case(PREP, p), Case(SECOND, both),
        Case("EXECUTE p(1+2, 'hello')", both, cols=COLS, rows=("3|hello",)),
        Case("EXECUTE p(NULL,NULL)", both, cols=COLS, rows=("|",)),
        Case('EXECUTE "Case Plan"', both, cols=AGE, rows=("24",)),
        Case('EXECUTE "Case Plan"(1/0)', both, cols=AGE, rows=("24",)),
        Case('EXECUTE "Case Plan"(undeclared)', both, cols=AGE, rows=("24",)),
        Case('EXECUTE "Case Plan"((SELECT missing))', both, cols=AGE, rows=("24",)),
        Case('EXECUTE "Case Plan"(1,2)', both, cols=AGE, rows=("24",)),
        Case('EXECUTE "Case Plan"(count(*))', both, cols=AGE, rows=("24",)),
        Case('EXECUTE "Case Plan"($555)', both, cols=AGE, rows=("24",)),
        Case("EXECUTE p(1)", both, "invalid", "42601"),
        Case("EXECUTE p(1, 'x', NULL)", both, "invalid", "42601"),
        Case("EXECUTE p((SELECT 1),'x')", both, "invalid", "0A000"),
        Case("EXECUTE p(1.4,TRUE)", both, cols=COLS, rows=("1|true",)),
        Case("EXECUTE p(no_such_col,'x')", both, "invalid", "42703"),
        Case("EXECUTE p(-1.5,false)", both, cols=COLS, rows=("-2|false",)),
        Case("EXECUTE p('12',4)", both, cols=COLS, rows=("12|4",)),
        Case("EXECUTE p(NULL::numeric,1.2)", both, cols=COLS, rows=("|1.2",)),
        Case("EXECUTE p(1::bigint,1::int)", both, cols=COLS, rows=("1|1",)),
        Case("EXECUTE p('1.1'::text,'x')", both, "invalid", "42804"),
        Case("EXECUTE p('42.4','x')", both, "invalid", "22P02"),
        Case("EXECUTE p('2147483648','x')", both, "invalid", "22003"),
        Case("EXECUTE p(a.id,'x')", both, "invalid", "42P01"),
        Case("EXECUTE p($1,'x')", both, "invalid", "42P02"),
        Case("EXECUTE p(count(*),'x')", both, "invalid", "42803"),
        Case("EXECUTE p(1,row_number() OVER ())", both, "invalid", "42P20"),
        Case("EXECUTE p(1,(SELECT missing))", both, "invalid", "0A000"),
        Case("EXECUTE p(1,EXISTS (SELECT missing))", both, "invalid", "0A000"),
        Case("EXECUTE p(1,ARRAY(SELECT missing))", both, "invalid", "0A000"),
        Case("EXECUTE p((SELECT 1))", both, "invalid", "42601"),
        Case("EXECUTE p(missing)", both, "invalid", "42601"),
        Case("EXECUTE p(true,missing)", both, "invalid", "42804"),
        Case("EXECUTE p('wrong',missing)", both, "invalid", "22P02"),
        Case("EXECUTE p(4000000000::bigint,(SELECT 1))", both, "invalid", "0A000"),
        Case("PREPARE p AS SELECT 9", both, "invalid", "42P05"),
        Case("EXECUTE missing", both, "invalid", "26000"),
        Case("DEALLOCATE missing", both, "invalid", "26000"),
        Case("PREPARE bad AS SELECT absent FROM users", both, "invalid", "42703"),
        Case(UNTYPED, (UNTYPED, *both)),
        Case("EXECUTE untyped(7)", (UNTYPED, *both), cols=INT4, rows=("7",)),
        Case("DEALLOCATE untyped", both),
        Case(INFERRED, (INFERRED, *both)),
        Case("EXECUTE inferred(6,7)", (INFERRED, *both), cols=INT4, rows=("7",)),
        Case("DEALLOCATE inferred", both),
        Case("PREPARE hole AS SELECT $2::int", both, "invalid", "42P18"),
        Case(REPEATED, (REPEATED, *both)),
        Case("EXECUTE repeat_arg(5)", (REPEATED, *both),
             cols=(*INT4, ("text", "text", True, "text")), rows=("5|5",)),
        Case("DEALLOCATE repeat_arg", both),
        Case(MODDED, (MODDED, *both)), Case("DEALLOCATE modded", both),
        Case("PREPARE placeholders(int) AS SELECT ?", both, "invalid", "42601"),
        Case("DEALLOCATE PREPARE p", (SECOND,)),
        Case("EXECUTE p(1,'x')", (SECOND,), "invalid", "26000"),
        Case(quoted, (quoted, SECOND)), Case("DEALLOCATE prepare", (SECOND,)),
        Case("DEALLOCATE PREPARE ALL", ()), Case("DEALLOCATE ALL", ()),
    ]


def report(sql, state_path, status="valid", depth=1024, tier="contract"):
    args = ["--assurance", tier, "--schema", str(BASIC_SCHEMA), "--max-depth", str(depth)]
    if state_path is not None:
        args += ["--prepared-state", str(state_path)]
    proc = invoke(args, stdin=sql)
    require(not proc.stderr, f"{sql}: {proc.stderr}")
    obj = strict_json(proc.stdout)
    require((proc.returncode, obj["status"], obj["profile"], obj["assurance"]) ==
            (EXIT_CODES[status], status, PROFILE, "declarative" if tier == "contract" else "executable"), f"{sql}: {obj}")
    if status not in ("valid", "checked"):
        require(obj["evidence"] == "none" and obj["diagnostic"]["code"]
                and "outputPreparedState" not in obj and "outputColumns" not in obj, f"{sql}: {obj}")
    else:
        require(obj["evidence"] == ("declarative-derivation" if tier == "contract" else "checker-acceptance") and obj["catalogUnchanged"] is True, f"{sql}: {obj}")
    return obj


def rendered(rows):
    translations = {}
    result = []
    for row in rows:
        if "?" in row.sql:
            # The anonymous placeholder is a non-PostgreSQL syntax control.
            result.append(replace(row, after=tuple(translations[q] for q in row.after)))
            continue
        proc = invoke(["--postgres-typed"], stdin=row.sql)
        item, = strict_json(proc.stdout)["statements"]
        sql = item["canonical"].removesuffix(";")
        require(item["ast"].get("prepared") is not None and proc.returncode == 0, row.sql)
        translations[row.sql] = sql
        result.append(replace(row, sql=sql, after=tuple(translations[q] for q in row.after)))
    return result


def static(rows, tmp, source):
    path = tmp / "registry.json"
    path.write_text('{"statements":[]}')
    original = None
    for row, original_row in zip(rows, source, strict=True):
        out = report(row.sql, path, row.status)
        checked = report(row.sql, path, {"valid": "checked", "invalid": "rejected"}[row.status], tier="checked")
        for key in ["diagnostic", "outputColumns", "outputCollations", "outputPreparedState"]:
            require(checked.get(key) == out.get(key), (key, row.sql, checked, out))
        if row.status == "invalid" and (original_row.sql.startswith("EXECUTE p(") and original_row.after == (SECOND, PREP)
                                        or row.sql.startswith("PREPARE ") and row.sqlstate == "42P18"):
            require(out["diagnostic"]["code"] == "postgresql." + row.sqlstate, (row, out))
        if row.status == "valid":
            state = out["outputPreparedState"]
            require([item["sql"] for item in state["statements"]] == list(row.after), f"{row.sql}: {state}")
            require(out["outputColumns"] == [{"name": n, "type": t, "nullable": null}
                    for n,t,null,_ in row.cols] and out["outputCollations"] ==
                    ["default" if t == "text" else None for _,t,_,_ in row.cols], f"{row.sql}: {out}")
            path.write_text(json.dumps(state))
            if original_row.sql in (UNTYPED, INFERRED, REPEATED):
                count = 2 if original_row.sql == INFERRED else 1
                require(state["statements"][0]["parameterTypes"] == ["INTEGER"] * count, state)
                bad = deepcopy(state)
                bad["statements"][0]["parameterTypes"][-1] = "TEXT"
                path.write_text(json.dumps(bad))
                rejected = report("DEALLOCATE ALL", path, "invalid")
                require(rejected["diagnostic"]["code"] == "prepared_registry", rejected)
                path.write_text(json.dumps(state))
            if original_row.sql == PREP:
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


def native(psql, rows, source):
    cmd = ["BEGIN;", "CREATE SCHEMA prep;", "SET LOCAL search_path=prep,pg_catalog;",
           "SET LOCAL statement_timeout='5s';", *table_setup(json.loads(BASIC_SCHEMA.read_text()), False),
           "INSERT INTO users(id, age, name, city) VALUES (1,24,'first','here');",
           "CREATE FUNCTION pg_temp.state(q text) RETURNS text LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; "
           "RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;"]
    expected = []
    all_names = {MODDED: "modded", PREP: "p", SECOND: "Case Plan", 'PREPARE "prepare" AS SELECT 7 AS seven': "prepare"}
    all_names.update({UNTYPED: "untyped", INFERRED: "inferred", REPEATED: "repeat_arg"})
    all_names = {row.sql: all_names[raw.sql] for row, raw in zip(rows, source, strict=True) if raw.sql in all_names}
    signature = {"p": "{integer,text}", "modded": '{"character varying"}', "untyped": "{integer}",
                 "inferred": "{integer,integer}", "repeat_arg": "{integer}"}
    for i,row in enumerate(rows):
        tag = f"row-{i}"
        cmd += ["\\echo " + tag, "SELECT pg_temp.state(" + sql_literal(row.sql) + ");"]
        expected += [tag, row.sqlstate]
        if row.cols:
            cmd += [row.sql, "\\gdesc", row.sql + ";"]
            expected.extend(n + "|" + pgtype for n,_,_,pgtype in row.cols)
            expected.extend(row.rows)
        cmd.append("SELECT name||'|'||parameter_types::text FROM pg_prepared_statements ORDER BY name COLLATE \"C\";")
        expected.extend(name + "|" + signature.get(name, "{}")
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
        for forms in (rows, rendered(rows)):
            native(psql, forms, rows)
            static(forms, Path(tmp), rows)
    print(f"PASS: {len(rows)} PREPARE/EXECUTE/DEALLOCATE session transitions and native registries, "
          f"{sum(bool(r.cols) for r in rows)} execution descriptors and results per run, both tiers and spellings, PostgreSQL {version}")


if __name__ == "__main__":
    main()
