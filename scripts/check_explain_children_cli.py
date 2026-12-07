#!/usr/bin/env python3
"""Check PostgreSQL 16 EXPLAIN child analysis, plan descriptions, and ANALYZE side effects."""
import argparse
from dataclasses import replace
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import BASIC_SCHEMA, EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_explain_cli import Case, native as native_cases
from check_materialization_cli import OWNER, PREFIX, bootstrap, compare, snapshot
from check_postgresql_cli import connection, run
from check_prepared_cli import report as prepared_report


# WITH enclosing a write is represented independently from WITH enclosing an ordinary SELECT.
DML = [
    Case("EXPLAIN INSERT INTO users(id,age,name,city) VALUES(2,24,'a','b') RETURNING id"),
    Case("EXPLAIN ANALYZE UPDATE users SET age=30 RETURNING age"),
    Case("EXPLAIN (FORMAT JSON) DELETE FROM users WHERE id=1", result_type="json"),
    Case("EXPLAIN MERGE INTO users u USING users v ON u.id=v.id WHEN MATCHED THEN DO NOTHING"),
    Case("EXPLAIN WITH u AS (UPDATE users SET age=42 RETURNING id) SELECT * FROM u"),
    Case("EXPLAIN DECLARE c SCROLL CURSOR FOR SELECT id FROM users"),
    Case("EXPLAIN ANALYZE DECLARE c CURSOR WITH HOLD FOR SELECT * FROM users"),
    Case("EXPLAIN REFRESH MATERIALIZED VIEW missing"),
    Case("EXPLAIN ANALYZE REFRESH MATERIALIZED VIEW CONCURRENTLY absent.missing WITH NO DATA"),
    Case("EXPLAIN UPDATE users SET absent=3", "invalid", "42703"),
    Case("EXPLAIN DELETE FROM missing", "invalid", "42P01"),
    Case("EXPLAIN DECLARE c CURSOR FOR SELECT absent FROM users", "invalid", "42703"),
]
CREATE = [
    # Duplicate aliases are checked when a destination is actually created.
    Case("EXPLAIN CREATE TABLE ct_copy (v,v) AS VALUES (1,2)"),
    Case("EXPLAIN ANALYZE CREATE TABLE ct_copy (v,v) AS VALUES (1,2)", "invalid", "42701"),
    Case("EXPLAIN ANALYZE CREATE TABLE ct_copy AS SELECT id,code FROM app.seed"),
    Case("EXPLAIN CREATE TABLE ct_copy AS SELECT 1 AS id", "invalid", "42P07"),
    Case("EXPLAIN CREATE TABLE IF NOT EXISTS ct_copy AS SELECT 1 AS id"),
    Case("EXPLAIN (FORMAT JSON) CREATE MATERIALIZED VIEW storage AS SELECT id FROM app.seed", result_type="json"),
    Case("EXPLAIN (ANALYZE, FORMAT XML) CREATE MATERIALIZED VIEW storage AS SELECT id FROM app.seed WITH NO DATA", result_type="xml"),
    Case("EXPLAIN ANALYZE REFRESH MATERIALIZED VIEW storage"),
]


def certificate(case, path, registry=None):
    args = ["--assurance", "contract", "--schema", str(path)]
    if registry is not None:
        args += ["--prepared-state", str(registry)]
    proc = invoke(args, stdin=case.sql)
    assert proc.stdout and not proc.stderr, (case.sql, proc.stderr)
    obj = json.loads(proc.stdout)
    assert (obj["status"], obj["profile"], proc.returncode) == (
        case.status, "sqlean-pg16-explain-v0.1", EXIT_CODES[case.status]), (case, obj)
    if case.status == "valid":
        assert obj["outputColumns"] == [{"name":"QUERY PLAN", "type":case.result_type, "nullable":False}], obj
        assert obj["outputCollations"] == ["default" if case.result_type == "text" else None], obj
    else:
        assert obj["evidence"] == "none" and "outputMaterializationState" not in obj, obj
    return obj


def check_prepared(db, registry, pretty):
    definition = "PREPARE p(int) AS SELECT $1 AS id"
    registry.write_text(json.dumps(prepared_report(definition, None)["outputPreparedState"]))
    for case in (Case("EXPLAIN (FORMAT JSON) EXECUTE p(3)",result_type="json"),
                 Case("EXPLAIN EXECUTE p", "invalid", "42601"),
                 Case("EXPLAIN EXECUTE missing", "invalid", "26000")):
        case = replace(case, sql=canonical(case.sql)) if pretty else case
        certificate(case, BASIC_SCHEMA, registry)
        sql = definition + "; " + case.sql
        native(db, sql, None if case.status == "valid" else case.sqlstate)
        if case.status == "valid":
            lines = run([*db, "-XqAt","-v","ON_ERROR_STOP=1"],
                        input=definition+";\n"+case.sql.rstrip(";")+"\n\\gdesc\n").stdout.splitlines()
            assert lines == ["QUERY PLAN|json"], (sql, lines)


def check_writes(db, pretty):
    def sql(source):
        return (canonical(source) if pretty else source).rstrip(";")
    plan = sql("EXPLAIN UPDATE users SET age=3")
    analyze = sql("EXPLAIN ANALYZE UPDATE users SET age=4")
    lines = native(db, "CREATE TEMP TABLE users(age integer); INSERT INTO users VALUES (2); "
                   +plan+"; SELECT 'after-plan='||age FROM users; "+analyze+"; SELECT 'after-analyze='||age FROM users;")
    assert [line for line in lines.splitlines() if line.startswith("after-")] == ["after-plan=2","after-analyze=4"]
    declared = sql("EXPLAIN ANALYZE DECLARE c CURSOR FOR SELECT 1")
    assert native(db, declared+"; SELECT count(*) FROM pg_cursors WHERE name='c'").splitlines()[-1] == "0"


def check_creation(db, path, pretty):
    bootstrap(db)
    for case in CREATE:
        case = replace(case, sql=canonical(case.sql)) if pretty else case
        before,_ = snapshot(db,OWNER,{})
        path.write_text(json.dumps({"tables":[],"materializationState":before}))
        report = certificate(case,path)
        pre = PREFIX+"SET ROLE "+OWNER+"; "
        if case.status == "valid":
            line = run([*db,"-XqAt","-v","ON_ERROR_STOP=1"],
                       input=pre+"\n"+case.sql.rstrip(";")+"\n\\gdesc\n").stdout.strip()
            assert line == "QUERY PLAN|"+case.result_type,(case.sql,line)
        native(db,pre+case.sql, None if case.status == "valid" else case.sqlstate)
        after,_ = snapshot(db,OWNER,{})
        if case.status == "valid":
            assert report["catalogUnchanged"] == (before == after),(case.sql,report,before,after)
        compare(db,case.sql,report.get("outputMaterializationState",before),after)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        for pretty in (False,True):
            with connection(args) as db:
                assert native(db,"SHOW server_version_num").startswith("16")
                rows = [replace(case,sql=canonical(case.sql)) for case in DML] if pretty else DML
                for case in rows:
                    certificate(case,BASIC_SCHEMA)
                native_cases(db,rows)
                check_prepared(db,Path(tmp)/"prepared.json",pretty)
                check_writes(db,pretty)
                check_creation(db,Path(tmp)/"materialization.json",pretty)
    print(f"PASS: {2*(len(DML)+len(CREATE)+3)} EXPLAIN child comparisons on original and canonical SQL, "
          "including prepared signatures, cursor absence, row effects, and stored materialization state")


if __name__ == "__main__":
    main()
