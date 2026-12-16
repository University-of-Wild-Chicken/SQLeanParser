#!/usr/bin/env python3
"""Check typed MERGE ON expressions against PostgreSQL 16.15 in isolated rollback transactions."""
import argparse
from pathlib import Path
import json
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require, strict_json


SCHEMA = {"tables": [{
    "schema": "public", "name": "target", "exposeUnqualified": True,
    "columns": [{"name": n, "type": "integer", "nullable": True} for n in ("tid", "balance")]}]}
VALUES = (0, 1, -1, 12, None)
# The expected post-state distinguishes a match (replace 10 with 11),
# an unmatched row (insert 12), and a false WHEN (leave 10 untouched).
UPDATE = (11,)
INSERT = (10, 12)
SKIP = (10,)
MATCH = (UPDATE,) * len(VALUES)
MISS = (INSERT,) * len(VALUES)
ON = (
    ("t.balance", (INSERT, UPDATE, UPDATE, UPDATE, INSERT)),
    ("s.sid", MATCH),
    ("1", MATCH),
    ("0", MISS),
    ("-1", MATCH),
    ("NULL::integer", MISS),
    ("s.sid-1", MISS),
    ("t.balance-1", (UPDATE, INSERT, UPDATE, UPDATE, INSERT)),
    ("t.balance>0", (INSERT, UPDATE, INSERT, UPDATE, INSERT)),
    ("true", MATCH),
    ("false", MISS),
)

# These are Parse/Describe controls only. Neither Bind nor Execute is sent.
# A well-typed expression can still fail when a plan is built or executed.
ANALYSIS = (
    "1::bigint", "0::smallint", "1.5::numeric", "'x'::text", "1.2::real", "1.2::double precision",
    "NULL::numeric(8,2)", "'a'::character(1)", "'a'::varchar(4)", "'x'::name", "NULL::bytea", "NULL::uuid",
    "NULL::json", "NULL::jsonb", "NULL::bit", "NULL::varbit", "NULL::date", "NULL::time", "NULL::timestamp",
    "NULL::timestamptz", "NULL::timetz", "NULL::interval", "ARRAY[1,2]", "NULL::text[]", "ARRAY[true]",
    "NULL::inet", "NULL::pg_lsn", "NULL::money", "NULL::int4range", "abs(-1)", "length('x'::text)",
    "NULL", "'x'", "(SELECT 1)", "1/0",
)


def statement(join, when=None):
    condition = "" if when is None else " AND " + when
    return ("MERGE INTO target t USING (VALUES (1)) AS s(sid) ON " + join +
            " WHEN MATCHED" + condition + " THEN UPDATE SET tid=11 "
            "WHEN NOT MATCHED THEN INSERT (tid) VALUES (12)")


def cases():
    for expr, results in ON:
        yield statement(expr), results, None, None
    yield statement("true", "true"), MATCH, None, None
    yield statement("true", "false"), (SKIP,) * len(VALUES), None, None
    # An int4 expression in ON does not introduce a Boolean cast inside
    # the condition, in WHEN or elsewhere in the statement language.
    yield statement("t.balance = false"), (), "42883", "operator_signature"
    yield statement("t.balance AND true"), (), "42804", "postgresql.42804"
    for expr in ("t.balance", "s.sid", "0::smallint", "'x'::text", "ARRAY[true]"):
        yield statement("true", expr), (), "42804", "predicate_type"
    yield statement("'bad'::int"), (), "22P02", "postgresql.22P02"
    for expr in ANALYSIS:
        yield statement(expr), (), None, None


def check_model(binary, path, source, profile, code, columns):
    def run(sql, *flags):
        proc = subprocess.run([binary, *flags, "--schema", str(path)], input=sql,
                              capture_output=True, text=True, timeout=30)
        require(not proc.stderr, (sql, proc.stderr))
        return proc.returncode, strict_json(proc.stdout)

    def check(sql):
        rc, report = run(sql, "--postgres-typed")
        require(rc == 0 and report["status"] == "typed", (sql, report))
        item, = report["statements"]
        rc, direct = run(sql, "--assurance", "contract")
        require(rc == int(code is not None) and item["static"] == direct and
                direct["profile"] == profile and direct["assurance"] == "declarative", (sql, direct, item))
        if code is None:
            require(direct["status"] == "valid" and direct["evidence"] == "declarative-derivation" and
                    direct["outputColumns"] == columns and direct["catalogUnchanged"], (sql, direct))
        else:
            require(direct["status"] == "invalid" and direct["diagnostic"]["code"] == code, (sql, direct))
        return item

    original = check(source)
    canonical = original["canonical"]
    rendered = check(canonical)
    require(rendered["ast"] == original["ast"] and rendered["canonical"] == canonical, source)
    return source, canonical


def native(db, sql, state, expected_columns, *, plan=False, expected=(), describe_only=False):
    inputs = list(zip(VALUES, expected, strict=True)) if expected else [(None, None)]
    for value, result in inputs:
        with db.transaction(force_rollback=True):
            db.execute("CREATE TABLE target(tid int,balance int)")
            db.execute("INSERT INTO target VALUES (10,%s)", (value,))
            desc = observe(db, sql, {})
            if state is not None:
                require(desc == {"status": "prepare_error", "sqlstate": state}, (sql, desc))
                continue
            require(desc == {"status": "described", "parameters": [], "columns": expected_columns}, (sql, desc))
            if describe_only:
                continue
            if plan:
                rows = db.execute(sql).fetchall()
                require(any("Merge on" in line for line, in rows), (sql, rows))
                result = SKIP
            else:
                count = db.execute(sql).rowcount
                require(count == int(result != SKIP), (sql, value, count))
            rows = tuple(tid for tid, in db.execute("SELECT tid FROM target ORDER BY tid"))
            require(rows == result, (sql, value, rows, result))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args, utc=True) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
            autocommit=True, options="-c statement_timeout=5000") as db:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "catalog.json"
        path.write_text(json.dumps(SCHEMA))
        plans = [{"name": "QUERY PLAN", "type": "text", "nullable": False}]
        executed = passive = errors = 0
        for sql, expected, state, code in cases():
            forms = check_model(args.binary, path, sql, "sqlean-pg16-mutation-v0.1", code, [])
            explain = check_model(args.binary, path, "EXPLAIN " + sql, "sqlean-pg16-explain-v0.1", code, plans)
            for plan, command in zip(explain, forms, strict=True):
                passive_only = not expected and state is None
                native(db, plan, state, [["QUERY PLAN", "text"]], plan=True, describe_only=passive_only)
                native(db, command, state, [], expected=expected, describe_only=passive_only)
                passive += 2 * int(passive_only)
                errors += 2 * int(state is not None)
                executed += len(expected)
        for source, code in (("SELECT 1 WHERE 1", "predicate_type"),
                             ("SELECT 1 FROM target t JOIN target s ON t.balance", "join_predicate_type")):
            for sql in check_model(args.binary, path, source, "sqlean-basic-select-v0.37", code, []):
                native(db, sql, "42804", [])
        require((executed, passive, errors) == (130, 140, 32), (executed, passive, errors))
        print(f"PostgreSQL 16.15 matched MERGE and EXPLAIN in both spellings with {executed} rollback executions, "
              f"{passive} Parse/Describe-only checks, {errors} analysis errors and the JOIN and WHERE controls.")


if __name__ == "__main__":
    main()
