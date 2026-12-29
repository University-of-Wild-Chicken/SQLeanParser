#!/usr/bin/env python3
"""Compare PL/pgSQL PERFORM on compound queries with PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_written_assignments_cli import check_pair, typed
from check_postgresql_grammar_cli import require


PROBE = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
         / "2026-12-22-written-assignments/perform-syntax.json")
PROBE_SHA256 = "4eb0103e0f646120435da03f589d33d49207baf054d58f76a05aaa21717ad9ec"


def examples():
    data = PROBE.read_bytes()
    require(sha256(data).hexdigest() == PROBE_SHA256, "unreviewed PERFORM probe")
    return json.loads(data)["rows"]


def native(db, text, expected="00000", invoke=None):
    with db.transaction(force_rollback=True):
        try:
            db.execute(text)
            if invoke:
                require(db.execute(invoke).fetchall() == [(True,)], text)
        except psycopg.Error as exc:
            require(exc.sqlstate == expected, (text, expected, exc.sqlstate))
        else:
            require(expected == "00000", (text, expected))


def query(item):
    node = item["ast"]["doBlock"]["body"]
    if node["constructor"] == "declared":
        node = node["body"]
    require(node["constructor"] == "performRows", node)
    return node["query"]


def compare(args, db, path):
    counts, direct = Counter(), {}
    for prev in examples():
        text, case = prev["sql"], prev["case"]
        native(db, text)
        if args.baseline and prev["parse"] == "typed-unavailable":
            typed(args.binary, path, text, "set operations in PERFORM")
            counts["prior-gap"] += 1
            continue
        if args.baseline:
            item = typed(args.binary, path, text)
            static = item["static"]
            require(static["status"] == "unsupported" and
                    static["diagnostic"]["code"] == "plpgsql_query_shape", static)
            counts["prior-deferred"] += 1
        else:
            item, _ = check_pair(args.binary, path, text, "valid")
            q = query(item)
            tag = case.split("-")[0]
            if case.endswith("-derived"):
                source = q["body"]["select"]["source"]
                require(source["query"] == direct[tag], case)
            else:
                require(q["body"]["constructor"] == "set" and "PERFORM (" not in item["canonical"], case)
                direct[tag] = q
            counts["valid"] += 1
        native(db, item["canonical"])
    expected = {"prior-gap": 7, "prior-deferred": 6} if args.baseline else {"valid": 13}
    require(counts == expected, counts)
    print("PostgreSQL 16.15 PERFORM comparison", dict(counts))


# Native ROW_COUNT and FOUND distinguish different groupings of the same tokens.
ROWS = [
    ("1 UNION SELECT 2 INTERSECT SELECT 3 EXCEPT SELECT 4", 1),
    ("1 INTERSECT ALL SELECT 2 UNION SELECT 1", 1),
    ("1 EXCEPT (SELECT 1 UNION SELECT 2)", 0),
    ("1 UNION SELECT 1 ORDER BY 1 FETCH FIRST 1 ROW ONLY", 1),
    ("1 UNION ALL SELECT 1 ORDER BY 1 FETCH FIRST 1 ROW WITH TIES", 2),
    ("i UNION SELECT 2 ORDER BY 1 FETCH FIRST 1 ROW WITH TIES", 1),
    ("1 AS a UNION SELECT 2 ORDER BY a", 2),
    ("i UNION SELECT i+1", 2),
    ("i UNION SELECT i+1 LIMIT i", 1),
    ("i UNION SELECT v FROM (VALUES (1),(3)) AS t(v)", 2),
    ("i UNION ALL SELECT 2 INTERSECT SELECT i EXCEPT VALUES (3)", 1),
    ("v FROM (SELECT i AS v UNION SELECT 2) s", 2),
    ("1 UNION SELECT NULL", 2),
    ("'1' UNION SELECT 1", 1),
    ("i UNION SELECT 1 WHERE false OFFSET i LIMIT 5", 0),
    ("i UNION SELECT i ORDER BY i", 1),
    ("i UNION SELECT v FROM (WITH x AS (SELECT 1) SELECT * FROM x) t(v)", 1),
    ("1 UNION SELECT 1 UNION (SELECT i EXCEPT SELECT 0 ORDER BY 1 OFFSET 0 LIMIT 1)", 1),
    ("1 UNION SELECT 1 UNION (WITH x AS (SELECT 3) SELECT * FROM x)", 2),
]
ERRORS = [
    ("'x' UNION SELECT 1", "postgresql.22P02", "22P02"),
    ("1 UNION SELECT 2 ORDER BY 1+1", "set_order_expression", "0A000"),
    ("1 UNION SELECT 1,2", "set_width", "42601"),
    ("1 UNION SELECT false", "set_common_type", "42804"),
    ("1 UNION SELECT 1 ORDER BY 2", "order_position", "42P10"),
    ("1 UNION SELECT 2 FOR UPDATE", "locking_set_operation", "0A000"),
    ("i UNION SELECT i FROM (VALUES(1)) s(i)", "postgresql.42702", "42702"),
    ("i UNION SELECT a FROM missing", "relation_binding", "42P01"),
    ("i UNION SELECT $2", "postgresql.42P02", "42P02"),
    ("1 UNION SELECT i FROM (VALUES (1)) AS t(i) WHERE FALSE", "postgresql.42702", "42702"),
    ("i UNION ALL SELECT 2 AS c ORDER BY c", "set_order_name", "42703"),
]


def controls(binary, db, path):
    def block(sql, after=""):
        return f"DO $$ DECLARE i int := 1; n bigint; BEGIN PERFORM {sql}; {after} END $$"

    for sql, count in ROWS:
        text = block(sql, f"GET DIAGNOSTICS n = ROW_COUNT; IF n IS DISTINCT FROM {count} OR "
                          f"FOUND IS DISTINCT FROM {str(count > 0).lower()} THEN RAISE EXCEPTION 'bad count'; END IF;")
        original, _ = check_pair(binary, path, text, "valid")
        for source in (text, original["canonical"]):
            native(db, source)
    for sql, code, state in ERRORS:
        text = block(sql)
        original, _ = check_pair(binary, path, text, "invalid", code)
        for source in (text, original["canonical"]):
            native(db, source, state)
    windows = [
        ("row_number() OVER w WINDOW w AS ()", "valid", None, "00000"),
        ("count(*) OVER w FROM (VALUES(1),(2)) s(k) WINDOW w AS (ORDER BY k)", "valid", None, "00000"),
        ("row_number() OVER missing WINDOW w AS ()", "invalid", "postgresql.42704", "42704"),
        ("row_number() OVER w WINDOW w AS (), w AS ()", "invalid", "postgresql.42P20", "42P20"),
        ("row_number() OVER w FROM (VALUES(1)) s(k) WINDOW w AS (ORDER BY nope)", "invalid", "column_binding", "42703"),
        ("row_number() OVER w WINDOW w AS (ORDER BY 1)", "unsupported", "window.declarations", "00000"),
        ("row_number() OVER w WINDOW w AS (ORDER BY i)", "unsupported", "plpgsql_query_expression", "00000"),
    ]
    for sql, status, code, state in windows:
        text = block(sql)
        original, _ = check_pair(binary, path, text, status, code)
        for source in (text, original["canonical"]):
            native(db, source, state)
    print("ROW_COUNT and FOUND controls", len(ROWS), "error controls", len(ERRORS), "window controls", len(windows))


SELECTS = [
    ("1 UNION SELECT 1 INTO i", "i=1"),
    ("1 INTO STRICT i UNION SELECT 1", "i=1"),
    ("INTO i 3 EXCEPT SELECT 3", "i IS NULL AND NOT FOUND"),
    ("4 INTERSECT SELECT 4 INTO STRICT i", "i=4 AND FOUND"),
    ("1 UNION ALL SELECT i+2 ORDER BY 1 DESC LIMIT 1 INTO i", "i=3"),
    ("i UNION SELECT 2 ORDER BY 1 FETCH FIRST 1 ROW WITH TIES INTO i", "i=1"),
    ("1,2 INTO STRICT i,j UNION SELECT 1,2", "i=1 AND j=2"),
    ("1 UNION SELECT 2 INTO i ORDER BY 1 DESC", "i=2"),
]


def select_into(args, db, path):
    for body, check in SELECTS:
        sql = f"DO $$ DECLARE i int := 1; j int; BEGIN SELECT {body}; ASSERT {check}; END $$"
        native(db, sql)
        if args.baseline:
            typed(args.binary, path, sql, "SELECT INTO with a set operation")
            continue
        original, _ = check_pair(args.binary, path, sql, "valid")
        stmt = original["ast"]["doBlock"]["body"]["body"]
        require(stmt["constructor"] == "intoRows" and stmt["strict"] == ("STRICT" in body), stmt)
        native(db, original["canonical"])
    print("SELECT INTO comparisons", len(SELECTS))


def bindings(binary, db, path):
    for directive, n in [("use_column", 2), ("use_variable", 1)]:
        text = (f"DO $$ #variable_conflict {directive}\nDECLARE i int := 1; n bigint; BEGIN "
                "PERFORM i UNION SELECT i FROM (VALUES (2)) AS s(i); "
                f"GET DIAGNOSTICS n = ROW_COUNT; ASSERT n={n}; END $$")
        original, _ = check_pair(binary, path, text, "valid")
        for source in (text, original["canonical"]):
            native(db, source)
    for text, state in [
        ("DO $$ DECLARE i int := 0; n int; BEGIN FOR n IN SELECT 1 UNION ALL SELECT 2 LOOP "
         "i:=i+n; END LOOP; ASSERT i=3; END $$", "00000"),
        ("DO $$ BEGIN PERFORM 1 INTERSECT SELECT 2 LIMIT -1; END $$", "2201W"),
        ("DO $$ DECLARE i int; BEGIN SELECT 1 UNION SELECT 2 INTO STRICT i; END $$", "P0003"),
    ]:
        original, _ = check_pair(binary, path, text, "valid")
        for source in (text, original["canonical"]):
            native(db, source, state)
    print("Conflict, loop and execution controls", 5)


def routines(binary, db, path):
    for sql, code in [("n UNION SELECT $1", None), ("* FROM (SELECT n UNION SELECT $1) q", None),
                      ("1 UNION SELECT 1,2", "set_width")]:
        text = ("CREATE FUNCTION f(n int) RETURNS boolean LANGUAGE plpgsql AS $$ "
                f"BEGIN PERFORM {sql}; RETURN FOUND; END $$")
        original, _ = check_pair(binary, path, text, "invalid" if code else "valid", code, stored=True)
        for source in (text, original["canonical"]):
            native(db, source)
            native(db, source, "42601" if code else "00000", "SELECT f(2)")
    for text, invoke in [
        ("CREATE PROCEDURE p(n int) LANGUAGE plpgsql AS $$ BEGIN PERFORM n UNION SELECT $1; ASSERT FOUND; END $$",
         "DO $$ BEGIN CALL p(2); END $$"),
        ("CREATE FUNCTION f(n int) RETURNS SETOF int LANGUAGE plpgsql AS $$ "
         "BEGIN RETURN QUERY SELECT n UNION ALL SELECT $1; END $$",
         "SELECT count(*)=2 AND bool_and(x=2) FROM f(2) AS q(x)"),
    ]:
        original, _ = check_pair(binary, path, text, "valid", stored=True)
        for source in (text, original["canonical"]):
            with db.transaction(force_rollback=True):
                db.execute(source)
                result = db.execute(invoke)
                if invoke.startswith("SELECT"):
                    require(result.fetchall() == [(True,)], source)
    print("Stored definitions and calls", 5)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "empty.json"
        path.write_text('{"tables":[]}')
        db.execute("SET check_function_bodies = on")
        db.execute("SET plpgsql.check_asserts = on")
        compare(args, db, path)
        select_into(args, db, path)
        if not args.baseline:
            controls(args.binary, db, path)
            bindings(args.binary, db, path)
            routines(args.binary, db, path)


if __name__ == "__main__":
    main()
