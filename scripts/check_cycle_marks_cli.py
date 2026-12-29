#!/usr/bin/env python3
"""Check CYCLE mark resolution in SELECTs and SQL-language functions.

Use PostgreSQL 16.15 Parse/Describe on both spellings. Routine creation
and the domain shadow controls are confined to rolled-back transactions.
No recursive query is executed and no SQL routine is invoked.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import pq

from check_assurance_cli import EXE, EXIT_CODES
from check_initial_grammar_contexts_cli import CYCLE, MISSING_TYPE, probes
from check_postgresql_cli import connection
from check_prepared_materialization_cli import invoke


BASE = "WITH RECURSIVE w(n) AS (VALUES(1) UNION ALL SELECT n+1 FROM w WHERE n<3) "
ALT = "WITH RECURSIVE t(x) AS (SELECT 1 UNION ALL SELECT x+1 FROM t WHERE x<10) "
PROFILE = "sqlean-basic-select-v0.37"
STOCK_TYPES = {
    (16, -1): "bool", (17, -1): "bytea", (20, -1): "bigint", (21, -1): "smallint",
    (23, -1): "int32", (25, -1): "text", (700, -1): "real", (701, -1): "double precision",
    (1042, -1): "bpchar", (1042, 6): "char(2)", (1043, -1): "varchar", (1043, 6): "varchar(2)",
    (1082, -1): "date", (1186, -1): "interval", (1186, (0x7FFF << 16) + 1): "interval(1)",
    (1560, -1): "bit", (1560, 2): "bit(2)", (1562, -1): "bit varying",
    (1700, -1): "numeric", (1700, (5 << 16) + 2 + 4): "numeric(5,2)",
    (1700, (3 << 16) + 1 + 4): "numeric(3,1)", (2249, -1): "record",
    (2287, -1): "record[]", (2950, -1): "uuid", (3802, -1): "jsonb",
}
MARKS = (
    ("00000", "1.25 DEFAULT 2.75"),
    ("00000", "1 DEFAULT 1.25"),
    ("00000", "1.25 DEFAULT 1"),
    ("00000", "1.25 DEFAULT NULL"),
    ("00000", "NULL DEFAULT 1.25"),
    ("00000", "1 DEFAULT NULL"),
    ("00000", "NULL DEFAULT 2"),
    ("00000", "NULL DEFAULT NULL"),
    ("00000", "1 DEFAULT '123'"),
    ("00000", "'5' DEFAULT 1"),
    ("00000", "'123' DEFAULT 2147483648"),
    ("22P02", "2 DEFAULT 'oops'"),
    ("00000", "1.25 DEFAULT '1.1'"),
    ("00000", "'2.2' DEFAULT 3.4"),
    ("22P02", "'bad' DEFAULT 4.0"),
    ("00000", "true DEFAULT false"),
    ("00000", "true DEFAULT 'yes'"),
    ("00000", "'yes' DEFAULT true"),
    ("22P02", "false DEFAULT 'huh'"),
    ("00000", "NULL DEFAULT false"),
    ("42804", "true DEFAULT 1"),
    ("42804", "2 DEFAULT FALSE"),
    ("00000", "B'1' DEFAULT B'010'"),
    ("00000", "X'1' DEFAULT X'f'"),
    ("00000", "X'f' DEFAULT B'1'"),
    ("00000", "B'011' DEFAULT NULL"),
    ("00000", "B'1' DEFAULT '11'"),
    ("00000", "'01' DEFAULT X'1'"),
    ("22P02", "'bad' DEFAULT B'1'"),
    ("42804", "B'1' DEFAULT 1"),
    ("00000", "2147483648 DEFAULT 1.0"),
    ("00000", "9223372036854775808 DEFAULT 3"),
    ("00000", "1e10 DEFAULT 1"),
    ("00000", "1e-4 DEFAULT 1.1"),
    ("00000", "int '42' DEFAULT 3"),
    ("00000", "smallint '3' DEFAULT 1"),
    ("00000", "smallint '3' DEFAULT smallint '4'"),
    ("00000", "bigint '88' DEFAULT 1"),
    ("22P02", "int 'bad' DEFAULT NULL"),
    ("22003", "int '2147483648' DEFAULT false"),
    ("00000", "decimal '1.2' DEFAULT 3"),
    ("00000", "numeric(5,2) '1.23' DEFAULT numeric(5,2) '4.55'"),
    ("00000", "numeric(5,2) '1.23' DEFAULT 3.0"),
    ("00000", "numeric(5,2) '1.23' DEFAULT NULL"),
    ("00000", "varchar(2) 'long' DEFAULT varchar(2) 'x'"),
    ("00000", "varchar(3) 'ab' DEFAULT varchar(2) 'x'"),
    ("00000", "varchar 'a' DEFAULT 'x'"),
    ("00000", "text 'foo' DEFAULT '2.3'"),
    ("42804", "text 'foo' DEFAULT 1"),
    ("00000", "bool 'on' DEFAULT false"),
    ("00000", "boolean 'yes' DEFAULT 'no'"),
    ("00000", "date '2024-02-29' DEFAULT date '2024-01-01'"),
    ("22008", "date '2024-02-30' DEFAULT false"),
    ("00000", "interval '1 day' DEFAULT interval '3 days'"),
    ("00000", "interval(1) '1s' DEFAULT interval(1) '2s'"),
    ("22007", "interval 'bad' DEFAULT 1.0"),
    ("42804", "interval 'year_5' DEFAULT 1.0"),
    ("42883", "point '(0,0)' DEFAULT point '(2,1)'"),
    ("22P02", "point 'oops' DEFAULT point '(2,1)'"),
    ("42804", "point '(2,1)' DEFAULT 1.0"),
    ("42883", "json '1' DEFAULT json '2'"),
    ("00000", "jsonb '1' DEFAULT jsonb '2'"),
    ("22P02", "uuid 'oops' DEFAULT 1.0"),
    ("00000", "bit(2) '11' DEFAULT bit(2) '10'"),
    ("00000", "varbit '1' DEFAULT B'1'"),
    ("42804", "bit '11' DEFAULT 1"),
    ("42804", "1 DEFAULT bit '11'"),
    ("42804", "1.2 DEFAULT true"),
    ("42804", "false DEFAULT 1.2"),
    ("42804", "1.2 DEFAULT X'f'"),
    ("42804", "X'1' DEFAULT 1.2"),
    ("00000", "real '1.3' DEFAULT 1.2"),
    ("00000", "double precision '2' DEFAULT 1.2"),
    ("00000", "1 DEFAULT 2147483648"),
    ("00000", "'x' DEFAULT 'y'"),
    ("00000", "NULL DEFAULT 'x'"),
    ("00000", "'x' DEFAULT NULL"),
)
# Exercise same-category failures, unequal bit identities, input order
# and legal typmods whose input functions are applied before coercion.
MORE = (
    ("22015", "interval 'mystery_9223372036855' DEFAULT 1.25"),
    ("22007", "interval 'mystery_9223372036854' DEFAULT 1.25"),
    ("42846", "bytea '1' DEFAULT json '1'"),
    ("42846", "json '1' DEFAULT jsonb '1'"),
    ("42846", "jsonb '1' DEFAULT json '1'"),
    ("42846", "uuid '00000000-0000-0000-0000-000000000000' DEFAULT jsonb '1'"),
    ("42804", "json '1' DEFAULT point '(1,2)'"),
    ("00000", "bit '1' DEFAULT varbit '0'"),
    ("00000", "varbit '0' DEFAULT bit '1'"),
    ("00000", "varchar(2) 'ab' DEFAULT text 'x'"),
    ("00000", "char(2) 'ab' DEFAULT varchar(2) 'ab'"),
    ("00000", "bytea '1' DEFAULT bytea '1'"),
    ("00000", "uuid '00000000-0000-0000-0000-000000000000' DEFAULT uuid '00000000-0000-0000-0000-000000000000'"),
    ("22P02", "int 'oops' DEFAULT interval 'bad'"),
    ("22007", "'oops' DEFAULT interval 'bad'"),
    ("22007", "interval 'bad' DEFAULT int 'bad'"),
    ("22023", "bit(0) '1' DEFAULT 1.2"),
    ("22023", "numeric(0) '1' DEFAULT true"),
    ("22023", "numeric(1001) '1' DEFAULT 1"),
    ("22023", "numeric(1,1001) '1' DEFAULT 1"),
    ("00000", "numeric(3,1) '64.1' DEFAULT numeric(3,1) '12.1'"),
    ("00000", "interval 'day_8' DEFAULT interval 'month_7'"),
    ("00000", "1e2 DEFAULT 2147483647"),
    ("00000", "B'001' DEFAULT varbit '1'"),
    ("22P02", "'bad' DEFAULT json '1'"),
    ("22003", "'-2147483649' DEFAULT 1"),
    ("22003", "smallint '33000' DEFAULT 3"),
    ("00000", "char 'miss' DEFAULT char 'yes'"),
    ("22007", "true DEFAULT date 'invalid'"),
    ("00000", "date 'infinity' DEFAULT date '2021-01-01'"),
    ("22P02", "int 'bad' DEFAULT unknown_cycle 'x'"),
    ("00000", "X'AA' DEFAULT X'FF'"),
    ("00000", "2.5 DEFAULT '1_1'"),
    ("22P02", "point '1 2' DEFAULT 1"),
    ("00000", "'2' DEFAULT NULL"),
    ("22023", "char(0) 'a' DEFAULT true"),
    ("22023", "varchar(0) 'a' DEFAULT true"),
)
SCOPES = (
    ("00000", BASE + "SEARCH BREADTH FIRST BY n SET s CYCLE n SET m TO 2.5 DEFAULT 1 USING p SELECT * FROM w"),
    ("00000", BASE + "CYCLE n SET m TO 2.5 DEFAULT 1 USING p SELECT m FROM w"),
    ("00000", BASE + "CYCLE n SET m TO 1 DEFAULT NULL USING p SELECT m FROM w"),
    ("00000", BASE + "CYCLE n SET m TO 2.5 DEFAULT 1 USING p SELECT n FROM w WHERE m=2.5"),
    ("42804", BASE + "CYCLE n SET m TO true DEFAULT 2.5 USING p SELECT missing FROM w"),
    ("42703", BASE + "CYCLE n SET m TO 2.5 DEFAULT 1 USING p SELECT missing FROM w"),
    ("00000", BASE + "CYCLE n SET m TO 2.5 DEFAULT 1 USING p SELECT m,p,n FROM w"),
    ("42601", BASE + "CYCLE nope SET m TO 2.5 DEFAULT 1 USING p SELECT * FROM w"),
    ("42701", BASE + "CYCLE n,n SET m TO 2.5 DEFAULT 1 USING p SELECT * FROM w"),
    ("42804", BASE + "CYCLE nope SET m TO true DEFAULT 1 USING p SELECT * FROM w"),
    ("42702", BASE + "CYCLE n SET n TO 2.5 DEFAULT 1 USING p SELECT * FROM w"),
    ("42601", BASE + "CYCLE n SET m TO NULL DEFAULT 1.25 USING m SELECT * FROM w"),
    ("42601", "WITH q AS (SELECT 1) CYCLE k SET m TO 1.25 DEFAULT 2.5 USING p SELECT 1"),
    ("42804", "WITH q AS (SELECT bad) CYCLE k SET m TO true DEFAULT 2.5 USING p SELECT 1"),
    ("42703", "WITH q AS (SELECT bad) CYCLE k SET m TO 1 DEFAULT 2.5 USING p SELECT 1"),
    ("22P02", "WITH q AS (SELECT bad) CYCLE k SET m TO int 'oops' DEFAULT 2.5 USING p SELECT 1"),
    ("42P19", "WITH RECURSIVE q AS (SELECT bad FROM q) CYCLE k SET m TO true DEFAULT 2.5 USING p SELECT 1"),
    ("42P19", "WITH RECURSIVE q AS (SELECT bad FROM q) CYCLE k SET m TO int 'oops' DEFAULT 2.5 USING p SELECT 1"),
    ("22P02", "WITH RECURSIVE q(k) AS (SELECT 1 UNION ALL SELECT bad FROM q) CYCLE k SET m TO int 'oops' DEFAULT 2.5 USING p SELECT 1"),
    ("42804", "WITH RECURSIVE q(k) AS (SELECT 1 UNION ALL SELECT bad FROM q) CYCLE k SET m TO true DEFAULT 2.5 USING p SELECT 1"),
    ("42P19", "WITH RECURSIVE q(k) AS (SELECT 1 UNION ALL SELECT k FROM q UNION ALL SELECT k FROM q) CYCLE k SET m TO true DEFAULT 2.5 USING p SELECT 1"),
    ("0A000", "WITH RECURSIVE q(k) AS (SELECT 1 UNION ALL SELECT k FROM q ORDER BY 1) CYCLE k SET m TO true DEFAULT 2.5 USING p SELECT 1"),
    ("42601", "WITH x AS (SELECT 1) CYCLE n SET m TO 1.25 DEFAULT 2 USING p SELECT * FROM x"),
)
FUNCTIONS = (
    ("00000", "numeric", "1.25 DEFAULT 2"),
    ("00000", "integer", "1 DEFAULT NULL"),
    ("00000", "boolean", "true DEFAULT 'no'"),
    ("22P02", "numeric", "1.25 DEFAULT 'oops'"),
    ("42804", "integer", "true DEFAULT 2.5"),
    ("22P02", "integer", "int 'oops' DEFAULT 2.5"),
    ("00000", "numeric", "int '2' DEFAULT 2.5"),
)


def samples():
    for expected, mark in MARKS:
        yield expected, BASE + f"CYCLE n SET m TO {mark} USING p SELECT * FROM w"
    for expected, mark in MORE:
        yield expected, ALT + f"CYCLE x SET m TO {mark} USING p SELECT m FROM t"
    yield from SCOPES
    for expected, typ, mark in FUNCTIONS:
        query = BASE + f"CYCLE n SET m TO {mark} USING p SELECT m FROM w"
        head = f"CREATE FUNCTION cycle_test() RETURNS {typ} LANGUAGE sql"
        yield expected, f"{head} AS $${query}$$"
        yield expected, f"{head} BEGIN ATOMIC {query}; END"


def typed(binary, sql, schema):
    result = invoke(binary, ["--postgres-typed", "--schema", schema], sql)
    assert result.returncode == 0 and not result.stderr, (sql, result.stdout, result.stderr)
    entry, = json.loads(result.stdout)["statements"]
    return entry


def forms(binary, sql, schema):
    source = typed(binary, sql, schema)
    canonical = typed(binary, source["canonical"], schema)
    for key in ("canonical", "ast", "static"):
        assert source[key] == canonical[key], (sql, key, source[key], canonical[key])
    for text in (sql, source["canonical"]):
        result = invoke(binary, ["--assurance", "checked", "--schema", schema], text)
        checked = json.loads(result.stdout)
        assert result.returncode == EXIT_CODES[checked["status"]], (text, result.stderr, checked)
        yield text, source["static"], checked


def observe(conn, sql):
    if sql.startswith("CREATE FUNCTION"):
        try:
            with conn.transaction(force_rollback=True):
                conn.execute(sql)
        except psycopg.Error as error:
            return error.sqlstate, []
        return "00000", []
    assert sql.startswith(("WITH ", "SELECT ")), sql
    with conn.transaction(force_rollback=True):
        result = conn.pgconn.prepare(b"", sql.encode())
        if result.status == pq.ExecStatus.FATAL_ERROR:
            return result.error_field(pq.DiagnosticField.SQLSTATE).decode(), []
        assert result.status == pq.ExecStatus.COMMAND_OK, (sql, result.error_message)
        desc = conn.pgconn.describe_prepared(b"")
        assert desc.status == pq.ExecStatus.COMMAND_OK, (sql, desc.error_message)
        return "00000", [(desc.fname(i).decode(), STOCK_TYPES[desc.ftype(i), desc.fmod(i)])
                         for i in range(desc.nfields)]


def compare(conn, binary, schema, sql, expected):
    for text, report, checked in forms(binary, sql, schema):
        native, columns = observe(conn, text)
        assert native == expected, (text, native, expected)
        profile = "sqlean-pg16-routine-body-v0.1" if sql.startswith("CREATE") else PROFILE
        assert report["profile"] == profile, (text, report)
        if native == "00000":
            assert report["status"] == "valid" and checked["status"] == "checked", (text, report, checked)
            assert report["evidence"] == "declarative-derivation" and report["typePrecision"] == "exact", report
            assert [(c["name"], c["type"]) for c in report["outputColumns"]] == columns, (text, columns, report)
            for col, coll in zip(report["outputColumns"], report["outputCollations"], strict=True):
                if col["name"] == "m":
                    assert col["nullable"] == ("NULL" in sql), (text, col)
                    textual = col["type"].startswith(("text", "varchar", "char(", "bpchar"))
                    assert coll == ("default" if textual else None), (text, col, coll)
            continue
        assert report["status"] == "invalid" and checked["status"] == "rejected", (text, report, checked)
        for item in (report, checked):
            diagnostic = item["diagnostic"]
            if native == "42703":
                # The existing column lookup distinguishes the missing field
                # from a CYCLE coercion error without changing its public code.
                assert diagnostic["code"] == "column_binding" and "no visible binding" in diagnostic["message"], item
            else:
                assert diagnostic["code"] == "postgresql." + native, (text, item)
            assert "outputColumns" not in item, item


def type_registry(root, suffix, *, closed, present):
    path = ["pg_catalog", "public"]
    catalog = {"searchPath": path, "closedNamespaces": path if closed else ["pg_catalog"],
               "relations": [], "enums": [], "otherTypes": []}
    if present:
        obj = {"schema": "public", "name": "witness_1"}
        if present == "enums":
            obj["labels"] = ["value_1"]
        catalog[present].append(obj)
    schema = root / (suffix + ".json")
    schema.write_text(json.dumps({"tables": [], "typeCatalog": catalog}))
    return schema


def nonrecursive(binary, sql, schema):
    for text, report, checked in forms(binary, sql, schema):
        assert report["status"] == "invalid" and checked["status"] == "rejected", text
        for item in (report, checked):
            assert item["diagnostic"]["code"] == "cycle.nonrecursive" and item["externalConditions"], item
            assert item["staticContract"]["resolution"] == "nonrecursive-cycle", item
            assert item["refutation"] == "query-clause" and "outputColumns" not in item, item
        yield text


def missing_type(conn, binary, root, empty):
    # A table descriptor alone cannot determine the first type error.
    # These definitions cannot satisfy nonrecursive WITH validity even
    # when the type exists and both constants have a common type.
    grammar = probes()
    assert MISSING_TYPE <= CYCLE
    queries = [grammar[i]["sql"] for i in sorted(MISSING_TYPE)]
    assert len(queries) == 2
    complete = type_registry(root, "closed", closed=True, present=None)
    open_path = type_registry(root, "open", closed=False, present=None)
    raw = root / "raw.json"
    raw.write_text('{"tables":[],"rawModeVariables":[]}')
    for sql in queries:
        for text, report, checked in forms(binary, sql, complete):
            assert report["profile"] == "sqlean-pg16-cycle-type-lookup-v0.1", (text, report)
            assert report["status"] == "invalid" and checked["status"] == "rejected", (text, report, checked)
            for item in (report, checked):
                assert item["diagnostic"]["code"] == "postgresql.42704" and item["externalConditions"], item
            assert observe(conn, text) == ("42704", []), text
        for schema in (empty, raw, open_path):
            rendered = list(nonrecursive(binary, sql, schema))
            assert len(rendered) == 2
    for present in ("enums", "relations", "otherTypes"):
        schema = type_registry(root, present, closed=True, present=present)
        for sql in queries:
            rendered = list(nonrecursive(binary, sql, schema))
            assert len(rendered) == 2
    # Both marks now admit numeric input. PostgreSQL reaches the
    # independent structural error even though the CTE is unused.
    with conn.transaction(force_rollback=True):
        conn.execute("CREATE DOMAIN public.witness_1 AS numeric")
        for sql in queries:
            for text in nonrecursive(binary, sql.replace("'value_1'", "'1'"), empty):
                assert observe(conn, text) == ("42601", []), text
    for typ, expected in (("text", "42804"), ("integer", "22P02")):
        with conn.transaction(force_rollback=True):
            conn.execute("CREATE DOMAIN public.witness_1 AS " + typ)
            for sql in queries:
                for text in (sql, typed(binary, sql, empty)["canonical"]):
                    assert observe(conn, text) == (expected, []), text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, connection(args) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres", autocommit=True
    ) as conn, conn.transaction(force_rollback=True):
        assert conn.info.server_version == 160015
        root = Path(tmp)
        empty = root / "empty.json"
        empty.write_text('{"tables":[]}')
        counts = Counter()
        pairs = list(samples())
        assert len({q for _, q in pairs}) == len(pairs)
        for expected, sql in pairs:
            compare(conn, args.binary, empty, sql, expected)
            counts[expected] += 1
        missing_type(conn, args.binary, root, empty)
        # Ordinary typed-string parsing still applies outside CYCLE.
        for sql in ("SELECT varchar(2) 'ab' AS label", "SELECT numeric(5,2) '12.34' AS price"):
            compare(conn, args.binary, empty, sql, "00000")
    print("PASS PostgreSQL 16.15 CYCLE mark source/canonical comparisons,",
          len(pairs), "queries and SQL function definitions,", dict(counts), "plus type-environment controls")


if __name__ == "__main__":
    main()
