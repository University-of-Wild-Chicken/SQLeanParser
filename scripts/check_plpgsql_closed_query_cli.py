#!/usr/bin/env python3
"""Check first use of relation-free integer queries and a caught USERSET on PostgreSQL 16.15."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources


def io_source():
    for src, path, _ in vendored_sources():
        if src != "src/test/regress/sql/select_parallel.sql":
            continue
        text = path.read_text()
        for kind, a, b in source_spans(text):
            if kind == "sql" and text.count("\n", 0, a) + 1 == 200:
                sql = text[a:b]
                assert hashlib.sha256(sql.encode()).hexdigest() == (
                    "d8a29baffe32c6fca9a4b09c74440cb2bfcb2956b5296585afa60367788e81e5")
                return sql
    raise AssertionError("missing pinned SET block")


def verify(path, sql, schema, expected):
    from check_plpgsql_creation_actions_cli import check_registration
    path.write_text(json.dumps(schema))
    inline = sql.lstrip().lower().startswith("do ")
    args = ["--schema", str(path)]
    for level, valid, invalid in [("contract", "valid", "invalid"), ("checked", "checked", "rejected")]:
        result = invoke(["--assurance", level, *args], stdin=sql)
        doc = json.loads(result.stdout)
        state = expected and expected.get("sqlstate")
        want = "unsupported" if expected is None else invalid if state else valid
        assert (result.returncode, doc["status"]) == (EXIT_CODES[want], want), (sql, schema, want, doc)
        if not inline:
            creation = doc.pop("creationAssurance")
            assert doc["stage"] == "plpgsql-body"
            check_registration(EXE, schema, sql, creation)
        if expected is None:
            assert "closedEntry" not in doc
        elif expected.get("rule") == "io-setting":
            fact = doc["bodyLookup"]
            assert all(fact[k] == v for k, v in expected.items()), (sql, fact)
            assert fact["priorDiagnostic"]["code"] == "guc.catalog" and doc["externalConditions"]
            assert doc["stage"] == "plpgsql-first-use"
        else:
            if state:
                assert doc["diagnostic"]["code"] == "postgresql." + state
            assert doc["externalConditions"]
            assert doc["closedEntry"] == expected, (sql, doc, expected)
        if level == "contract":
            body = doc
            if not inline:
                registration = creation
    result = invoke(["--postgres-typed", *args], stdin=sql)
    assert result.returncode == 0, result
    item, = json.loads(result.stdout)["statements"]
    static = item["static"]
    if inline:
        compilation = static.pop("inlineCompilation")
        assert compilation["stage"] == "plpgsql-inline-compilation" and compilation["status"] == "valid"
        assert static == body, item
    else:
        assert static == {**registration, "bodyAssurance": body}, item


def program(body, inline=False):
    header = "DO" if inline else "CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS"
    return f"{header} $$DECLARE x int NOT NULL := 42; {body} END$$;"


def cursor(query, count, *, close=False, inline=False):
    body = f"c CURSOR FOR SELECT {query}; BEGIN OPEN c;" + " FETCH c INTO x;"*count
    return program(body + (" CLOSE c;" if close else "") + ("" if inline else " RETURN x;"), inline)


VALUES = "i FROM (VALUES (1),(2)) AS t(i)"
MIXED = "i FROM (VALUES (NULL::int),(1),(NULL::int)) AS t(i)"
MULTI = "1 UNION ALL SELECT 2"
ZERO = "1 WHERE false"
NULL = "NULL::int"
NULL_EMPTY = "NULL::int WHERE false"


def queries():
    # PostgreSQL does not promise an order for VALUES and UNION ALL.
    # On success check membership of the observed value, never an assumed first row.
    for q, counts, first, second, record, values in [
        ("1", (1, 0), None, "22004", None, {"1"}),
        ("7-4", (1, 0), None, "22004", None, {"3"}),
        (NULL, (1, 1), "22004", "22004", None, set()),
        (ZERO, (0, 0), "22004", "22004", "2F005", set()),
        (NULL_EMPTY, (0, 0), "22004", "22004", "2F005", set()),
        ("1/0", None, "22012", "22012", "22012", set()),
        ("2147483647 + 1", None, "22003", "22003", "22003", set()),
        (MULTI, (2, 0), None, None, None, {"1", "2"}),
        (VALUES, (2, 0), None, None, None, {"1", "2"}),
    ]:
        for tail in ["", " RETURN 23;"]:
            sql = program(f"BEGIN FOR x IN SELECT {q} LOOP RETURN x; END LOOP;" + tail)
            yield sql, "query-loop", counts, first, values, None
        yield cursor(q, 1), "fetch-next", counts, first, values, 1
        yield cursor(q, 2), "fetch-next", counts, second, values, 2
        sql = program(f"c CURSOR FOR SELECT {q}; BEGIN FOR r IN c LOOP RETURN 8; END LOOP;")
        yield sql, "cursor-loop", counts, record, {"8"}, None
        sql = program(f"BEGIN FOR x IN SELECT {q} LOOP NULL; END LOOP;", True)
        yield sql, "query-drain", counts, first, {""}, None
    for q, counts, state, allowed in [
        (NULL, (1, 1), "22004", set()), (ZERO, (0, 0), "22004", set()),
        (NULL_EMPTY, (0, 0), "22004", set()), (MULTI, (2, 0), "21000", set()),
        (VALUES, (2, 0), "21000", set()), (MIXED, (3, 2), "21000", set()),
        ("i FROM (VALUES (1)) AS t(i)", (1, 0), None, {"1"}),
    ]:
        sql = program(f"BEGIN x := (SELECT {q}); RETURN x;")
        yield sql, "scalar-assignment", counts, state, allowed, None
    # The scalar result has one column even when it produces multiple rows.
    # Equal rows count separately under ALL.
    for q in (MULTI, "1 UNION ALL SELECT 1", MULTI + " LIMIT 2"):
        yield program(f"BEGIN RETURN (SELECT {q});"), "scalar-return", (2, 0), "21000", set(), None
    for body, action, counts, state in [
        ("SELECT i INTO x FROM (VALUES (7)) AS t(i)", "select-into", (1, 0), None),
        ("SELECT i INTO x FROM (VALUES (NULL::int)) AS t(i)", "select-into", (1, 1), "22004"),
        ("SELECT i INTO STRICT x FROM (VALUES (NULL::int)) AS t(i)", "strict-into", (1, 1), "22004"),
        ("SELECT i INTO STRICT x FROM (VALUES (1),(NULL::int)) AS t(i)", "strict-into", (2, 1), "P0003"),
        ("SELECT NULL::integer INTO STRICT x WHERE false", "strict-into", (0, 0), "P0002"),
    ]:
        yield program("BEGIN " + body + ";", True), action, counts, state, {""}, None
    for q in ["1", NULL]:
        sql = program(f"BEGIN SELECT {q} INTO x WHERE false; RETURN x;")
        yield sql, "select-into", (0, 0), "22004", set(), None
    sql = program("BEGIN SELECT NULL::integer INTO x;", True)
    yield sql, "select-into", (1, 1), "22004", set(), None
    for q, counts, n, state in [(MIXED, (3, 2), 2, "22004"), (MULTI, (2, 0), 3, "22004"),
                                ("1", (1, 0), 1, None), ("1", (1, 0), 2, "22004")]:
        yield cursor(q, n, inline=True, close=True), "fetch-next", counts, state, {""}, n
    for q, counts, state in [
        ("1 LIMIT 0", (0, 0), "22004"), ("1 OFFSET 1", (0, 0), "22004"),
        ("1 WHERE true", (1, 0), None), ("1 WHERE false UNION ALL SELECT 2", (1, 0), None),
        (VALUES + " WHERE false", (0, 0), "22004"), (VALUES + " LIMIT 1", (1, 0), None),
        (MIXED + " ORDER BY i", (3, 2), None),
        (MIXED + " ORDER BY i DESC", (3, 2), "22004"),
        (MIXED + " ORDER BY i DESC NULLS LAST LIMIT 1", (1, 0), None),
        (MIXED + " ORDER BY i DESC NULLS LAST OFFSET 1 LIMIT 1", (1, 1), "22004"),
        (MIXED + " ORDER BY i NULLS FIRST LIMIT 1 OFFSET 2", (1, 0), None),
    ]:
        yield cursor(q, 1), "fetch-next", counts, state, {"1", "2"}, 1
    for raw, counts, state in [
        ("VALUES (-3),(4)", (2, 0), None), ("VALUES (NULL::int)", (1, 1), "22004"),
        ("VALUES (1),(NULL::int) ORDER BY 1 DESC", (2, 1), "22004"),
        ("VALUES (1),(NULL::int) ORDER BY 1 NULLS LAST LIMIT 1", (1, 0), None),
        ("VALUES (1),(2) OFFSET 2", (0, 0), "22004"),
    ]:
        sql = cursor("1", 1).replace("SELECT 1", raw)
        yield sql, "fetch-next", counts, state, {"-3", "4", "1"}, 1
    for q, counts, state in [(MIXED, (3, 2), "22004"), (VALUES, (2, 0), None)]:
        sql = program(f"BEGIN FOR x IN SELECT {q} LOOP NULL; END LOOP; RETURN 23;")
        yield sql, "query-drain", counts, state, {"23"}, None


def exercise(pg, path):
    tables = {"tables": []}
    assert native(pg, "SHOW server_version_num") == "160015"
    total = 0
    for sql, action, counts, state, values, fetches in queries():
        inline = sql.startswith("DO ")
        expected = {"stage": "inline-entry" if inline else "function-invocation",
                    "action": action, "sqlstate": state}
        if counts is not None:
            expected.update(rows=counts[0], nullRows=counts[1])
        if fetches is not None:
            expected.update(fetchCommands=fetches)
        for text in (sql, canonical(sql)):
            verify(path, text, tables, expected)
            command = "BEGIN; "
            if inline:
                command += "SET LOCAL transaction_read_only=on; " + text
            else:
                command += text + "; SET LOCAL transaction_read_only=on; SELECT coalesce(f()::text,'(null)')"
            value = native(pg, command + "; ROLLBACK;", state)
            if not state:
                assert value in values, (sql, value, values)
            total += 1

    source = io_source()
    for amount, cmd, handler in [(50, "SET", "invalid_parameter_value"),
                                 (1000, "SET LOCAL", "SQLSTATE '22023'"),
                                 (0, "SET SESSION", "OTHERS"),
                                 (17, "SET", "data_exception")]:
        sql = source.replace("= 50", f"= {amount}").replace("SET effective", f"{cmd} effective")
        if amount != 50:
            sql = sql.replace("invalid_parameter_value THEN", f"{handler} THEN NULL;")
        expected = {"stage": "inline-entry", "action": "prefetch-setting", "requested": amount,
                    "caughtIfRejected": "22023", "sqlstate": None}
        for text in (sql, canonical(sql)):
            verify(path, text, tables, expected)
            assert native(pg, "BEGIN; " + text + "; SHOW effective_io_concurrency; ROLLBACK;") == str(amount)
            total += 1
    # The running build supports prefetch. A value outside its legal range
    # also raises 22023, exercising the matching and nonmatching handlers.
    for value in [source.replace("= 50", "= 1001"),
                  source.replace("= 50", "= 1001").replace("invalid_parameter_value", "division_by_zero")]:
        for text in (value, canonical(value)):
            native(pg, "BEGIN; " + text + "; ROLLBACK;", "22023" if "division_by_zero" in text.lower() else None)

    # The standalone path records a real subtransaction rollback for
    # the out-of-range value and a persistent effect for plain SET.
    for sql, caught, current in [(source.replace("= 50", "= 1001"), True, "1"),
                                 ("DO $$BEGIN SET effective_io_concurrency=50; END$$", False, "50")]:
        for text in (sql, canonical(sql)):
            verify(path, text, tables, dict(rule="io-setting", setting="effective_io_concurrency",
                                           caught=caught, current=current, before="1",
                                           onCommit=current, onRollback="1"))
            assert native(pg, "BEGIN; " + text + "; SHOW effective_io_concurrency; ROLLBACK;") == current
            total += 1

    # The same closed query can still depend on an unspecified session
    # setting or first-row order. Do not choose a value from test data.
    ambiguous = program("BEGIN SELECT i INTO x FROM (VALUES (1),(2)) AS t(i); RETURN x;")
    for text in (ambiguous, canonical(ambiguous)):
        for setting, state in [("none", None), ("too_many_rows", "P0003")]:
            native(pg, f"BEGIN; SET LOCAL plpgsql.extra_errors='{setting}'; " + text +
                   "; SELECT f(); ROLLBACK;", state)
    guards = [
        (ambiguous, tables), (cursor(MIXED, 1), tables),
        (cursor("1 UNION ALL SELECT NULL::int", 1), tables),
        (cursor(MIXED + " LIMIT 1", 1), tables),
        (cursor("1 UNION SELECT 1", 1), tables),
        (cursor("1", 1).replace("f()", "f(a int)"), tables),
        (cursor("1", 1).replace("OPEN c;", "OPEN c; MOVE c;"), tables),
        (cursor("1", 1).replace("RETURNS int", "RETURNS bigint"), tables),
        (cursor("1", 1), {**tables, "routineInvocationArguments": []}),
        (source.replace("invalid_parameter_value", "division_by_zero"), tables),
        (source.replace("THEN", "THEN RAISE EXCEPTION 'not complete';"), tables),
        (source.replace("= 50", "= 1001"), dict(tables=[], typeNamespaces=["public"])),
        (source.replace("effective_io_concurrency", "work_mem"), tables),
        ("DO $$BEGIN SET effective_io_concurrency=50; END$$", dict(tables=[], typeNamespaces=["public"])),
    ]
    for sql, schema in guards:
        for text in (sql, canonical(sql)):
            verify(path, text, schema, None)
    return total, 2*len(guards)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as folder:
        total, guards = exercise(pg, Path(folder) / "schema.json")
    print(f"PostgreSQL 16.15 matched {total} first-use forms with {guards} scope guards.")


if __name__ == "__main__":
    main()
