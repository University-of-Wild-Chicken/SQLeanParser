#!/usr/bin/env python3
"""Check qualified SQL arguments when a table alias hides the routine name."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, BASIC_SCHEMA, invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import native as query
from check_routine_cli import Case, native, rendered


def relation_argument_cases():
    # A qualified name can still denote an argument when an SQL alias
    # shadows the routine name but does not have the requested column.
    for template in ["SELECT {} FROM users AS f", "UPDATE users AS f SET age={} RETURNING age",
                     "DELETE FROM users AS f RETURNING {}",
                     "INSERT INTO users AS f(id,age,name,city) VALUES(101,42,'X','Y') RETURNING {}"]:
        row_age = 42 if template.startswith("INSERT") else 19
        for arg, expression, expected in [
                ("n", "n", 5), ("n", "f.n", 5), ("n", "f.age", row_age),
                ("n", "f.age + f.n", row_age + 5), ("age", "f.age", row_age), ("age", "age", row_age),
                ("age", "$1", 5), ("n", "f.missing", None), ("age", "f.n", None)]:
            head = "CREATE FUNCTION f(" + arg + " int) RETURNS int LANGUAGE sql "
            command = template.format(expression)
            for body in ("AS $$" + command + "$$", "BEGIN ATOMIC " + command + "; END"):
                if expected is None:
                    yield Case(head + body, "invalid", "42703")
                else:
                    yield Case(head + body, call="SELECT f(5)", result=str(expected), signature="f|int4|int4|sql")


def check(path, sql, status, field=False, code=None):
    for level in ("contract", "checked"):
        run = invoke(["--schema", str(path), "--assurance", level], stdin=sql)
        doc = json.loads(run.stdout)
        expected = {"valid":"checked", "invalid":"rejected"}.get(status, status) if level == "checked" else status
        assert (run.returncode, doc["status"]) == (EXIT_CODES[expected], expected), (sql, doc)
        assert doc.get("argumentQualifier") == ("f" if field else None), (sql, doc)
        if code:
            assert doc["diagnostic"]["code"] == code, (sql, doc)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    sources = [(c, sql) for c in relation_argument_cases() for sql in (c.sql, rendered(c.sql))]
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as root:
        assert query(pg, "SHOW server_version_num") == "160015"
        native(pg, sources)
        empty, competing = Path(root) / "registry.json", Path(root) / "other.json"
        schema = json.loads(BASIC_SCHEMA.read_text())
        schema["routineRegistry"] = {"definitions": [], "searchPath": ["public"]}
        empty.write_text(json.dumps(schema))
        # An integer overload cannot accept the users row in this closed registry.
        schema["routineRegistry"]["definitions"] = ["CREATE FUNCTION public.n(int) RETURNS int LANGUAGE sql RETURN 99"]
        competing.write_text(json.dumps(schema))
        for case, sql in sources:
            qualified = "f.n" in case.sql or "f.missing" in case.sql
            check(empty, sql, case.status, qualified, "postgresql.42703" if case.status == "invalid" else None)
            if qualified:
                check(BASIC_SCHEMA, sql, "unsupported", code="whole_row_function")
                if "f.n" in case.sql:
                    check(competing, sql, case.status, True,
                          "postgresql.42703" if case.status == "invalid" else None)
        # A real function on the table row wins before the argument fallback.
        query(pg, "CREATE TABLE users(id int,age int); INSERT INTO users VALUES(1,19);"
                  "CREATE FUNCTION n(users) RETURNS int LANGUAGE sql RETURN 99")
        for body, expected in [("SELECT f.n FROM users f", "99"), ("SELECT n FROM users f", "5"),
                               ("UPDATE users f SET age=f.n RETURNING age", "99"),
                               ("DELETE FROM users f RETURNING f.n", "99")]:
            ddl = "CREATE FUNCTION f(n int) RETURNS int LANGUAGE sql AS $$" + body + "$$"
            for form in (ddl, rendered(ddl)):
                assert query(pg, "BEGIN;" + form.rstrip(";") + "; SELECT f(5); ROLLBACK") == expected
    print(f"Passed {len(sources)} SQL argument and alias comparisons plus eight function-on-row controls.")


if __name__ == "__main__":
    main()
