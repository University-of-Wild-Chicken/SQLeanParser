#!/usr/bin/env python3
"""Compare nonvolatile execution and STRICT skips with PostgreSQL 16.15."""
import argparse
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_plpgsql_query_cli import report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


TABLES = [{"schema": "public", "name": "users", "exposeUnqualified": True,
           "columns": [{"name": "id", "type": "int", "nullable": False},
                       {"name": "login", "type": "text", "nullable": True}]}]
LOCKS = [
    "SELECT (SELECT id FROM users FOR SHARE)",
    "WITH c AS (SELECT id FROM users FOR UPDATE) SELECT id FROM c",
    "SELECT id FROM users FOR UPDATE",
    "SELECT id FROM users FOR NO KEY UPDATE",
    "SELECT id FROM users FOR KEY SHARE OF users",
    "SELECT 1 WHERE EXISTS(SELECT * FROM users FOR UPDATE)",
    "SELECT * FROM (SELECT id FROM users FOR UPDATE) AS s",
    "SELECT (SELECT id FROM users FOR UPDATE OF users)",
]
WRITES = [
    "LANGUAGE sql AS $$INSERT INTO users VALUES(1,'x'); SELECT 4$$",
    "LANGUAGE sql BEGIN ATOMIC INSERT INTO users VALUES(1,'x'); RETURN 4; END",
    "LANGUAGE sql AS $$UPDATE users SET id=1 RETURNING id$$",
    "LANGUAGE sql AS $$DELETE FROM users RETURNING id$$",
    "LANGUAGE plpgsql AS $$BEGIN INSERT INTO users VALUES(1,'x'); RETURN 4; END$$",
    "LANGUAGE plpgsql AS $$BEGIN UPDATE users SET id=1; RETURN 1; END$$",
    "LANGUAGE plpgsql AS $$BEGIN DELETE FROM users; RETURN 1; END$$",
]
UNUSED = "LANGUAGE sql AS $$WITH c AS (SELECT id FROM users FOR UPDATE) SELECT 1$$"


def variants():
    for volatility in ["STABLE", "IMMUTABLE"]:
        for tail, action in ([("LANGUAGE sql AS $$" + q + "$$", "row-lock") for q in LOCKS]
                             + [(t, "write") for t in WRITES] + [(UNUSED, "unreferenced-cte")]):
            for strict in (False, True):
                header = f"CREATE FUNCTION f(int,int) RETURNS int {volatility} "
                yield header + ("STRICT " if strict else "") + tail, strict, action


def inputs():
    for sql, strict, action in variants():
        for text in (sql, canonical(sql)):
            for flags in [None, [True, False], [False, True], [False, False], [True, True]]:
                ctx = {"tables": TABLES}
                if flags is not None:
                    ctx["routineInvocationNulls"] = flags
                yield text, strict, action, flags, ctx


def verify(doc, strict, action, flags, checked):
    unused = action == "unreferenced-cte"
    if strict and flags is None:
        assert doc["status"] == "unsupported", doc
        assert doc["strictCallOutcomes"] == {"anyNull": "returns-null", "allPresent": "read" if unused else "postgresql.0A000"}, doc
    else:
        skipped = strict and bool(flags) and any(flags)
        ok = skipped or unused
        expected = ("checked" if ok else "rejected") if checked else ("valid" if ok else "invalid")
        assert doc["status"] == expected and doc["routineBodySkipped"] == skipped, doc
        if not ok:
            assert doc["diagnostic"]["code"] == "postgresql.0A000", doc
    assert doc["readOnlyOperation"] == action and doc["strictOnNullInput"] == strict, doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    opts = parser.parse_args()
    with connection(opts) as pg, tempfile.TemporaryDirectory() as tmp:
        assert native(pg, "SHOW server_version_num") == "160015"
        native(pg, "CREATE TABLE users(id int NOT NULL,login text); INSERT INTO users VALUES (9,'a')")
        path = Path(tmp)/"context.json"
        n = 0
        for form, strict, action, flags, ctx in inputs():
            path.write_text(json.dumps(ctx))
            for tier in ("contract", "checked"):
                result = invoke(["--assurance", tier, "--schema", str(path)], stdin=form)
                doc = json.loads(result.stdout)
                verify(doc, strict, action, flags, tier == "checked")
                assert result.returncode == EXIT_CODES[doc["status"]], doc
            setup = "BEGIN;" + form.rstrip(";") + ";"
            if flags is None:
                native(pg, setup + "ROLLBACK")
            else:
                args = ",".join("NULL::int" if null else "3" for null in flags)
                call = setup + f"SELECT f({args}) IS NULL;ROLLBACK"
                if strict and any(flags):
                    assert native(pg, call) == "t", call
                elif action == "unreferenced-cte":
                    assert native(pg, call) == "f", call
                else:
                    native(pg, call, "0A000")
            n += 1
        assert n == 640 and native(pg, "SELECT id FROM users") == "9"
        # Same calls, this time deriving STRICT behavior from typed values.
        for form, strict, action, flags, ctx in inputs():
            if not strict or flags is None:
                continue
            vector = [None if flag else 3 for flag in flags]
            path.write_text(json.dumps({"tables": TABLES, "routineInvocationArguments": vector}))
            for tier in ("contract", "checked"):
                result = invoke(["--assurance", tier, "--schema", str(path)], stdin=form)
                doc = json.loads(result.stdout)
                verify(doc, strict, action, flags, tier == "checked")
                assert result.returncode == EXIT_CODES[doc["status"]], doc
        ddl, _, _ = next(variants())
        for values in ([None], [1, 2**31], [True, None], [1, None], [1, "3"], None):
            path.write_text(json.dumps({"tables": TABLES, "routineInvocationArguments": values,
                                        "routineInvocationNulls": [False, False]}))
            report(path, ddl, "invalid", "environment.routineInvocationArguments")
        for bad in [[True], [1, False], "true", [False, True, False], None]:
            path.write_text(json.dumps({"tables": TABLES, "routineInvocationNulls": bad}))
            report(path, ddl, "invalid", "environment.routineInvocationNulls")
    print(f"Compared {n} SQL and PL/pgSQL definition and call contexts across both spellings and assurance modes")


if __name__ == "__main__":
    main()
