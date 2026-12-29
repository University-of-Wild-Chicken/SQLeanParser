#!/usr/bin/env python3
"""Exercise PL/pgSQL CURRENT OF with RETURNING, INTO and second relations."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


SCHEMA = {"tables": [
    dict(name=n, schema="public", exposeUnqualified=True, columns=[dict(name="i", type="int", nullable=True)])
    for n in ["t", "s"]
]}
UPDATE = "UPDATE t SET i = 1 WHERE CURRENT OF c"
DELETE = "DELETE FROM t WHERE CURRENT OF c"


@dataclass(frozen=True)
class Case:
    command: str
    expected: int | None
    state: str = "00000"
    status: str = "valid"
    code: str | None = None
    bound: bool = True
    query: str = "SELECT i FROM t FOR UPDATE"
    declaration: str = ""
    fetch: bool = True
    post: str = ""
    stored: str | None = None
    scroll: str = ""

    def sql(self):
        binding = self.scroll + "CURSOR FOR " + self.query if self.bound else "refcursor"
        opening = "OPEN c;" if self.bound else f"OPEN c {self.scroll}FOR {self.query};"
        fetch = "FETCH c INTO x;" if self.fetch else ""
        head = {None: "DO", "function": "CREATE FUNCTION test_run() RETURNS void LANGUAGE plpgsql AS",
                "procedure": "CREATE PROCEDURE test_run() LANGUAGE plpgsql AS"}[self.stored]
        return (f"{head} $$ DECLARE x int; {self.declaration} c {binding}; BEGIN {opening} "
                f"{fetch} {self.command}; {self.post} CLOSE c; END $$")


def cases():
    for command, column, new, returned in [
        (UPDATE, "i", 1, 1), (DELETE, "i", None, 2),
        ("UPDATE t AS z SET i = s.i + z.i FROM s WHERE CURRENT OF c", "z.i", 5, 5),
        ("DELETE FROM t AS z USING s WHERE CURRENT OF c", "s.i", None, 3),
    ]:
        for bound in (True, False):
            for strict in ("", "STRICT "):
                yield Case(f"{command} RETURNING {column} INTO {strict}x", new, bound=bound,
                           post=f"ASSERT x = {returned};")
        yield Case(f"{command} RETURNING {column}", None, "42601", "invalid", "postgresql.42601")
        yield Case(f"{command} INTO x", None, "42601", "invalid", "postgresql.42601")
    for sql, n in [(UPDATE, 1), (DELETE, None)]:
        # Preserve the original counterexamples without an added ASSERT.
        yield Case(sql + " RETURNING i INTO x", n)
        yield Case(sql + " RETURNING i INTO x", n, stored="function")
        yield Case(sql + " RETURNING i INTO x", n, stored="procedure")
    yield Case(UPDATE + " RETURNING * INTO r", 1, declaration="r record;", post="ASSERT r.i = 1;")
    yield Case(UPDATE + " RETURNING i INTO r.i", 1, declaration="r t%ROWTYPE;", post="ASSERT r.i = 1;")
    yield Case(UPDATE + " RETURNING i, i+1 INTO x, y", 1, declaration="y int;", post="ASSERT y = 2;")
    yield Case(UPDATE + " RETURNING i INTO x, y", 1, declaration="y int := 4;", post="ASSERT y IS NULL;")
    yield Case(DELETE + " RETURNING i, i+1 INTO x", None, post="ASSERT x = 2;")
    yield Case(UPDATE + " RETURNING i INTO absent", None, "42601", "invalid", "plpgsql_query_target")
    yield Case(UPDATE + " RETURNING i INTO x", None, "24000", "unsupported", "plpgsql_cursor_target",
               query="SELECT i FROM s FOR UPDATE")
    # Portal position is checked by the executor, independently of row typing.
    yield Case(UPDATE + " RETURNING i INTO x", None, "24000", fetch=False)
    yield Case("UPDATE t SET i = 1 FROM s WHERE CURRENT OF c RETURNING * INTO x",
               1, "00000", "unsupported", "plpgsql_query_expression")
    yield Case("UPDATE t SET i = 1 FROM s WHERE CURRENT OF c RETURNING i INTO x",
               None, "42702", "invalid", "column_binding")

    for bound in (True, False):
        sql = UPDATE + " RETURNING i INTO x"
        yield Case(sql, 1, bound=bound, scroll="NO SCROLL ")
        yield Case(sql, 1, bound=bound, scroll="SCROLL ", query="SELECT i FROM t")
        for strength in ("UPDATE", "SHARE", "KEY SHARE", "NO KEY UPDATE"):
            yield Case(sql, None, "0A000", "invalid", "postgresql.0A000", bound=bound,
                       scroll="SCROLL ", query=f"SELECT i FROM t FOR {strength}")


def run(db, case, sql):
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            if case.stored:
                db.execute("CALL test_run()" if case.stored == "procedure" else "SELECT test_run()")
            actual = db.execute("TABLE t").fetchall()
            require(case.state == "00000" and actual == ([] if case.expected is None else [(case.expected,)]),
                    (sql, case.state, actual))
            require(db.execute("TABLE s").fetchall() == [(3,)], sql)
    except psycopg.Error as error:
        require(error.sqlstate == case.state, (sql, error.sqlstate, error.diag.message_primary, case.state))
    require(db.execute("TABLE t").fetchall() == [(2,)], sql)


def positioned(node):
    if isinstance(node, dict):
        if node.get("constructor") == "positioned":
            yield node
        for item in node.values():
            yield from positioned(item)
    elif isinstance(node, list):
        for item in node:
            yield from positioned(item)


def check_case(binary, path, case):
    sql = case.sql()
    row, = typed(binary, path, [sql], SCHEMA)
    form = row["canonical"]
    other, = typed(binary, path, [form], SCHEMA)
    require(row["ast"] == other["ast"] and other["canonical"] == form, (sql, form))
    node, = positioned(row["ast"])
    kind = "updateRows" if case.command.startswith("UPDATE") else "deleteRows"
    write = node["write"][kind]
    clauses = write["clauses"]
    mode = "only" if " ONLY " in case.command else (
        "explicitDescendants" if "t * " in case.command else "descendants")
    require(clauses["inheritance"] == mode, (case.command, node))
    require(node["cursor"] == "c" and write["table"] == "t" and
            bool(clauses["returning"]) == (" RETURNING " in case.command), node)
    if " INTO " in case.command:
        into = case.command.split(" INTO ")[1].split(" WHERE CURRENT OF ")[0].split(" RETURNING ")[0]
        names = [t.split(".") if "." in t else [t, None] for t in into.removeprefix("STRICT ").split(", ")]
        require(clauses["into"] == [into.startswith("STRICT "), names], node)
    else:
        require(clauses["into"] is None, node)
    source = clauses["source"]
    if " FROM s " in case.command or " USING s " in case.command:
        require(source["constructor"] == "table" and source["name"] == "s", node)
    else:
        require(source is None, node)
    results = []
    for text, entry in [(sql, row), (form, other)]:
        contract = entry["static"].copy()
        inline = contract.pop("inlineCompilation", None)
        if inline:
            require(inline["stage"] == "plpgsql-inline-compilation" and inline["source"], inline)
        for tier in ("contract", "checked"):
            result = assurance(binary, text, tier, path)
            if case.stored:
                registration = result.pop("creationAssurance")
                require(registration["status"] == "unsupported" and result["stage"] == "plpgsql-body", result)
                if tier == "contract":
                    require(dict(registration, bodyAssurance=result) == contract, result)
            elif tier == "contract":
                require(result == contract, (text, result))
            status = ({"valid": "checked", "invalid": "rejected"}.get(case.status, case.status)
                      if tier == "checked" else case.status)
            require(result["status"] == status and result.get("diagnostic", {}).get("code") == case.code,
                    (sql, status, case.code, result))
            results.append(result)
    require(results[:2] == results[2:], (sql, results))
    return form


def scroll_controls(binary, path, db, baseline):
    locked = "SELECT i FROM t FOR UPDATE"
    bound = f"c SCROLL CURSOR FOR {locked};"
    for declaration, command, conflict in [
        (bound, "NULL", False),
        (bound, "FOR r IN c LOOP NULL; END LOOP", True),
        (bound, "OPEN lbl.c", True),
        ("c refcursor;", f"OPEN lbl.c SCROLL FOR {locked}", True),
        ("c refcursor;", f"OPEN c SCROLL FOR EXECUTE '{locked}'", True),
        ("c refcursor;", "OPEN c SCROLL FOR SELECT 1 FOR UPDATE", False),
        ("c SCROLL CURSOR FOR SELECT 1 FOR SHARE;", "OPEN c", False),
    ]:
        sql = f"DO $$ <<lbl>> DECLARE {declaration} BEGIN {command}; END $$"
        native = "0A000" if conflict else "00000"
        expected = "invalid" if conflict and not baseline else "valid"
        if baseline and "EXECUTE" not in command:
            expected = "unsupported"
        row, = typed(binary, path, [sql], SCHEMA)
        other, = typed(binary, path, [row["canonical"]], SCHEMA)
        require(row["ast"] == other["ast"] and row["canonical"] == other["canonical"], sql)
        for text in [sql, row["canonical"]]:
            run(db, Case("", 2, native), text)
            result = assurance(binary, text, "contract", path)
            require(result["status"] == expected and result.get("diagnostic", {}).get("code") ==
                    {"invalid": "postgresql.0A000", "unsupported": "plpgsql_query_shape"}.get(expected), (text, expected, result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    observed = Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        db.execute("CREATE TABLE t(i int); CREATE TABLE s(i int); INSERT INTO t VALUES (2); INSERT INTO s VALUES (3)")
        db.execute("SET plpgsql.check_asserts = on")
        path = Path(tmp) / "schema.json"
        path.write_text(json.dumps(SCHEMA))
        scroll_controls(args.binary, path, db, args.baseline)
        for case in cases():
            sql = case.sql()
            run(db, case, sql)
            if args.baseline:
                prior = subprocess.run([args.binary, "--postgres-typed", "--schema", path], input=sql,
                                       text=True, capture_output=True, timeout=30)
                doc = json.loads(prior.stdout)
                require(prior.returncode == 3 and doc["status"] == "typed-unavailable" and
                        "PL/pgSQL" in doc["diagnostic"], (sql, doc))
            else:
                run(db, case, check_case(args.binary, path, case))
            observed[case.status, case.state] += 1
    require(observed == {("valid", "00000"): 31, ("invalid", "42601"): 9, ("invalid", "42702"): 1,
                         ("unsupported", "24000"): 1, ("valid", "24000"): 1,
                         ("unsupported", "00000"): 1, ("invalid", "0A000"): 8}, observed)
    require(len(set(case.sql() for case in cases())) == 52, observed)
    print("PostgreSQL 16.15 positioned writes", sum(observed.values()), observed)


if __name__ == "__main__":
    main()
