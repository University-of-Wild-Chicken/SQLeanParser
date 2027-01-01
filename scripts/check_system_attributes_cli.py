#!/usr/bin/env python3
"""PostgreSQL 16 system attributes in supplied ordinary table namespaces.

Only parse/describe the authored queries. Check routine creation in nested
transactions that roll back, without invoking the functions.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import pq

from audit_application_contracts import observe as describe_types
from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_postgresql_cli import connection
from check_qualified_names_cli import setup
from check_cycle_marks_cli import forms, typed
from check_prepared_materialization_cli import invoke

SCHEMA = ROOT / "fixtures/qualified_names/schema.json"
TYPES = {16: "bool", 20: "bigint", 23: "int32", 25: "text", 26: "oid", 27: "tid", 28: "xid", 29: "cid", 114: "json"}
ATTRIBUTES = {"ctid": "tid", "tableoid": "oid", "xmin": "xid", "xmax": "xid", "cmin": "cid", "cmax": "cid"}
PROFILE = "sqlean-pg16-base-projection-v0.1"
COMMA = "SELECT ctid FROM qa.users, (SELECT 1 AS ctid) d"
EXPLICIT = "SELECT ctid FROM qa.users CROSS JOIN (SELECT 1 AS ctid) d"


def queries():
    for expr, state in (
        ("1", "42804"), ("id", "42804"), ("name", "42804"), ("'not_boolean'", "22P02"),
        ("'off'", "00000"), ("'yes'", "00000"), ("NULL", "00000"),
    ):
        yield f"SELECT ctid FROM qa.users WHERE {expr}", state
    yield "SELECT users FROM qa.users WHERE 42", "42804"
    yield "SELECT users.ctid FROM qa.users WHERE 'true'::text", "42804"
    yield "SELECT ctid FROM qa.users JOIN qa.orders USING(id) WHERE 'not_boolean'", "42703"
    for attr in ATTRIBUTES:
        yield "SELECT " + attr + " FROM qa.users", "00000"
        yield f"SELECT qa.users.{attr} AS identity FROM qa.users", "00000"
        yield f"SELECT t.{attr} FROM qa.users AS t", "00000"
        yield f"SELECT t.{attr} AS id FROM qa.orders l LEFT JOIN qb.users t ON l.user_id=t.id", "00000"
        yield f"SELECT {attr} FROM qa.users INNER JOIN qb.users USING(id)", "42703"
    for q in (
        "SELECT ctid, tableoid, xmin, xmax, cmin, cmax FROM qa.users",
        "SELECT users.*, users.ctid, users.id, users.xmin FROM users",
        "SELECT u.id AS ctid, ctid AS id, xmax, cmin, u.* FROM qa.users u WHERE u.id>0",
        "SELECT t.ctid, t.name, t.xmin FROM qa.users AS t(key)",
        "SELECT qa.users.ctid, qb.users.ctid FROM qa.users CROSS JOIN qb.users",
        "SELECT l.ctid,r.ctid,* FROM qa.users l LEFT JOIN qb.users r USING(id)",
        "SELECT l.xmin,r.xmax,l.*,r.* FROM qa.users l RIGHT JOIN qb.users r ON TRUE",
        "SELECT l.cmin,r.cmax,id FROM qa.users l FULL JOIN qb.users r USING(id)",
        "SELECT l.ctid,r.id FROM qa.users l CROSS JOIN (SELECT 1 AS id) r",
        "SELECT r.ctid,l.ctid FROM qa.users l CROSS JOIN (SELECT 1 AS ctid) r",
        "SELECT l.tableoid,r.name FROM qa.users l, (SELECT 'd' AS name) r",
        'SELECT "schema.dot"."table.dot".ctid FROM "schema.dot"."table.dot"',
        'SELECT "Case Table".xmax AS "Case X" FROM "Case Schema"."Case Table"',
        "SELECT ctid, id, active, 2 AS n FROM qa.users WHERE active",
        "SELECT xmin, xmin AS x, xmax AS x FROM qa.users",
        "SELECT x.ctid,x.tableoid FROM qa.users x(ctid)",
        "SELECT tableoid FROM qa.orders o WHERE user_id=4",
        "SELECT ctid FROM ONLY qa.users",
        "SELECT o.tableoid AS src,o.ctid FROM qa.orders o WHERE o.user_id IN (SELECT id FROM qa.users)",
        "SELECT t.xmin, t.cmax, (SELECT 1) AS x FROM qa.users t",
        "SELECT x.ctid,x.xmin FROM qa.users x INNER JOIN qa.orders o ON x.id=o.user_id",
        "SELECT y.ctid,y.cmax FROM qa.users x FULL JOIN qa.orders y ON x.id=y.user_id",
        "SELECT t.ctid,t.*,t.tableoid FROM qa.users t WHERE t.id>1",
        "SELECT r.xmin AS x, l.cmin AS y FROM qa.users l NATURAL LEFT JOIN qb.users r",
        "SELECT t.xmin, x.n FROM qa.users t CROSS JOIN (VALUES (1),(2)) x(n)",
        "SELECT users.ctid FROM users WHERE active",
        "SELECT users.ctid FROM users WHERE false",
        "SELECT (SELECT 1) AS v, t.ctid FROM qa.users t",
        "SELECT users FROM qa.users",
        "SELECT u FROM qa.users AS u",
        "SELECT u FROM qa.users u(key)",
        "SELECT u,v,u.*,v.ctid FROM qa.users u LEFT JOIN qb.users v ON v.id=u.id",
        "SELECT users FROM qa.users AS users",
        "SELECT u AS datum, t.ctid FROM qa.users u CROSS JOIN qa.orders t",
        "SELECT u.ctid, u FROM ONLY qa.users u",
        'SELECT "Case Table" FROM "Case Schema"."Case Table"',
        'SELECT "table.dot" FROM "schema.dot"."table.dot"',
        "SELECT l AS a,r AS b FROM qa.users l FULL JOIN qb.users r USING(id)",
        "SELECT u, u.name FROM qa.users u WHERE u.active",
    ):
        yield q, "00000"


def routines():
    for attr, typ in ATTRIBUTES.items():
        for result in (typ, "pg_catalog." + typ, "SETOF pg_catalog." + typ):
            for body in (f"AS $$SELECT {attr} FROM qa.users$$",
                         f"BEGIN ATOMIC SELECT u.{attr} FROM qa.users u; END"):
                yield f"CREATE FUNCTION f() RETURNS {result} LANGUAGE SQL {body}", "00000"
        for target in ("int", "bigint", "boolean", "pg_catalog.xid", "pg_catalog.oid", "pg_catalog.tid", "pg_catalog.cid"):
            if target != "pg_catalog." + typ:
                ok = typ == "oid" and target in ("int","bigint")
                yield f"CREATE FUNCTION g() RETURNS {target} LANGUAGE SQL AS $$SELECT {attr} FROM qa.users$$", "00000" if ok else "42P13"
        yield f"CREATE FUNCTION f() RETURNS text LANGUAGE SQL AS $$SELECT {attr} FROM qa.users$$", "00000"
    for target, state in (
        ("qa.users", "00000"), ("SETOF qa.users", "00000"), ("text", "00000"),
        ("qb.users", "42P13"), ("int", "42P13"), ("tid", "42P13"),
    ):
        for body in ("AS $$SELECT u FROM qa.users u$$", "BEGIN ATOMIC SELECT users FROM qa.users; END"):
            yield f"CREATE FUNCTION f() RETURNS {target} LANGUAGE SQL {body}", state
    for args, ret, fragment, state in (
        ("int", "tid", "ctid FROM qa.users WHERE $1", "42804"),
        ("int", "int", "ctid FROM qa.users WHERE $2", "42P02"),
        ("bool", "tid", "ctid FROM qa.users WHERE $2", "42P02"),
        ("int", "tid", "ctid FROM qa.users WHERE 'bogus'", "22P02"),
        ("int", "int", "ctid FROM qa.users WHERE id", "42804"),
        ("int", "int", "ctid FROM qa.users JOIN qa.orders USING(id) WHERE $2", "42703"),
        ("int", "tid", "ctid FROM qa.users WHERE id=$1", "00000"),
        ("id int", "tid", "ctid FROM qa.users WHERE id=$1", "00000"),
        ("ctid int", "tid", "ctid FROM qa.users WHERE id=$1", "00000"),
        ("ctid int", "int", "ctid FROM qa.users", "42P13"),
        ("ctid int", "int", "ctid FROM qa.users JOIN qa.orders USING(id)", "00000"),
        ("ctid int", "boolean", "ctid FROM qa.users JOIN qa.orders USING(id)", "42P13"),
        ("ctid int", "text", "ctid FROM qa.users JOIN qa.orders USING(id)", "00000"),
        ("u int", "qa.users", "u FROM qa.users u", "00000"),
        ("int, bool", "SETOF qa.users", "u FROM qa.users u WHERE id=$1 AND $2", "00000"),
        ("bool", "oid", "u.tableoid FROM qa.users u WHERE $1", "00000"),
        ("int", "int", "ctid FROM qa.users JOIN qa.orders USING(id)", "42703"),
        ("a int", "int", "ctid FROM qa.users JOIN qa.orders USING(id)", "42703"),
        ("text", "xid", "u.xmin FROM qa.users u WHERE u.name = $1", "00000"),
    ):
        for body in (f"AS $$SELECT {fragment}$$", f"BEGIN ATOMIC SELECT {fragment}; END"):
            yield f"CREATE FUNCTION f({args}) RETURNS {ret} LANGUAGE SQL {body}", state
    for q, state in (
        ("CREATE FUNCTION f() RETURNS void LANGUAGE SQL AS $$SELECT ctid, xmin FROM qa.users$$", "00000"),
        ("CREATE FUNCTION f() RETURNS tid LANGUAGE SQL AS $$SELECT xmin FROM qa.users$$", "42P13"),
        ("CREATE FUNCTION f() RETURNS tid LANGUAGE SQL AS $$SELECT ctid, xmin FROM qa.users$$", "42P13"),
        ("CREATE FUNCTION f() RETURNS tid LANGUAGE SQL AS $$SELECT ctid FROM qa.users JOIN qa.orders USING(id)$$", "42703"),
        ("CREATE FUNCTION f() RETURNS tid LANGUAGE SQL AS $$SELECT a.ctid FROM qa.users a WHERE a.active$$", "00000"),
        ("CREATE FUNCTION f() RETURNS oid LANGUAGE SQL AS $$SELECT tableoid FROM qa.users WHERE active$$", "00000"),
        ("CREATE FUNCTION f() RETURNS int LANGUAGE SQL AS $$SELECT tableoid FROM qa.users$$", "00000"),
    ):
        yield q, state


def observe(conn, sql):
    if sql.startswith("CREATE FUNCTION"):
        try:
            with conn.transaction(force_rollback=True):
                conn.execute(sql)
        except psycopg.Error as error:
            return error.sqlstate, []
        return "00000", []
    assert sql.startswith("SELECT "), sql
    with conn.transaction(force_rollback=True):
        result = conn.pgconn.prepare(b"", sql.encode())
        if result.status == pq.ExecStatus.FATAL_ERROR:
            return result.error_field(pq.DiagnosticField.SQLSTATE).decode(), []
        assert result.status == pq.ExecStatus.COMMAND_OK, (sql, result.error_message)
        desc = conn.pgconn.describe_prepared(b"")
        assert desc.status == pq.ExecStatus.COMMAND_OK, (sql, desc.error_message)
        assert all(desc.fmod(i) == -1 for i in range(desc.nfields)), sql
        return "00000", [(desc.fname(i).decode(), TYPES[desc.ftype(i)]) for i in range(desc.nfields)]
def row_types(conn):
    for oid, schema, name in conn.execute(
        "SELECT t.oid,n.nspname,t.typname FROM pg_catalog.pg_type t "
        "JOIN pg_catalog.pg_namespace n ON n.oid=t.typnamespace "
        "WHERE n.nspname IN ('qa','qb','schema.dot','Case Schema') AND t.typtype='c'"
    ):
        TYPES[oid] = (schema, name)


def described(sql, result, fields):
    assert len(result["outputColumns"]) == len(fields), (sql, result, fields)
    attrs = result.get("systemAttributes", [])
    native_oids = {name: oid for oid, name in TYPES.items() if name in ATTRIBUTES.values()}
    expected = []
    for i, ((label, typ), col) in enumerate(zip(fields, result["outputColumns"], strict=True), 1):
        if isinstance(typ, tuple):
            ns, name = typ
            assert col["typeIdentity"] == {"schema": ns, "name": name, "array": False}, (sql, col)
            typ = '"{}"."{}"'.format(ns.replace('"', '""'), name.replace('"', '""'))
            if "LEFT JOIN" in sql:
                assert col["nullable"] == (ns == "qb"), (sql, col)
            else:
                assert col["nullable"] == ("FULL JOIN" in sql), (sql, col)
        assert (label, typ) == (col["name"], col["type"]), (sql, fields, result)
        if typ in native_oids:
            expected.append((i, native_oids[typ]))
    assert expected == [(a["position"], a["typeOid"]) for a in attrs], (sql, result)
    for a in attrs:
        nullable = ("FULL JOIN" in sql or ("LEFT JOIN" in sql and a["schema"] == "qb") or
                    ("RIGHT JOIN" in sql and a["schema"] == "qa"))
        i = a["position"] - 1
        assert ATTRIBUTES[a["name"]] == fields[i][1], (sql, a, fields)
        assert result["outputColumns"][i]["nullable"] == nullable, (sql, a, result)
        assert result["outputCollations"][i] is None, (sql, result)


def compare(conn, binary, sql, state):
    routine = sql.startswith("CREATE FUNCTION")
    for text, contract, checked in forms(binary, sql, SCHEMA):
        native, fields = observe(conn, text)
        assert native == state, (sql, text, state, native)
        profile = "sqlean-pg16-routine-body-v0.1" if routine else PROFILE
        direct = invoke(binary, ["--assurance", "contract", "--schema", SCHEMA], text)
        report = json.loads(direct.stdout)
        assert direct.returncode == EXIT_CODES[report["status"]], (text, report)
        for result, good, bad in [(contract, "valid", "invalid"), (report, "valid", "invalid"),
                                  (checked, "checked", "rejected")]:
            assert result["profile"] == profile and result["externalConditions"], (text, result)
            if routine:
                assert result["stage"] == "sql-body" and result["baseTableProjection"], (text, result)
            if native == "00000":
                assert result["status"] == good, (text, result)
                evidence = "declarative-derivation" if good == "valid" else "checker-acceptance"
                assert result["evidence"] == evidence, (text, result)
                described(sql, result, fields)
            else:
                assert result["status"] == bad and "outputColumns" not in result, (text, result)
                assert result["diagnostic"]["code"] == "postgresql." + native, (text, result)


def namespaces(conn, binary):
    # A comma leaves the table's implicit attributes in scope. An
    # explicit join exposes only its ordinary fields to bare lookup.
    for name in ATTRIBUTES:
        comma = COMMA.replace("ctid", name)
        explicit = EXPLICIT.replace("ctid", name)
        items = [typed(binary, sql, SCHEMA) for sql in (comma, explicit)]
        left, right = [r["ast"]["query"]["query"]["body"]["select"]["source"] for r in items]
        assert left["condition"] == {"constructor": "comma"}
        assert right["condition"] == {"constructor": "none"}
        assert left == dict(right, condition=left["condition"]) and left["kind"] == "cross"
        assert items[0]["canonical"] != items[1]["canonical"]
        for sql, state, fields in (
            (comma, "42702", []),
            (explicit, "00000", [(name, "int32")]),
            (f"SELECT {name} FROM qa.users CROSS JOIN qb.users", "42703", []),
            (f"SELECT {name} FROM qa.users, qb.users", "42702", []),
        ):
            for text, contract, checked in forms(binary, sql, SCHEMA):
                assert observe(conn, text) == (state, fields), text
                for result, good, bad in [(contract, "valid", "invalid"), (checked, "checked", "rejected")]:
                    if state == "00000":
                        assert result["status"] == good and not result.get("systemAttributes"), (text, result)
                        described(sql, result, fields)
                    else:
                        assert result["status"] == bad and result["evidence"] == "none", (text, result)
                        assert result["diagnostic"]["code"] == "postgresql." + state, (text, result)
                        assert "outputColumns" not in result
    # PostgreSQL binds an explicit join before a comma. The first
    # table can supply a.ctid in the target, but cannot supply a.id in ON.
    for separator, state in [(", ", "42P01"), (" CROSS JOIN ", "00000")]:
        sql = f"SELECT a.ctid FROM qa.users a{separator}qb.users b JOIN qa.orders c ON a.id=c.user_id"
        for text, report, _ in forms(binary, sql, SCHEMA):
            assert observe(conn, text) == (state, [("ctid", "tid")] if state == "00000" else []), text
            assert report["status"] == ("valid" if state == "00000" else "invalid"), (text, report)


def public_row(conn, binary, path, sql, table):
    # The supplied composite scope assumes unqualified tables are visible
    # in public. The qualified fixture would otherwise resolve qa.users.
    path.write_text(json.dumps({"tables": [table]}))
    namespace, name = "public", table["name"]
    identity = dict(schema=namespace, name=name, array=False)
    with conn.transaction(force_rollback=True):
        conn.execute(f"SET LOCAL search_path = {namespace}")
        conn.execute(f"CREATE TABLE {namespace}.{name} (id int)")
        for text, contract, checked in forms(binary, sql, path):
            native = describe_types(conn, text, {})
            assert native == dict(status="described", parameters=[], columns=[[name, name]],
                                  catalog_types={"0": identity}), (text, native)
            direct = invoke(binary, ["--assurance", "contract", "--schema", path], text)
            assert direct.returncode == 0 and json.loads(direct.stdout) == contract, (text, direct)
            assert contract["externalConditions"] == checked["externalConditions"] and contract["externalConditions"]
            for result, status, precision, evidence in (
                (contract, "valid", "exact", "declarative-derivation"),
                (checked, "checked", "family", "checker-acceptance"),
            ):
                assert result["profile"] == "sqlean-pg16-supplied-composite-scopes-v0.1", (text, result)
                assert result["status"] == status and result["evidence"] == evidence, (text, result)
                assert result["catalogUnchanged"] and result["typePrecision"] == precision, (text, result)
                assert result["outputCollations"] == [None] and "systemAttributes" not in result, (text, result)
                described(text, result, [(name, (namespace, name))])


def guards(conn, binary, root):
    namespaces(conn, binary)
    for sql, typ in (("SELECT u FROM qa.users u(u)", "int32"), ("SELECT u.ctid FROM qa.users u(ctid)", "int32"),
                     ("SELECT d.ctid FROM (SELECT 1 AS ctid) d", "int32")):
        for text, result, _ in forms(binary, sql, SCHEMA):
            assert result["profile"] == "sqlean-basic-select-v0.37" and result["status"] == "valid", result
            assert result["outputColumns"][0]["type"] == typ and "systemAttributes" not in result, result
            assert observe(conn, text)[1][0][1] == typ
    schema = json.loads(SCHEMA.read_text())
    users = {"name": "users", "columns": [{"name": "id", "type": "int"}]}
    whole_row = "SELECT users FROM users"
    public_row(conn, binary, root / "public.json", whole_row, users)
    cases = [
        ({**schema, "views": []}, "SELECT ctid FROM qa.users", "system_column"),
        ({"tables": [{**schema["tables"][0], "kind": "view"}]}, "SELECT ctid FROM qa.users", "system_column"),
        ({"tables": [users], "views": []}, whole_row, "whole_row_reference"),
        ({"tables": [{"name": "r", "columns": [{"name": "ctid", "type": "int"}]}]},
         "SELECT tableoid FROM r", "system_column"),
        (schema, "SELECT qa.users.absent FROM qa.users", "whole_row_function"),
        (schema, "SELECT qa.users.to_json FROM qa.users", "whole_row_function"),
    ]
    for i, (obj, sql, code) in enumerate(cases):
        p = root / f"guard-{i}.json"
        p.write_text(json.dumps(obj))
        for text, report, _ in forms(binary, sql, p):
            assert report["status"] == "unsupported" and report["diagnostic"]["code"] == code, (text, report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    cases = [*queries(), *routines()]
    assert len(cases) == len({q for q, _ in cases})
    counts = Counter()
    with TemporaryDirectory() as tmp, connection(args) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres", autocommit=True
    ) as conn, conn.transaction(force_rollback=True):
        assert conn.info.server_version == 160015
        # The shared qualified-name fixture normally starts psql and BEGIN.
        # This connection and the enclosing transaction already exist.
        for command in setup()[2:]:
            conn.execute(command)
        row_types(conn)
        for sql, state in cases:
            compare(conn, args.binary, sql, state)
            counts[sql.split()[0], state] += 1
        guards(conn, args.binary, Path(tmp))
    print(f"PASS PostgreSQL 16.15 base table projection {len(cases)} source/rendered pairs {dict(counts)}")
    print("Guarded comma/CROSS namespace difference, alias precedence and incomplete metadata.")


if __name__ == "__main__":
    main()
