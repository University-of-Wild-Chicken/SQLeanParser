#!/usr/bin/env python3
"""Check foreign object commands on a private cluster with no registered servers."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

TABLE = "sqlean-pg16-foreign-tables-v0.1"
CATALOG = "sqlean-pg16-foreign-catalog-v0.1"
TABLE_NODES = {"ImportForeignSchemaStmt", "CreateForeignTableStmt"}
NODES = TABLE_NODES | {"CreateFdwStmt", "AlterFdwStmt", "CreateForeignServerStmt", "AlterForeignServerStmt",
                       "CreateUserMappingStmt", "AlterUserMappingStmt", "DropUserMappingStmt"}
REVIEWED = "e7114a5119c7740c382927b71c1f1c739a18ccb98a74de5a0d771c249fe77836"


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def is_foreign(row):
    return row["nativeNodeOrState"] in NODES


def reviewed(pairs):
    return sha(json.dumps(sorted((node, sha(source), sha(canonical)) for node, source, canonical in pairs)))


def authorize(rows):
    pairs = [(r["nativeNodeOrState"], r["sql"], r["canonical"]) for r in rows
             if r["native"] == "accepted" and is_foreign(r)]
    require(len(pairs) == 403 and reviewed(pairs) == REVIEWED, "unreviewed foreign object statements")
    return {text: node for node, q, c in pairs for text in (q, c)}


def inventory(conn):
    actor, session, empty, stock = conn.execute("""
      SELECT current_user, session_user,
             NOT EXISTS (SELECT FROM pg_foreign_server) AND NOT EXISTS (SELECT FROM pg_user_mapping),
             (SELECT array_agg(oid::int ORDER BY oid) FROM pg_proc WHERE proname='postgresql_fdw_validator'
              AND proargtypes='1009 26'::oidvector AND pronamespace='pg_catalog'::regnamespace)
    """).fetchone()
    require(actor == session == "sqlean_test" and empty and stock == [2316], "unexpected foreign catalog")
    roles = [r for r, in conn.execute('SELECT rolname FROM pg_roles WHERE rolsuper ORDER BY 1')]
    require(roles == [actor], roles)
    wrappers = []
    for name, owner, handler, validator, opts, usage in conn.execute("""
        SELECT fdwname, pg_get_userbyid(fdwowner), fdwhandler::oid, fdwvalidator::oid, fdwoptions,
               has_foreign_data_wrapper_privilege(oid, 'USAGE') FROM pg_foreign_data_wrapper ORDER BY 1
    """):
        require(handler == 0 and validator in (0, 2316), "unexpected wrapper dependencies")
        wrappers.append({"name": name, "owner": owner, "handler": None,
                         "validator": ["pg_catalog", "postgresql_fdw_validator"] if validator else None,
                         "options": [x.split("=", 1) for x in opts or []], "usage": usage})
    return {"actor": actor, "sessionUser": session, "superuser": True, "wrappers": wrappers,
            "roles": sorted(r for r, in conn.execute("SELECT rolname FROM pg_roles")),
            "servers": [], "mappings": []}


def probe(conn, approved, sql, contract, expected):
    import psycopg
    node = approved.get(sql)
    require(node in NODES and conn.autocommit and conn.info.server_version == 160015, "unreviewed foreign SQL")
    require(contract["profile"] == (TABLE if node in TABLE_NODES else CATALOG), "wrong foreign profile")
    before = inventory(conn)
    require(not before["wrappers"], "a registered wrapper could run external code")
    notices = []

    def observe(diag):
        if diag.severity_nonlocalized == "NOTICE":
            notices.append(diag.message_primary)

    conn.add_notice_handler(observe)
    try:
        with conn.transaction(force_rollback=True):
            conn.execute(sql, prepare=False)
            require(expected == "00000" and node in {"CreateFdwStmt", "DropUserMappingStmt"}, (sql, expected))
            after = inventory(conn)
            result = contract["outputForeignState"]
            require({**result, "roles": sorted(result["roles"])} == after, (sql, result, after))
    except psycopg.Error as exc:
        require(expected != "00000" and expected == exc.sqlstate, (sql, expected, exc.sqlstate))
        after = before
    finally:
        conn.remove_notice_handler(observe)
    require(before == inventory(conn), "foreign state escaped rollback")
    skipped = expected == "00000" and node == "DropUserMappingStmt"
    require(not skipped or (len(notices) == 1 and "skipping" in notices[0]), (sql, notices))
    return {"foreign": {"changed": before != after, "skipped": skipped, "wrappers": after["wrappers"]}}


def validate(receipt, row):
    node = row["nativeNodeOrState"]
    info = receipt.get("foreign", {})
    created = receipt["status"] == "valid" and node == "CreateFdwStmt"
    skipped = receipt["status"] == "valid" and node == "DropUserMappingStmt"
    require(is_foreign(row) and (created or skipped or receipt["status"] == "invalid") and
            info.get("changed") is created and info.get("skipped") is skipped and
            isinstance(info.get("wrappers"), list) and len(info["wrappers"]) == int(created),
            "missing foreign catalog observation")
    if created:
        w, = info["wrappers"]
        require(w.get("owner") == "sqlean_test" and w.get("usage") is True and w.get("name") and
                w["handler"] is None and w["validator"] in (None, ["pg_catalog", "postgresql_fdw_validator"]) and
                isinstance(w["options"], list), "unexpected stored wrapper")


CASES = [
    ("CreateFdwStmt", "CREATE FOREIGN DATA WRAPPER w OPTIONS (unit 'x=y')", "00000"),
    ("CreateFdwStmt", "CREATE FOREIGN DATA WRAPPER w VALIDATOR pg_catalog.postgresql_fdw_validator", "00000"),
    ("CreateFdwStmt", "CREATE FOREIGN DATA WRAPPER w VALIDATOR absent", "42883"),
    ("CreateFdwStmt", "CREATE FOREIGN DATA WRAPPER w OPTIONS (unit 'x', unit 'y')", "42710"),
    ("AlterFdwStmt", "ALTER FOREIGN DATA WRAPPER w OPTIONS (DROP unit)", "42704"),
    ("CreateForeignServerStmt", "CREATE SERVER s FOREIGN DATA WRAPPER w", "42704"),
    ("AlterForeignServerStmt", "ALTER SERVER s VERSION 'test'", "42704"),
    ("CreateUserMappingStmt", "CREATE USER MAPPING FOR CURRENT_USER SERVER s", "42704"),
    ("AlterUserMappingStmt", "ALTER USER MAPPING FOR PUBLIC SERVER s OPTIONS (DROP unit)", "42704"),
    ("DropUserMappingStmt", "DROP USER MAPPING IF EXISTS FOR missing_role SERVER s", "00000"),
    ("DropUserMappingStmt", "DROP USER MAPPING FOR PUBLIC SERVER s", "42704"),
    ("CreateForeignTableStmt", "CREATE FOREIGN TABLE f (n int) SERVER s", "42704"),
    ("CreateForeignTableStmt", "CREATE FOREIGN TABLE f (n int PRIMARY KEY) SERVER s", "0A000"),
    ("CreateForeignTableStmt", "CREATE FOREIGN TABLE missing.f (n int) SERVER s", "3F000"),
    ("CreateForeignTableStmt", "CREATE FOREIGN TABLE f () INHERITS (missing) SERVER s", "42P01"),
    ("ImportForeignSchemaStmt", "IMPORT FOREIGN SCHEMA a FROM SERVER s INTO missing", "42704"),
    ("CreateForeignTableStmt", "CREATE FOREIGN TABLE f (n date DEFAULT 1) SERVER s", "42804"),
]
# The duplicate column case is paired in check_initial_stock_actions_cli.py.
OUTSIDE = ["CREATE FOREIGN TABLE f (" + fields + ") SERVER s" for fields in
           ("n int DEFAULT absent()", "n int CHECK (absent())",
            "n int GENERATED ALWAYS AS (absent()) STORED", "n varchar(0)", 'n int COLLATE "C"')]
CONTROL_HASH = "1df49b6c74a1a39ec4f413adc31a538cd461fbf74c5db71f8c10d37909545866"
DECLARATION_HASH = "481a7c80aee3adda3021fd18bb4a6de586edc1d21c20d65f873741b598a5f233"


def typed(binary, sql, schema=None):
    p = subprocess.run([binary, "--postgres-typed", *(["--schema", schema] if schema else [])],
                       input=sql, capture_output=True, text=True, timeout=30, check=True)
    item, = json.loads(p.stdout)["statements"]
    return item["static"], item["canonical"]


def main():
    import psycopg
    from check_schema_relation_targets_cli import FORBIDDEN, PARENT, decision
    from check_foreign_table_creation_cli import inspect as inspect_table
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    pairs = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in CASES]
    require(reviewed(pairs) == CONTROL_HASH, "changed foreign controls")
    approved = {q: node for node, s, c in pairs for q in (s, c)}
    with connection(args) as pg, TemporaryDirectory() as tmp:
        explicit = Path(tmp) / "schema.json"
        explicit.write_text('{"tables":[]}')
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            for (node, source, canonical), (_, _, code) in zip(pairs, CASES, strict=True):
                results = []
                for text in (source, canonical):
                    result, _ = typed(args.binary, text)
                    partial = typed(args.binary, text, explicit)[0]
                    from check_initial_standalone_ddl_cli import previous as before_ddl
                    partial = before_ddl(partial, result, text)
                    if node == "CreateFdwStmt" and code == "42710":
                        require(partial["status"] == "invalid" and partial["diagnostic"]["code"] == "foreign.conflict"
                                and partial["staticContract"]["resolution"] == "option-conflict", (text, partial))
                    elif node in {"CreateForeignServerStmt", "AlterForeignServerStmt"}:
                        plan = partial["staticContract"]
                        effect = plan["effect"]
                        create = node == "CreateForeignServerStmt"
                        require(partial["status"] == plan["status"] == "valid" and
                                plan["resolution"] == "conditional-foreign-server" and
                                effect["server"] == "s" and code == "42704" and
                                effect["operation"] == ("insert" if create else "update") and
                                (effect["wrapper"] == "w" and effect["missingWrapper"] == code if create else
                                 effect["missingServer"] == code and effect["replaceVersion"] and
                                 effect["version"] == "test") and
                                plan["obligations"] == [dict(field="foreignState", type="ForeignContract.State")] and
                                "outputForeignState" not in partial and "catalogUnchanged" not in partial, (text, partial))
                    elif node in {"CreateUserMappingStmt", "AlterUserMappingStmt", "DropUserMappingStmt"}:
                        plan = partial["staticContract"]
                        effect = plan["effect"]
                        operation = {"CreateUserMappingStmt": "insert", "AlterUserMappingStmt": "update",
                                     "DropUserMappingStmt": "remove"}[node]
                        absent = "skip" if code == "00000" else "42704"
                        require(partial["status"] == plan["status"] == "valid" and
                                plan["resolution"] == "conditional-user-mapping" and
                                effect["server"] == "s" and effect["operation"] == operation and
                                effect["missingRoleOrServer"] == absent and
                                plan["obligations"] == [dict(field="foreignState", type="ForeignContract.State")] and
                                "outputForeignState" not in partial and "catalogUnchanged" not in partial, (text, partial))
                    elif source in ("CREATE FOREIGN TABLE f (n int) SERVER s",
                                    "CREATE FOREIGN TABLE missing.f (n int) SERVER s"):
                        target = ["missing", "f"] if code == "3F000" else ["f"]
                        require(partial["staticContract"]["target"] == target and
                                partial["staticContract"]["server"] == "s" and
                                inspect_table(partial) == dict(kind="createForeignTable", owner="current-user",
                                    arrayName="_f", builtinUsage=["int4"], options=[], postgresFdwOptions=True,
                                    columns=[dict(name="n", notNull=False, defaultValue=None, options=[],
                                                  type=dict(name="int4", modifier=-1, collation=None))]), partial)
                    elif source == "CREATE FOREIGN TABLE f (n int PRIMARY KEY) SERVER s":
                        require(code == "0A000" and decision(partial, FORBIDDEN) is None, (text, partial))
                    elif source == "CREATE FOREIGN TABLE f () INHERITS (missing) SERVER s":
                        require(code == "42P01" and decision(partial, PARENT) == ["missing"], (text, partial))
                    elif node == "ImportForeignSchemaStmt":
                        from check_foreign_server_lookup_cli import restore
                        request = restore(partial, True)["staticContract"]
                        require(code == "42704" and request["server"] == "s" and request["remote"] == "a"
                                and request["target"] == ["missing"], (text, partial))
                    elif node in {"CreateFdwStmt", "AlterFdwStmt"}:
                        transition = partial["wrapperTransition"]
                        require((transition["sqlstate"] or "00000") == code and
                                partial["status"] == ("valid" if code == "00000" else "invalid") and
                                bool(transition["before"]) == (node == "AlterFdwStmt") and
                                (code == "00000" or transition["before"] == transition["after"]), (text, partial))
                    else:
                        require(partial["status"] == "unsupported", text)
                    expected = "valid" if code == "00000" else "invalid"
                    require(result["status"] == expected and
                            (expected == "valid" or result["diagnostic"]["code"] == "postgresql." + code), result)
                    results.append(probe(conn, approved, text, result, code))
                require(results[0] == results[1], (node, source, results))
            declarations = [("CreateForeignTableStmt", q, typed(args.binary, q)[1]) for q in OUTSIDE]
            require(reviewed(declarations) == DECLARATION_HASH, "changed foreign declaration controls")
            rich = Path(tmp) / "variables.json"
            rich.write_text('{"tables":[],"rawModeVariables":["v"]}')
            for (_, sql, rendered), code in zip(declarations, (None, None, None, "22023", "42804"), strict=True):
                for text in (sql, rendered):
                    prior, _ = typed(args.binary, text, rich)
                    require(prior["status"] == "unsupported" and prior["diagnostic"]["code"] == "foreign_table.catalog",
                            (text, prior))
                    doc, _ = typed(args.binary, text)
                    if code is None:
                        require(doc["status"] == "unsupported" and doc["diagnostic"] == prior["diagnostic"], doc)
                        continue
                    require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code
                            and doc["priorDiagnostic"] == prior["diagnostic"] and doc["externalConditions"]
                            and doc["targetAnalysis"]["phase"] == "column-definition", doc)
                    with conn.transaction(force_rollback=True):
                        try:
                            conn.execute(text)
                        except psycopg.Error as error:
                            require(error.sqlstate == code, (text, error.sqlstate))
                        else:
                            raise AssertionError(text)
    print(f"PASS: {len(CASES)} paired initial foreign commands, 2 column errors and 3 unresolved declarations")


if __name__ == "__main__":
    main()
