#!/usr/bin/env python3
"""Check initial cast deletion, role defaults, index options, maintenance and client encodings.

Only the pinned non-credential commands enter forced-rollback transactions.
For ALTER USER attributes, only the PASSWORD NULL form enters Parse and
Describe. Synthetic non-NULL values are confined to the local CLI.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess

from audit_application_contracts import observe
from check_assurance_cli import EXE
from check_initial_objects_cli import check_addresses
from check_initial_roles_cli import check_initial, comparable, inventory
from check_role_declarations_cli import PROFILE as ROLE_PROFILE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

REVIEWED = "5db9d75af40e3dae943dec0c51fcef21fbaba3065632b3c874ff577a6fffaa07"
DEFAULTS = "sqlean-pg16-initial-role-defaults-v0.1"


def controls():
    current = ["SET witness_1 TO DEFAULT", "SET witness_1 FROM CURRENT", "SET TIME ZONE witness_1"]
    configurations = current + [
        "SET SCHEMA 'value_1'", "SET ROLE witness_1", "SET SESSION AUTHORIZATION witness_1",
        "SET SESSION AUTHORIZATION DEFAULT", "SET XML OPTION DOCUMENT",
        "SET TRANSACTION SNAPSHOT 'value_1'", "SET NAMES 'value_1'",
    ]
    for target in ["ROLE CURRENT_ROLE", "ROLE ALL", "USER CURRENT_ROLE"]:
        for edit in current if target.startswith("USER") else configurations:
            yield f"ALTER {target} {edit};"
    for flag in ["witness_1", "ANALYZE"]:
        yield f"CLUSTER ( {flag} ) witness_1;"
        yield f"REINDEX ( {flag} ) INDEX witness_1;"
    for ty in ["BIT", "VARCHAR", "TIMESTAMP", "INTERVAL", "INTERVAL ( 1 )", "SMALLINT", "BIGINT",
               "REAL", "FLOAT", "DOUBLE PRECISION", "DECIMAL", "DEC", "NUMERIC", "BOOLEAN"]:
        yield f"DROP CAST ( {ty} AS INT );"
        yield f"DROP CAST ( INT AS {ty} );"
    yield "VACUUM ( ANALYZE 1.25 );"
    yield "SET LOCAL NAMES 'value_1';"
    yield "SET SESSION NAMES 'value_1';"
    # Additional witnesses vary object identity, quoting, role scope, numeric
    # arguments, reserved flags and dependent system casts.
    yield from [
        "DROP CAST IF EXISTS (smallint AS bigint) CASCADE;",
        "DROP CAST (numeric AS numeric) RESTRICT;",
        "DROP CAST (text AS numeric);",
        "DROP CAST (int[] AS float8[]);",
        "DROP CAST IF EXISTS (varchar AS integer);",
        "DROP CAST (numeric(6,2) AS bigint);",
        "DROP CAST (boolean AS text);",
        "DROP CAST (smallint AS bit);",
        "DROP CAST (double precision AS money);",
        "DROP CAST (pg_catalog.int2 AS pg_catalog.int4);",
        "CLUSTER (arbitrary_flag) absent_relation;",
        "REINDEX (arbitrary_flag) TABLE absent_relation;",
        "VACUUM (full 0.0);",
        "VACUUM (verbose 1.0);",
        "ANALYZE (skip_locked 2.125) absent_relation;",
        "SET SESSION NAMES 'not_an_encoding';",
        "SET LOCAL NAMES 'not_an_encoding';",
        "ALTER ROLE CURRENT_USER SET absent_setting TO DEFAULT;",
        "ALTER USER SESSION_USER RESET absent_setting;",
        "ALTER ROLE ALL SET absent_setting FROM CURRENT;",
        "ALTER ROLE CURRENT_USER SET absent_setting TO 'x';",
        "ALTER ROLE ALL SET TIME ZONE 'UTC';",
        "ALTER USER CURRENT_USER SET TIME ZONE 'Europe/London';",
        "ALTER ROLE CURRENT_ROLE SET TIME ZONE DEFAULT;",
        "ALTER ROLE ALL SET TIME ZONE LOCAL;",
        "ALTER USER CURRENT_USER SET SCHEMA 'MixedCase';",
        "ALTER ROLE ALL SET SCHEMA 'select';",
        "ALTER ROLE ALL SET SCHEMA 'public';",
        "ALTER ROLE CURRENT_USER IN DATABASE postgres SET XML OPTION CONTENT;",
        "ALTER ROLE ALL SET ROLE 'absent_role';",
        "ALTER ROLE ALL SET SESSION AUTHORIZATION 'absent_role';",
        "ALTER ROLE CURRENT_USER SET SESSION AUTHORIZATION DEFAULT;",
        "ALTER ROLE ALL SET NAMES 'UTF-8';",
        "ALTER ROLE ALL SET TIME ZONE zone_9;",
        "ALTER ROLE ALL SET TRANSACTION SNAPSHOT 'x';",
    ]


def typed(binary, queries):
    for i in range(0, len(queries), 12):
        batch = queries[i:i + 12]
        result = subprocess.run([binary, "--postgres-typed"], input="\n".join(batch),
                                check=True, capture_output=True, timeout=30, text=True)
        for q, doc in zip(batch, json.loads(result.stdout)["statements"], strict=True):
            yield q, doc["canonical"], doc["static"]


def verify_inventory(db, pg):
    check_initial(db)
    check_addresses(db, pg)
    require(db.execute("""
        SELECT NOT EXISTS(TABLE pg_db_role_setting) AND NOT EXISTS(TABLE pg_event_trigger)
           AND NOT EXISTS(SELECT FROM pg_settings WHERE lower(name) IN ('absent_setting','witness_1'))
           AND NOT EXISTS(SELECT FROM pg_roles WHERE rolname IN ('absent_role','witness_1'))
           AND NOT EXISTS(SELECT FROM pg_class WHERE relname IN ('witness_1','absent_relation'))
           AND current_setting('allow_system_table_mods') = 'off'
           AND current_setting('server_encoding') = 'UTF8'
           AND current_setting('quote_all_identifiers') = 'off'
           AND current_setting('TimeZone') = 'UTC'
           AND NOT EXISTS(SELECT FROM pg_cast WHERE oid >= 12000 OR oid = 0)
    """).fetchone() == (True,), "expected pinned PostgreSQL 16.15 stock catalog")


def probe(db, sql, before):
    """No standalone VACUUM or CLUSTER is run. Option errors precede target lookup."""
    import psycopg
    require("password" not in sql.lower(), "unexpected credential syntax")
    try:
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL statement_timeout='2s'")
            db.execute(sql, prepare=False)
            after = inventory(db)
    except psycopg.Error as error:
        return error.sqlstate, before
    return "00000", after


def compare(sql, contract, native, before):
    state, after = native
    require(contract["assurance"] == "declarative", sql)
    if sql.startswith("ALTER "):
        encoding = " SET NAMES " in sql
        # Both zone resets delete a saved setting without consulting the zone inventory.
        zone_reset = sql.endswith((" SET TIME ZONE DEFAULT;", " SET TIME ZONE LOCAL;"))
        expected_profile = ROLE_PROFILE if encoding or zone_reset else DEFAULTS
        conditions = contract.get("externalConditions")
        require(contract["profile"] == expected_profile and conditions, (sql, expected_profile, contract["profile"]))
        if zone_reset:
            require(any("freshly initialized PostgreSQL 16.15 cluster" in premise for premise in conditions)
                    and state == "00000" and before == after, sql)
        if encoding:
            require(any("UTF8 database" in premise and "default conversions in both directions" in premise
                        for premise in conditions), sql)
    if state != "00000":
        require(contract["status"] == "invalid" and contract["diagnostic"]["code"] == "postgresql." + state,
                (sql, state, contract.get("status"), contract.get("diagnostic")))
        return
    require(contract["status"] == "valid" and contract["evidence"] == "declarative-derivation"
            and contract["outputColumns"] == [] and contract["catalogUnchanged"] is (before == after), sql)
    if sql.startswith("ALTER "):
        require(comparable(contract["outputCatalog"]) == after, f"wrong role default after {sql}")
    else:
        require(sql.startswith("DROP CAST IF EXISTS") and contract["outputInitialObject"]["skipped"], sql)


def check_aliases(db, binary, before):
    # The backend sees only NULL in the attribute position. Even that form
    # is only prepared and described. No ALTER USER is executed here.
    for name in ["CURRENT_ROLE", "CURRENT_USER", "SESSION_USER"]:
        null = f"ALTER USER {name} PASSWORD NULL;"
        (source, rendered, contract), = typed(binary, [null])
        require(source == rendered == null and contract["status"] == "valid", name)
        for spelling in (source, rendered):
            require(observe(db, spelling, {}) == {"status": "described", "parameters": [], "columns": []}, name)
        local = [f"ALTER USER {name} {style}PASSWORD 'example_text';" for style in ["", "ENCRYPTED "]]
        for sql, canonical, projection in typed(binary, local):
            require(sql == canonical and projection["status"] == "valid" and not projection["catalogUnchanged"]
                    and "outputCatalog" not in projection, "expected registration-only user alias")
            # The projected row omits exactly the field changed by this
            # attribute. It cannot be reused as a full role successor.
            expected = comparable(before)
            target, = [r for r in expected["roleCatalog"]["entries"] if r["name"] == "sqlean_test"]
            del target["passwordFree"]
            require(comparable(projection["outputRoleRegistration"]) == expected, "incorrect role projection")


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    pairs = list(typed(args.binary, list(controls())))
    stamp = hashlib.sha256(json.dumps(sorted((s, t) for s, t, _ in pairs)).encode()).hexdigest()
    require(len(pairs) == 93 and stamp == REVIEWED, "unreviewed utility command or rendering")
    # Existing identity-cast checks carry a reusable successor. A
    # successful missing-object projection must not replace that evidence.
    for sql, _, contract in typed(args.binary, ["DROP CAST IF EXISTS (INT AS INT);",
                                               "DROP CAST IF EXISTS (INT AS INT[]);"]):
        require(contract["status"] == "valid" and contract.get("catalogUnchanged")
                and contract.get("initialAdministration") == {"integerCasts": {"casts": []}}, sql)
    results = Counter()
    with connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres", autocommit=True) as db:
        verify_inventory(db, pg)
        before = inventory(db)
        for sql, rendered, contract in pairs:
            native = probe(db, sql, before)
            require(native == probe(db, rendered, before), f"different PostgreSQL result for {sql} and {rendered}")
            compare(sql, contract, native, before)
            results[native[0]] += 1
        require(results == {"00000": 35, "2BP01": 25, "42704": 17, "42601": 10, "22023": 6}, results)
        check_aliases(db, args.binary, before)
        check_initial(db)
    print("PostgreSQL 16.15 verified 93 utility pairs and 3 NULL alias forms. Six erased projections checked locally.")


if __name__ == "__main__":
    main()
