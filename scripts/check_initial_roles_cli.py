#!/usr/bin/env python3
"""Check PostgreSQL 16.15 role judgments and projected initdb registrations.

The whole-source progress gate calls approved before replaying any role
statement. The stand-alone CLI uses only the focused controls below. All
mutations occur in a private cluster and are rolled back independently.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_role_declarations_cli import PROFILE, ROWS, STATE, comparable
from check_role_settings_cli import SETTINGS

# Compare password absence only. The stock bootstrap user can observe the
# Boolean directly, without creating a helper function or seeding any roles.
ROLE_ROWS = ROWS.replace("public.sqlean_password_free(r.oid)",
                         "(SELECT a.rolpassword IS NULL FROM pg_authid a WHERE a.oid=r.oid)")
SNAP = f"""SELECT json_build_object('tables','[]'::json, 'schemaState',({STATE}),
    'roleCatalog',({ROLE_ROWS})::jsonb || jsonb_build_object('settings',({SETTINGS})))"""
INITIAL = "b675d43ca291f90b263d633364a8ae8ff9a0e3dccbdd6c52b7cfed17675696d8"
# Sorted triples (native node, input hash, rendering hash) for all 714
# credential-free role statements. Literal-option pairs have a separate narrow gate.
REVIEWED = "6ff62b55aaa4917b7ad34bf26806bd12f078adf36686089a68eb6091a03214a8"
LITERALS = "a756b1f39bcaf1d249a1938062d1baa2a00586d86a770fb6598d9638ba65c60e"
TAGS = {"CreateRoleStmt", "AlterRoleStmt", "DropRoleStmt", "GrantRoleStmt", "AlterRoleSetStmt", "RenameStmt"}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def fingerprint(catalog):
    return sha(json.dumps(catalog, sort_keys=True, separators=(",", ":")))


def is_role(row):
    return row["nativeNodeOrState"] in TAGS and row["emptyCatalogContract"]["profile"] == PROFILE


def eligible(text):
    sql = text.strip().removesuffix(";")
    return (bool(re.match(r"(?i)(?:(?:CREATE|ALTER|DROP)\s+(?:ROLE|USER|GROUP)|GRANT|REVOKE)\b", sql))
            and not re.search(r"(?i)\bpassword\b(?!\s+NULL\b)|[;\\]", sql))


def literal(text):
    # Only the reviewed NOLOGIN registrations and missing regression targets.
    return bool(re.fullmatch(r'(?ia)(?:CREATE ROLE|ALTER (?:ROLE|USER))\s+(?:"regress_\w+"|regress_\w+)'
                             r" (?:ENCRYPTED )?PASSWORD '[^'\\;]{0,256}'", text.strip().removesuffix(";")))


def approved(rows):
    pairs, literals = [], []
    for row in rows:
        if row["native"] != "accepted" or not is_role(row):
            continue
        if eligible(row["sql"]) and eligible(row["canonical"]):
            group = pairs
        elif literal(row["sql"]) and literal(row["canonical"]):
            group = literals
        else:
            return False
        group.append((row["nativeNodeOrState"], sha(row["sql"]), sha(row["canonical"])))
    return (len(pairs) == 714 and sha(json.dumps(sorted(pairs))) == REVIEWED
            and len(literals) == 26 and sha(json.dumps(sorted(literals))) == LITERALS)


def inventory(conn):
    return comparable(conn.execute(SNAP).fetchone()[0])


def check_initial(conn):
    require(conn.autocommit and conn.info.server_version == 160015, "expected a private PG 16.15 session")
    require(fingerprint(inventory(conn)) == INITIAL, "changed initdb role, privilege or schema state")


def probe(conn, text, contract, expected):
    """Compare a single approved command, including unchanged IF EXISTS outcomes."""
    import psycopg
    require(contract["profile"] == PROFILE and (eligible(text) or literal(text)), "outside the reviewed role projection")
    require((contract["status"] == "valid" and expected == "00000") or
            (contract["status"] == "invalid" and contract["diagnostic"]["code"] == "postgresql." + expected),
            "inconsistent role status or SQLSTATE")
    check_initial(conn)
    registration = literal(text) and expected == "00000"
    if registration:
        previous = {row["name"] for row in inventory(conn)["roleCatalog"]["entries"]}
    after = INITIAL
    with conn.transaction(force_rollback=True):
        try:
            conn.execute(text, prepare=True)
        except psycopg.Error as exc:
            require(exc.sqlstate == expected, (sha(text), expected, exc.sqlstate))
        else:
            require(expected == "00000", ("unexpected role success", sha(text), expected))
            actual = inventory(conn)
            if registration:
                new, = [row for row in actual["roleCatalog"]["entries"] if row["name"] not in previous]
                del new["passwordFree"]
                require("outputCatalog" not in contract and comparable(contract["outputRoleRegistration"]) == actual,
                        ("wrong projected NOLOGIN registration", sha(text)))
            else:
                require(comparable(contract["outputCatalog"]) == actual, ("wrong role successor", sha(text)))
            after = fingerprint(actual)
            require(contract["catalogUnchanged"] is (after == INITIAL), ("wrong unchanged flag", sha(text)))
    info = {"beforeSha256": INITIAL, "afterSha256": after, "unchanged": after == INITIAL}
    if registration:
        info["registrationOnly"] = True
    return {"role": info}


def validate(receipt, row):
    """Check individual catalog receipts in the saved progress report."""
    info = receipt.get("role")
    limited = literal(row["sql"]) and literal(row["canonical"])
    require(is_role(row) and (limited or (eligible(row["sql"]) and eligible(row["canonical"]))) and info
            and info.get("registrationOnly", False) is (limited and receipt["status"] == "valid")
            and info.get("beforeSha256") == INITIAL and re.fullmatch("[0-9a-f]{64}", info.get("afterSha256", ""))
            and info.get("unchanged") is (info["afterSha256"] == INITIAL), "malformed role catalog evidence")
    if receipt["status"] == "invalid" or row["nativeNodeOrState"] == "DropRoleStmt":
        require(info["unchanged"], "failed or skipped role operation changed the catalog")
    if receipt["status"] == "valid" and row["nativeNodeOrState"] == "CreateRoleStmt":
        require(not info["unchanged"], "role creation failed to add a catalog row")


CONTROLS = [
    ("CREATE USER newcomer WITH NOINHERIT CONNECTION LIMIT 3", "00000"),
    ("CREATE GROUP newcomer IN ROLE pg_monitor", "00000"),
    ("CREATE ROLE newcomer IN ROLE pg_database_owner", "XX000"),
    ("CREATE ROLE newcomer ADMIN pg_database_owner", "XX000"),
    ("CREATE ROLE newcomer ROLE newcomer", "0LP01"),
    ("CREATE ROLE duplicate LOGIN NOLOGIN", "42601"),
    ("CREATE ROLE pg_unused", "42939"),
    ("DROP ROLE new_reader", "42704"),
    ("DROP ROLE IF EXISTS new_reader, other_reader", "00000"),
    ("DROP ROLE CURRENT_USER", "22023"),
    ("DROP ROLE sqlean_test", "55006"),
    ("ALTER ROLE pg_unused NOLOGIN", "42939"),
    ("ALTER ROLE PUBLIC NOLOGIN", "42704"),
    ("ALTER ROLE CURRENT_USER NOSUPERUSER", "0A000"),
    ("ALTER ROLE CURRENT_USER SET application_name TO 'stock test'", "00000"),
    ("ALTER ROLE missing IN DATABASE otherdb SET enable_seqscan TO on", "42704"),
    ("ALTER ROLE CURRENT_USER IN DATABASE otherdb SET enable_seqscan TO on", "3D000"),
    ("ALTER ROLE missing RENAME TO other", "42704"),
    ("GRANT pg_monitor TO missing", "42704"),
    ("REVOKE new_reader FROM missing", "42704"),
]
CONTROL_PAIRS = "50b203c7e2e6ad7a292b8fdfa1b34d639baab0d07868d2bd14fa9c541990a252"


REGISTRATION_CONTROLS = [
    ("CREATE ROLE regress_newcomer ENCRYPTED PASSWORD ''", "00000"),
    ("CREATE ROLE regress_newcomer PASSWORD 'example'", "00000"),
    ("ALTER ROLE regress_missing PASSWORD 'example'", "42704"),
    ("ALTER USER regress_missing ENCRYPTED PASSWORD ''", "42704"),
]
REGISTRATION_PAIRS = "0556c90e1a30d73d4eceaad45b4a2f039925cd0585cdb2d9e8dfa9647e9af54c"


def typed(binary, sql, schema=None):
    args = [binary, "--postgres-typed"]
    if schema:
        args += ["--schema", schema]
    proc = subprocess.run(args, input=sql, capture_output=True, text=True, timeout=30, check=True)
    item, = json.loads(proc.stdout)["statements"]
    require("roleDDL" in item["ast"], (sql, list(item["ast"])))
    return item["static"], item["canonical"]


def empty_password(conn, binary, path):
    # PostgreSQL clears an empty password without removing LOGIN. Keep this
    # single reviewed pair separate from the NOLOGIN registration projection.
    sql = "CREATE ROLE new_reader LOGIN PASSWORD ''"
    row, canonical = typed(binary, sql)
    require(sha(json.dumps((sha(sql), sha(canonical)))) ==
            "5c71ff0ef6bf0b810422d7ae489d4500f4caeaa6e5c090e0ab59922c1bd91d7a",
            "unreviewed empty password control")
    require(row["status"] == "valid" and row["profile"] == PROFILE
            and row["controlPrincipal"] == dict(rule="role-attributes", sqlstate="00000")
            and row["evidence"] == "declarative-derivation" and row["externalConditions"]
            and row["priorDiagnostic"]["code"] == "role.catalog" and row["catalogUnchanged"] is False,
            "expected a conditional stock role registration")
    for text in (sql, canonical):
        require(typed(binary, text) == (row, canonical), "empty password rendering changed")
        compact, form = typed(binary, text, path)
        plan = compact.pop("staticContract")
        require(form == canonical and compact == row and plan["kind"] == "role-resolution"
                and plan["resolution"]["operation"] == "create"
                and [o["field"] for o in plan["obligations"]] ==
                ["schemaState", "roleCatalog", "roleCatalog.entries", "roleCatalog.selfGrant"],
                "changed compact role assumptions")
        check_initial(conn)
        with conn.transaction(force_rollback=True):
            conn.execute(text, prepare=True)
            after = inventory(conn)
            new, = [entry for entry in after["roleCatalog"]["entries"] if entry["name"] == "new_reader"]
            require(new["passwordFree"] is True and "LOGIN" in new["flags"]
                    and comparable(row["outputCatalog"]) == after, "wrong empty password role successor")
        check_initial(conn)


def controls(conn, binary, path):
    check_initial(conn)
    cases = [(sql, state, *typed(binary, sql)) for sql, state in CONTROLS]
    pairs = sorted((sha(sql), sha(form)) for sql, _, _, form in cases)
    require(sha(json.dumps(pairs)) == CONTROL_PAIRS, "unreviewed role controls")
    extra = [(sql, state, *typed(binary, sql)) for sql, state in REGISTRATION_CONTROLS]
    pairs = sorted((sha(sql), sha(form)) for sql, _, _, form in extra)
    require(sha(json.dumps(pairs)) == REGISTRATION_PAIRS, "unreviewed role registrations")
    for sql, expected, result, canonical in cases + extra:
        rendered, again = typed(binary, canonical)
        require(result == rendered and again == canonical, ("role rendering changed", sql))
        if expected == "00000":
            require(result["status"] == "valid" and result["evidence"] == "declarative-derivation", sql)
        else:
            require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + expected,
                    (sql, result.get("diagnostic")))
        source = probe(conn, sql, result, expected)
        require(source == probe(conn, canonical, rendered, expected), ("different role successors", sql))
    path.write_text('{"tables":[]}')
    empty_password(conn, binary, path)
    # Existing conditional judgments must retain their explicit authority requirements.
    conditional, _ = typed(binary, "CREATE ROLE newcomer", path)
    require(conditional["status"] == "valid" and conditional["roleEffect"]["requiresAbsent"]
            and conditional["roleEffect"]["creatorFlagsOrSuperuser"] == ["CREATEROLE"]
            and "outputCatalog" not in conditional and "catalogUnchanged" not in conditional,
            "role creation needs explicit name and authority conditions")
    removal, _ = typed(binary, "DROP ROLE new_reader", path)
    require(removal["status"] == "valid" and removal["roleEffect"]["whenAbsent"] == "excluded"
            and removal["roleEffect"]["requiresAny"] == ["SUPERUSER", "CREATEROLE"]
            and "outputCatalog" not in removal and "catalogUnchanged" not in removal,
            "role removal needs explicit name, authority and dependency conditions")
    for sql, _ in REGISTRATION_CONTROLS:
        unbound, _ = typed(binary, sql, path)
        added = [] if sql.startswith("CREATE") else ["regress_missing"]
        require(unbound["status"] == "valid" and unbound["roleTransition"]["kind"] == "registration"
                and unbound["roleTransition"]["additionalRoles"] == added and "outputCatalog" not in unbound
                and "passwordFree" not in json.dumps(unbound["roleTransition"]), "conditional role registration")
    # A real explicit catalog reverses the absent-role result.
    with conn.transaction(force_rollback=True):
        conn.execute("CREATE ROLE new_reader NOLOGIN")
        path.write_text(json.dumps(inventory(conn)))
        bound, _ = typed(binary, "DROP ROLE new_reader", path)
        require(bound["status"] == "valid", "explicit role state ignored")
        conn.execute("DROP ROLE new_reader")
        require(comparable(bound["outputCatalog"]) == inventory(conn), "wrong explicit role successor")
    check_initial(conn)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-roles-") as temp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            controls(conn, args.binary, Path(temp) / "explicit.json")
    print(f"PASS: {len(CONTROLS) + len(REGISTRATION_CONTROLS) + 1} PG16 role controls in both spellings and explicit catalog precedence")


if __name__ == "__main__":
    main()
