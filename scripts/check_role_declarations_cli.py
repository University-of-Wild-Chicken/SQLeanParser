#!/usr/bin/env python3
"""Replay PostgreSQL role definitions and compare row attributes, privileges and membership grants."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import STATE, canonical, native
from check_membership_cli import ACL
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import load_cases
from check_role_ddl_cli import FLAG_SQL

FAMILIES = {"CreateUserStmt", "CreateRoleStmt", "CreateGroupStmt",
            "AlterRoleStmt", "AlterGroupStmt", "DropRoleStmt"}
PROFILE = "sqlean-pg16-role-ddl-v0.1"
# Graph clearance excludes object dependencies. Membership edges have their own projection.
CLEAR = """r.oid >= 16384 AND NOT EXISTS (SELECT FROM pg_shdepend d WHERE
    d.refclassid='pg_authid'::regclass AND d.refobjid=r.oid AND d.classid<>'pg_auth_members'::regclass)"""
GRAPH = f"""SELECT json_build_object('objectClear',(SELECT coalesce(json_agg(rolname ORDER BY rolname),'[]')
    FROM pg_roles r WHERE {CLEAR}), 'databaseOwner', (SELECT pg_get_userbyid(datdba) FROM pg_database WHERE datname=current_database()),
    'databaseCreateGrantees',(SELECT coalesce(json_agg(pg_get_userbyid(grantee)),'[]') FROM {ACL} WHERE privilege_type='CREATE' AND grantee<>0),
    'publicDatabaseCreate',exists(SELECT FROM {ACL} WHERE privilege_type='CREATE' AND grantee=0),
    'edges',(SELECT coalesce(json_agg(json_build_object('role',pg_get_userbyid(roleid),
    'member',pg_get_userbyid(member),'grantor',pg_get_userbyid(grantor),'admin',admin_option,
    'inherit',inherit_option,'set',set_option) ORDER BY roleid,member,grantor),'[]') FROM pg_auth_members))"""
ROWS = f"""SELECT json_build_object('bootstrap',pg_get_userbyid(10), 'memberships',({GRAPH}),
    'selfGrant', json_build_array(current_setting('createrole_self_grant') LIKE '%inherit%',
                                  current_setting('createrole_self_grant') LIKE '%set%'),
    'entries',(SELECT json_agg(json_build_object('name',rolname,'flags',{FLAG_SQL},
    'admin',pg_has_role(current_user,r.oid,'USAGE WITH ADMIN OPTION'),
    'dropClear',({CLEAR}) AND NOT EXISTS(SELECT FROM pg_auth_members m WHERE r.oid IN (m.roleid,m.member,m.grantor)),
    'passwordFree', public.sqlean_password_free(r.oid), 'validUntil',rolvaliduntil::text,
    'connectionLimit',rolconnlimit) ORDER BY rolname) FROM pg_roles r))"""
SNAP = f"SELECT json_build_object('tables','[]'::json,'schemaState',({STATE}),'roleCatalog',({ROWS}))"
SETUP = """CREATE FUNCTION public.sqlean_password_free(oid) RETURNS boolean
    LANGUAGE sql STABLE SECURITY DEFINER SET search_path=pg_catalog
    RETURN (SELECT rolpassword IS NULL FROM pg_authid WHERE oid=$1);
CREATE ROLE m_manager CREATEROLE; CREATE ROLE m_parent; CREATE ROLE m_a;
CREATE ROLE m_b NOINHERIT; CREATE ROLE m_super SUPERUSER; CREATE ROLE m_owned;
GRANT m_parent TO m_manager WITH ADMIN TRUE, INHERIT FALSE, SET FALSE;
CREATE SCHEMA m_owned_schema AUTHORIZATION m_owned"""
CASES = [
    (None, "CREATE ROLE fresh WITH PASSWORD 'role fixture' LOGIN CONNECTION LIMIT +4 VALID UNTIL '2032-02-29T04:05:06Z'", "valid"),
    (None, "CREATE USER fresh SYSID 32 SYSID 33 ENCRYPTED PASSWORD '' VALID UNTIL 'infinity'", "valid"),
    (None, "CREATE GROUP fresh CONNECTION LIMIT -1 USER m_a,m_b ADMIN m_b IN GROUP m_parent", "valid"),
    (None, "CREATE ROLE fresh IN ROLE pg_monitor ROLE m_b", "valid"),
    (None, "CREATE ROLE fresh ROLE fresh", "invalid"),
    (None, "CREATE USER fresh PASSWORD NULL PASSWORD 'value'", "invalid"),
    (None, "CREATE ROLE fresh CONNECTION LIMIT -2", "invalid"),
    (None, "CREATE USER fresh VALID UNTIL '2031-02-29T00:00:00Z'", "invalid"),
    (None, "CREATE USER fresh VALID UNTIL 'localtime'", "unsupported"),
    (None, "ALTER ROLE m_b PASSWORD 'role fixture' CONNECTION LIMIT 0 VALID UNTIL '-infinity'", "valid"),
    ("m_b", "ALTER USER CURRENT_USER PASSWORD ''", "valid"),
    ("m_b", "ALTER USER CURRENT_USER PASSWORD NULL", "valid"),
    ("m_b", "ALTER USER m_a PASSWORD 'role fixture'", "invalid"),
    ("m_b", "ALTER ROLE CURRENT_USER CONNECTION LIMIT 1", "invalid"),
    ("m_manager", "CREATE USER fresh", "valid"),
    ("m_manager", "CREATE GROUP fresh IN ROLE m_parent ADMIN m_a", "valid"),
    ("m_manager", "CREATE USER fresh IN ROLE m_super", "invalid"),
    ("m_manager", "ALTER ROLE m_parent USER m_b", "valid"),
    (None, "DROP ROLE m_a, m_b", "valid"),
    (None, "DROP GROUP IF EXISTS absent_role, m_a, m_a", "valid"),
    (None, "DROP USER m_a, absent_role", "invalid"),
    (None, "DROP ROLE m_a, m_owned", "invalid"),
    (None, "DROP GROUP IF EXISTS CURRENT_ROLE, m_a", "invalid"),
    ("m_manager", "DROP ROLE m_parent,m_a", "invalid"),
    (None, "CREATE ROLE current_user UNENCRYPTED PASSWORD 'value'", "invalid"),
    (None, 'CREATE ROLE fresh "inherit"', "invalid"),
]


def observed(pg, script):
    result = subprocess.run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose"],
                            input=script, capture_output=True, text=True, timeout=30)
    if result.returncode:
        match = re.search(r"ERROR:  ([A-Z0-9]{5}):", result.stderr)
        assert match, result.stderr
        return match.group(1), None
    return "00000", json.loads(result.stdout)


def comparable(doc):
    data = json.loads(json.dumps(doc))
    for field in ("roles", "settableRoles"):
        data["schemaState"][field].sort()
    data["schemaState"]["namespaces"].sort(key=lambda n: n["name"])
    rc = data["roleCatalog"]
    rc["entries"].sort(key=lambda r: r["name"])
    graph = rc["memberships"]
    for name in ("objectClear", "databaseCreateGrantees"):
        graph[name].sort()
    graph["edges"].sort(key=lambda row: (row["role"], row["member"], row["grantor"]))
    return data


def compare(pg, path, sql, start, required):
    result = invoke(["--assurance", "contract", "--schema", str(path)], stdin=sql)
    assert result.stdout and not result.stderr, (sql, result.stderr)
    doc = json.loads(result.stdout)
    status = doc["status"]
    assert doc["profile"] == PROFILE and result.returncode == EXIT_CODES[status], (sql, doc)
    if required:
        assert status == required, (sql, status, doc.get("diagnostic"))
    state, database = observed(pg, start + sql.rstrip(";") + ";" + SNAP + ";ROLLBACK;")
    if status == "valid":
        assert state == "00000", (sql, state)
        expected, actual = comparable(doc["outputCatalog"]), comparable(database)
        if expected != actual:
            diff = {k: (v, actual["roleCatalog"].get(k)) for k, v in expected["roleCatalog"].items()
                    if v != actual["roleCatalog"].get(k)}
            if "entries" in diff:
                left, right = diff["entries"]
                diff["entries"] = ([r for r in left if r not in right], [r for r in right if r not in left])
            raise AssertionError((sql, "catalog mismatch", diff,
                                  {k: actual["schemaState"][k] for k in actual["schemaState"]
                                   if expected["schemaState"][k] != actual["schemaState"][k]}))
    elif status == "invalid":
        assert state != "00000", (sql, state, doc["diagnostic"])
        code = doc["diagnostic"]["code"]
        if code.startswith("postgresql."):
            assert code == "postgresql." + state, (sql, code, state)
    return status, state, database


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as temp:
        version = int(native(pg, "SHOW server_version_num"))
        assert version // 10000 == 16
        native(pg, SETUP)
        path = Path(temp) / "role.json"
        cache = {}

        def pair(actor, sql, required=None, self_grant=""):
            start = "BEGIN; SET LOCAL TIME ZONE 'UTC';"
            start += "SET LOCAL createrole_self_grant='" + self_grant + "';"
            if actor:
                start += "SET LOCAL ROLE " + actor + ";"
            if start not in cache:
                ok, before = observed(pg, start + SNAP + ";ROLLBACK;")
                assert ok == "00000"
                cache[start] = json.dumps(before)
            path.write_text(cache[start])
            written = canonical(sql)
            assert canonical(written) == written, sql
            a = compare(pg, path, sql, start, required)
            b = compare(pg, path, written, start, required)
            assert (a[:2] == b[:2] and (a[2] is None or comparable(a[2]) == comparable(b[2]))), (sql, written)
            return a[0]

        for actor, sql, status in CASES:
            pair(actor, sql, status)
        for option in ("inherit", "set", "inherit,set"):
            pair("m_manager", "CREATE USER fresh PASSWORD NULL", "valid", option)
        rows = [r for r in load_cases() if r.get("grammar_family") in FAMILIES]
        assert len(rows) == 508
        outcomes = Counter()
        for row in rows:
            outcomes[pair(None, row["sql"])] += 1
    print(f"PASS: {len(rows)} fixed role declarations and {len(CASES)+3} privilege and attribute controls, "
          f"source/canonical AST, SQLSTATE and pg_authid/pg_auth_members comparisons on PostgreSQL {version}; {dict(outcomes)}")


if __name__ == "__main__":
    main()
