#!/usr/bin/env python3
"""Compare role privileges, attributes and exact role/namespace successors on a disposable PG16 cluster."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection
from check_create_schema_cli import STATE, canonical, native

FLAGS = [("SUPERUSER","rolsuper"), ("CREATEDB","rolcreatedb"), ("CREATEROLE","rolcreaterole"),
         ("INHERIT","rolinherit"), ("LOGIN","rolcanlogin"), ("REPLICATION","rolreplication"),
         ("BYPASSRLS","rolbypassrls")]
FLAG_SQL = "array_remove(ARRAY[" + ",".join(f"CASE WHEN {col} THEN '{f}' END" for f,col in FLAGS) + "],NULL)"
# All fixture roles are password-free. Only free and renamed have no cluster
# dependencies or memberships. Recognize newly created independently owned roles.
ROWS = rf"""SELECT json_build_object('bootstrap',pg_get_userbyid(10),'entries',(
  SELECT json_agg(json_build_object('name',rolname, 'flags',{FLAG_SQL},
      'admin', pg_has_role(current_user, oid, 'USAGE WITH ADMIN OPTION'),
      'dropClear',rolname IN ('r_free','r_renamed','new_role','Case Name'),
      'passwordFree',true) ORDER BY rolname COLLATE "C")
  FROM pg_roles WHERE oid=10 OR rolname LIKE 'r\_%' OR rolname IN ('new_role','Case Name')))"""
SNAPSHOT = f"SELECT json_build_object('tables','[]'::json,'application',17,'schemaState',({STATE}),'roleCatalog',({ROWS}))"
CASES = [
    (None, "CREATE USER new_role", "valid", None),
    (None, "CREATE GROUP new_role NOINHERIT", "valid", None),
    (None, 'CREATE ROLE "Case Name" WITH LOGIN REPLICATION BYPASSRLS CREATEDB CREATEROLE', "valid", None),
    (None, "CREATE USER new_role NOLOGIN SUPERUSER", "valid", None),
    (None, "CREATE ROLE new_role LOGIN NOLOGIN", "invalid", "42601"),
    (None, "CREATE ROLE r_free", "invalid", "42710"),
    (None, "CREATE GROUP pg_private_role", "invalid", "42939"),
    ("r_plain", "CREATE ROLE new_role", "invalid", "42501"),
    ("r_manager", "CREATE ROLE new_role", "unsupported", None),
    ("r_manager", "CREATE ROLE new_role SUPERUSER", "invalid", "42501"),
    ("r_manager", "CREATE ROLE new_role CREATEDB", "invalid", "42501"),
    ("r_manager", "CREATE ROLE new_role REPLICATION", "invalid", "42501"),
    ("r_manager", "CREATE ROLE new_role BYPASSRLS", "invalid", "42501"),
    (None, "ALTER USER r_free LOGIN CREATEDB", "valid", None),
    (None, "ALTER ROLE CURRENT_USER INHERIT", "valid", None),
    (None, "ALTER ROLE CURRENT_USER NOSUPERUSER", "invalid", "0A000"),
    (None, "ALTER ROLE pg_monitor LOGIN", "unsupported", "42939"),
    ("r_manager", "ALTER ROLE r_managed LOGIN", "valid", None),
    ("r_manager", "ALTER ROLE r_managed NOSUPERUSER", "invalid", "42501"),
    ("r_manager", "ALTER ROLE r_managed NOCREATEDB", "invalid", "42501"),
    ("r_manager", "ALTER ROLE r_managed NOREPLICATION", "invalid", "42501"),
    ("r_manager", "ALTER ROLE r_managed NOBYPASSRLS", "invalid", "42501"),
    ("r_manager", "ALTER ROLE r_free LOGIN", "invalid", "42501"),
    ("r_plain", "ALTER USER r_plain LOGIN", "invalid", "42501"),
    (None, "ALTER GROUP r_free RENAME TO r_renamed", "valid", None),
    (None, "ALTER USER r_owned RENAME TO r_renamed", "valid", None),
    ("r_manager", "ALTER ROLE r_managed RENAME TO r_renamed", "valid", None),
    (None, "ALTER GROUP r_free RENAME TO pg_reserved", "invalid", "42939"),
    (None, "ALTER ROLE r_free RENAME TO r_owned", "invalid", "42710"),
    (None, "DROP USER r_free", "valid", None),
    (None, "DROP GROUP IF EXISTS r_absent", "valid", None),
    ("r_manager", "DROP ROLE IF EXISTS r_absent", "valid", None),
    ("r_plain", "DROP ROLE IF EXISTS r_absent", "invalid", "42501"),
    ("r_manager", "DROP GROUP r_free", "invalid", "42501"),
    (None, "DROP ROLE r_owned", "invalid", "2BP01"),
    ("r_manager", "DROP ROLE r_managed", "unsupported", None),
    (None, "DROP USER r_absent", "invalid", "42704"),
]


def equivalent(left, right):
    # PostgreSQL's catalog queries have no meaningful role-array order.
    def normalized(state):
        out = json.loads(json.dumps(state))
        schema = out["schemaState"]
        for key in ("roles", "settableRoles"):
            schema[key].sort()
        schema["namespaces"].sort(key=lambda r:r["name"])
        out["roleCatalog"]["entries"].sort(key=lambda r:r["name"])
        return out
    return normalized(left) == normalized(right)


def exercise(psql, path, role, sql, status, sqlstate):
    prefix = f"SET ROLE {role};" if role else ""
    pre = json.loads(native(psql, prefix + SNAPSHOT))
    # Fixture rows may be renamed in a transaction. The propagated clearance
    # classification belongs to the object, including an owner or member.
    path.write_text(json.dumps(pre))
    for spelling in [sql,canonical(sql)]:
        proc = invoke(["--assurance","contract","--schema",str(path)],stdin=spelling)
        report = json.loads(proc.stdout)
        assert (proc.returncode,report["status"],report["profile"]) == (EXIT_CODES[status],status,"sqlean-pg16-role-ddl-v0.1"), (sql,report)
        command = "BEGIN;" + prefix + spelling
        if sqlstate:
            native(psql, command, sqlstate)
        else:
            after = json.loads(native(psql, command + ";" + SNAPSHOT + "; ROLLBACK"))
            if status == "valid":
                rows = after["roleCatalog"]["entries"]
                if " RENAME TO " in sql:
                    old = sql.split()[2]
                    prev = next(e for e in pre["roleCatalog"]["entries"] if e["name"] == old)
                    next(e for e in rows if e["name"]=="r_renamed")["dropClear"] = prev["dropClear"]
                assert equivalent(report["outputCatalog"],after), (sql,report["outputCatalog"],after)
                assert report["catalogUnchanged"] == equivalent(pre,after), sql


def exercise_schema_transition(psql, path):
    before = json.loads(native(psql, SNAPSHOT))
    path.write_text(json.dumps(before))
    create = json.loads(invoke(["--assurance","contract","--schema",str(path)],stdin="CREATE USER new_role").stdout)
    assert create["status"] == "valid"
    after = create["outputCatalog"]
    path.write_text(json.dumps(after))
    schema = json.loads(invoke(["--assurance","contract","--schema",str(path)],
                               stdin="CREATE SCHEMA combined AUTHORIZATION new_role").stdout)
    assert schema["status"]=="valid" and schema["schemaCreated"]
    owner = next(n["owner"] for n in schema["outputNamespaces"] if n["name"]=="combined")
    assert owner == native(psql,"BEGIN; CREATE USER new_role; CREATE SCHEMA combined AUTHORIZATION new_role; "
                                 "SELECT pg_get_userbyid(nspowner) FROM pg_namespace WHERE nspname='combined'; ROLLBACK")
    after["schemaState"]["namespaces"] = schema["outputNamespaces"]
    path.write_text(json.dumps(after))
    dropped = json.loads(invoke(["--assurance","contract","--schema",str(path)],stdin="DROP ROLE new_role").stdout)
    assert dropped["status"] == "invalid"
    native(psql,"BEGIN; CREATE USER new_role; CREATE SCHEMA combined AUTHORIZATION new_role; DROP ROLE new_role", "2BP01")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    with connection(args) as psql, TemporaryDirectory() as work:
        version=int(native(psql,"SHOW server_version_num"))
        assert 160000 <= version < 170000, version
        native(psql,"CREATE ROLE r_free; CREATE ROLE r_owned; CREATE ROLE r_plain; CREATE ROLE r_manager CREATEROLE; "
            "CREATE ROLE r_managed; GRANT r_managed TO r_manager WITH ADMIN TRUE; CREATE SCHEMA role_owned AUTHORIZATION r_owned;")
        for row in CASES:
            exercise(psql,Path(work)/"state.json",*row)
        exercise_schema_transition(psql,Path(work)/"state.json")
        for sql,state in [('CREATE ROLE new_role "inherit"',"42601"),("CREATE ROLE public","42939"),
                          ("CREATE USER none","42939"),("ALTER GROUP new_role LOGIN","42601")]:
            if sql.startswith("ALTER GROUP"):
                assert invoke(["--assurance","syntax"],stdin=sql).returncode != 0, sql
            else:
                result = json.loads(invoke(["--assurance","contract"],stdin=sql).stdout)
                assert result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + state, sql
            native(psql,sql,state)
    print(f"PASS: {len(CASES)} role DDL cases, {len(CASES)*2} source/canonical catalog or SQLSTATE comparisons plus four parser-action controls and a CREATE ROLE/CREATE SCHEMA/DROP ROLE dependency chain on PostgreSQL {version}")


if __name__ == "__main__":
    main()
