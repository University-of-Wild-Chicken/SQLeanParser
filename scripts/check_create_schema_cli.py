#!/usr/bin/env python3
"""Compare CREATE SCHEMA certificates to PG16's observed role, ACL and namespace catalogs."""
import argparse
import json
import re
from pathlib import Path
import subprocess
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection


PROFILE = "sqlean-pg16-create-schema-v0.1"
NAMESPACES = """SELECT coalesce(json_agg(json_build_object('name', nspname, 'owner', pg_get_userbyid(nspowner))
    ORDER BY nspname COLLATE "C"), '[]') FROM pg_namespace"""
STATE = """SELECT json_build_object('roles', (SELECT json_agg(rolname) FROM pg_roles),
    'currentUser', current_user, 'sessionUser', session_user,
    'databaseCreate', has_database_privilege(current_user, current_database(), 'CREATE'),
    'settableRoles', (SELECT json_agg(rolname) FROM pg_roles WHERE pg_has_role(current_user, oid, 'SET')),
    'namespaces', (""" + NAMESPACES + """))"""


def native(psql, sql, state=None):
    result = subprocess.run([*psql, "-XAtq", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose", "-c", sql],
                            capture_output=True, text=True, timeout=30)
    if state is None:
        if result.returncode:
            raise AssertionError((sql, result.stderr))
    elif result.returncode == 0 or f"ERROR:  {state}:" not in result.stderr:
        raise AssertionError((sql, state, result.stderr))
    return result.stdout.strip()


def cert(sql, path, tier="contract", status="valid", profile=PROFILE):
    proc = invoke(["--assurance", tier, "--schema", str(path)], stdin=sql)
    report = json.loads(proc.stdout)
    if (report["status"], report["profile"], proc.returncode) != (status, profile, EXIT_CODES[status]):
        raise AssertionError((sql, tier, report))
    if status in ("valid", "checked") and report["outputColumns"] != []:
        raise AssertionError((sql, report))
    return report


def canonical(sql):
    proc = invoke(["--postgres"], stdin=sql)
    if proc.returncode:
        raise AssertionError((sql, proc.stderr))
    return proc.stdout.strip()


def registry(pg):
    originals = [json.loads(line) for line in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    generated = json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text())
    state = """SELECT coalesce(json_agg(json_build_array(nspname,pg_get_userbyid(nspowner)) ORDER BY nspname),'[]')
      FROM pg_namespace WHERE nspname NOT LIKE 'pg_%';
      SELECT coalesce(json_agg(json_build_array(nspname,relname,relkind,relpersistence,pg_get_userbyid(relowner))
             ORDER BY nspname,relname),'[]') FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
             WHERE nspname NOT LIKE 'pg_%' AND nspname<>'information_schema';"""
    def observed(sql):
        p = subprocess.run([*pg,"-XqAt","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose"],
                           text=True,input="BEGIN;"+sql.rstrip().rstrip(";")+";"+state+"ROLLBACK;",capture_output=True)
        if p.returncode:
            code = re.search(r"ERROR:  ([0-9A-Z]{5}):",p.stderr)
            assert code,(sql,p.stderr)
            return code.group(1),None
        return "00000",p.stdout
    for source in (originals,generated):
        rows = [r for r in source if r.get("grammar_family")=="CreateSchemaStmt"]
        assert len(rows)==50
        rejected = 0
        for r in rows:
            sql=r["sql"]
            if source is originals:
                assert sql==r["raw_sql"]
            if source is generated and " . *" in sql:
                assert invoke(["--postgres"],stdin=sql).returncode == 1 and observed(sql)[0]=="42601",r["id"]
                rejected += 1
                continue
            text=canonical(sql)
            assert canonical(text)==text,r["id"]
            assert observed(text)==observed(sql),(r["id"],sql,text)
        print(f"Checked {len(rows)-rejected} CREATE SCHEMA source/canonical catalog or SQLSTATE pairs "
              f"and {rejected} native grammar rejections among {len(rows)} inputs.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as psql, tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "schema.json"
        assert int(native(psql, "SHOW server_version_num")) // 10000 == 16
        native(psql, """CREATE ROLE creator; CREATE ROLE new_owner; CREATE ROLE denied; CREATE ROLE "join";
            GRANT CREATE ON DATABASE postgres TO creator;
            GRANT new_owner, "join" TO creator WITH SET TRUE;
            CREATE SCHEMA occupied AUTHORIZATION new_owner""")
        cases = [
            ("creator", "CREATE SCHEMA Example", True, None),
            ("creator", "CREATE SCHEMA unnamed AUTHORIZATION CURRENT_USER", True, None),
            ("creator", "CREATE SCHEMA AUTHORIZATION CURRENT_ROLE", True, None),
            ("creator", "CREATE SCHEMA IF NOT EXISTS AUTHORIZATION new_owner", True, None),
            ("creator", "CREATE SCHEMA U&\"S!0061me\" UESCAPE '!' AUTHORIZATION JOIN", True, None),
            ("creator", "CREATE SCHEMA \"PG_xyz\"", True, None),
            ("creator", "CREATE SCHEMA " + "x"*62 + "é", True, None),
            ("creator", "CREATE SCHEMA IF NOT EXISTS occupied AUTHORIZATION CURRENT_ROLE", False, None),
            (None, "CREATE SCHEMA AUTHORIZATION SESSION_USER", True, None),
            ("creator", "CREATE SCHEMA AUTHORIZATION SESSION_USER", None, "42501"),
            ("creator", "CREATE SCHEMA occupied", None, "42P06"),
            ("creator", "CREATE SCHEMA AUTHORIZATION PUBLIC", None, "42704"),
            ("creator", "CREATE SCHEMA IF NOT EXISTS occupied AUTHORIZATION absent_role", None, "42704"),
            ("creator", "CREATE SCHEMA IF NOT EXISTS occupied AUTHORIZATION denied", None, "42501"),
            ("denied", "CREATE SCHEMA IF NOT EXISTS occupied", None, "42501"),
            ("creator", "CREATE SCHEMA pg_x", None, "42939"),
            ("creator", "CREATE SCHEMA IF NOT EXISTS pg_catalog", None, "42939"),
        ]
        for role, sql, created, sqlstate in cases:
            prefix = f"SET ROLE {role}; " if role else ""
            actual = json.loads(native(psql, prefix + STATE))
            path.write_text(json.dumps({"tables": [], "schemaState": actual}))
            for spelling in (sql, canonical(sql)):
                if sqlstate:
                    cert(spelling, path, status="invalid")
                    cert(spelling, path, tier="checked", status="rejected")
                    native(psql, prefix + spelling, sqlstate)
                else:
                    proof = cert(spelling, path)
                    checked = cert(spelling, path, tier="checked", status="checked")
                    after = json.loads(native(psql, "BEGIN; " + prefix + spelling + "; " + NAMESPACES + "; ROLLBACK"))
                    for report in (proof, checked):
                        if report["schemaCreated"] != created or sorted(report["outputNamespaces"], key=lambda e: e["name"]) != after:
                            raise AssertionError((spelling, report, after))
        path.write_text('{"tables":[]}')
        from check_schema_creation_effects_cli import PROFILE as CONDITIONAL, effect
        effect(cert("CREATE SCHEMA x", path, profile=CONDITIONAL), "x", "IMPLICIT_CURRENT_USER", False)
        path.write_text('{"tables":[{"name":"t","columns":[]}]}')
        cert("CREATE SCHEMA x", path, status="unsupported")
        path.write_text('{"tables":[],"schemaState":{"databaseCreate":"yes"}}')
        cert("CREATE SCHEMA x", path, status="invalid")
        native(psql, 'CREATE SCHEMA AUTHORIZATION "none"', "42939")
        registry(psql)
    print("Passed CREATE SCHEMA namespace and authorization checks, "
          f"{len(cases)} original/canonical native namespace or SQLSTATE pairs, missing and malformed role inventories.")


if __name__ == "__main__":
    main()
