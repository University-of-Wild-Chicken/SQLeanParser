#!/usr/bin/env python3
"""Compare DROP OWNED and REASSIGN OWNED successor ownership and ACLs with PostgreSQL 16."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_object_privileges_cli import sorted_state
from check_postgresql_cli import ROOT, connection
from check_procedure_call_cli import canonical, native

PROFILE = "sqlean-pg16-bulk-ownership-v0.1"
ROLES = ["sqlean_test", "old_owner", "recipient", "tenant", "manager", "set_only", "pg_read_all_data", "cascade", "restrict"]
SETUP = """
CREATE ROLE cascade; CREATE ROLE restrict; CREATE ROLE old_owner; CREATE ROLE recipient; CREATE ROLE tenant; CREATE ROLE manager; CREATE ROLE set_only;
GRANT old_owner,recipient TO manager WITH INHERIT TRUE, SET FALSE;
GRANT old_owner,recipient TO set_only WITH INHERIT FALSE, SET TRUE;
CREATE SCHEMA ownedspace AUTHORIZATION old_owner; CREATE SCHEMA fixed;
CREATE TABLE ownedspace.transferred(i int);
ALTER TABLE ownedspace.transferred OWNER TO old_owner;
GRANT SELECT ON ownedspace.transferred TO recipient WITH GRANT OPTION;
GRANT SELECT (i) ON ownedspace.transferred TO recipient;
CREATE TABLE ownedspace.dependent(i int); ALTER TABLE ownedspace.dependent OWNER TO tenant;
CREATE TABLE fixed.kept(i int);
GRANT SELECT ON fixed.kept TO old_owner;
GRANT UPDATE (i) ON fixed.kept TO old_owner;
CREATE TABLE fixed.lone(i int); ALTER TABLE fixed.lone OWNER TO recipient;
"""
OBSERVE = """
WITH objs(kind,name,ns,owner,acl,columns,tableoid_) AS (
  SELECT 'schema', nspname, NULL::name, nspowner, coalesce(nspacl,acldefault('n',nspowner)),
         ARRAY[]::text[], NULL::oid FROM pg_namespace WHERE nspname IN ('ownedspace','fixed')
  UNION ALL SELECT 'table', relname, nspname, relowner, coalesce(relacl,acldefault('r',relowner)),
    ARRAY(SELECT attname::text FROM pg_attribute WHERE attrelid=t.oid AND attnum>0 AND NOT attisdropped ORDER BY attnum),
    t.oid FROM pg_class t JOIN pg_namespace n ON t.relnamespace=n.oid
    WHERE nspname IN ('ownedspace','fixed') AND relkind='r'
  UNION ALL SELECT 'database', datname, NULL, datdba, coalesce(datacl,acldefault('d',datdba)), ARRAY[]::text[], NULL
    FROM pg_database WHERE datname='owned_database'
  UNION ALL SELECT 'tablespace', spcname, NULL, spcowner, coalesce(spcacl,acldefault('t',spcowner)), ARRAY[]::text[], NULL
    FROM pg_tablespace WHERE spcname='owned_tablespace'),
ids AS (SELECT *, json_build_object('kind',kind,'name',name,'schema',ns) id FROM objs),
acls AS (SELECT id, NULL::name col, acl FROM ids UNION ALL
  SELECT id,attname,attacl FROM ids JOIN pg_attribute ON attrelid=tableoid_ WHERE attacl IS NOT NULL)
SELECT json_build_object(
  'objects',(SELECT coalesce(json_agg(json_build_object('id',id,'owner',pg_get_userbyid(owner),'columns',columns)), '[]') FROM ids),
  'acl',(SELECT coalesce(json_agg(json_build_object('object',id,'column',col,'privilege',lower(privilege_type),
              'grantee',CASE WHEN grantee<>0 THEN pg_get_userbyid(grantee) END,
              'grantor',pg_get_userbyid(grantor),'grantable',is_grantable)), '[]')
         FROM acls CROSS JOIN LATERAL aclexplode(acl)))
"""


def sample(pg, actor, cmd=""):
    # RESET ROLE restores visibility for catalog observation after the operation.
    return json.loads(native(pg, f"BEGIN; SET ROLE {actor}; {cmd}; RESET ROLE; {OBSERVE}; ROLLBACK;"))


def state(pg, actor):
    inventory = sample(pg, actor)
    role_list = ",".join("'" + n + "'" for n in ROLES)
    inherited = native(pg, f"SELECT rolname FROM pg_roles WHERE rolname IN ({role_list}) "
                           f"AND pg_has_role('{actor}',oid,'USAGE') ORDER BY rolname").splitlines()
    return {**inventory, "database": "postgres", "sessionUser": "sqlean_test", "currentUser": actor,
            "roles": ROLES, "superuser": actor == "sqlean_test", "inherited": inherited,
            "pinned": ["sqlean_test", "pg_read_all_data"], "clearRoles": ["old_owner", "recipient", "tenant", "cascade", "restrict"]}


CASES = [
    ("sqlean_test", "REASSIGN OWNED BY old_owner TO recipient", "valid", None, None),
    ("sqlean_test", "REASSIGN OWNED BY old_owner, old_owner TO CURRENT_ROLE", "valid", None, None),
    ("sqlean_test", "DROP OWNED BY old_owner CASCADE", "valid", None, None),
    ("sqlean_test", "DROP OWNED BY old_owner, tenant RESTRICT", "valid", None, None),
    ("sqlean_test", "DROP OWNED BY old_owner RESTRICT", "invalid", "postgresql.2BP01", "2BP01"),
    ("manager", "REASSIGN OWNED BY recipient TO CURRENT_USER", "valid", None, None),
    ("manager", "REASSIGN OWNED BY old_owner TO recipient", "unsupported", "ownership.class_authority", "42501"),
    ("manager", "DROP OWNED BY old_owner CASCADE", "unsupported", "ownership.acl_authority", None),
    ("set_only", "DROP OWNED BY old_owner", "invalid", "postgresql.42501", "42501"),
    ("manager", "REASSIGN OWNED BY recipient TO tenant", "invalid", "postgresql.42501", "42501"),
    ("sqlean_test", "DROP OWNED BY SESSION_USER", "invalid", "postgresql.2BP01", "2BP01"),
    ("sqlean_test", "REASSIGN OWNED BY pg_read_all_data TO tenant", "invalid", "postgresql.2BP01", "2BP01"),
    ("sqlean_test", "DROP OWNED BY cascade", "valid", None, None),
    ("sqlean_test", "DROP OWNED BY restrict, cascade RESTRICT", "valid", None, None),
    ("sqlean_test", "DROP OWNED BY restrict, cascade", "valid", None, None),
    ("sqlean_test", "DROP OWNED BY PUBLIC", "invalid", "postgresql.42704", "42704"),
    ("sqlean_test", "REASSIGN OWNED BY tenant TO PUBLIC", "invalid", "postgresql.42704", "42704"),
    ("sqlean_test", 'DROP OWNED BY "Missing"', "invalid", "postgresql.42704", "42704"),
]


def check_cli(path, sql, expected, reason=None, tier="contract"):
    r = invoke(["--assurance", tier, "--schema", str(path)], stdin=sql)
    doc = json.loads(r.stdout)
    assert (r.returncode, doc["status"], doc["profile"]) == (EXIT_CODES[expected], expected, PROFILE), (sql, doc)
    if reason:
        assert doc["diagnostic"]["code"] == reason, (sql, doc)
    if expected in ("valid", "checked"):
        assert doc["outputColumns"] == [] and doc["outputCollations"] == [], (sql, doc)
    return doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as directory, connection(args) as pg:
        assert int(native(pg, "SHOW server_version_num")) // 10000 == 16
        native(pg, SETUP)
        native(pg, "CREATE DATABASE owned_database OWNER old_owner")
        folder = Path(directory) / "space"
        folder.mkdir()
        native(pg, f"CREATE TABLESPACE owned_tablespace OWNER old_owner LOCATION '{folder}'")
        path = Path(directory) / "schema.json"
        for actor, sql, status, code, native_state in CASES:
            snapshot = state(pg, actor)
            path.write_text(json.dumps({"tables": [], "ownershipState": snapshot}))
            rewritten = canonical(sql)
            assert canonical(rewritten) == rewritten, sql
            for text in [sql, rewritten]:
                doc = check_cli(path, text, status, code)
                if native_state:
                    native(pg, f"BEGIN; SET ROLE {actor}; {text}", native_state)
                else:
                    after = sample(pg, actor, text)
                    if status == "valid":
                        projected = {k: doc["outputOwnershipState"][k] for k in ("objects", "acl")}
                        assert sorted_state(projected) == sorted_state(after), (text, projected, after)
                    else:
                        # Non-owner DROP may warn and preserve grants on a surviving object.
                        assert any(e["grantee"] == "old_owner" and e["object"]["name"] == "kept" for e in after["acl"])
        snapshot = state(pg, "sqlean_test")
        path.write_text(json.dumps({"tables": [], "ownershipState": snapshot}))
        check_cli(path, CASES[0][1], "checked", tier="checked")
        check_cli(path, CASES[4][1], "rejected", "postgresql.2BP01", tier="checked")
        opaque = deepcopy(snapshot)
        opaque["clearRoles"].remove("old_owner")
        path.write_text(json.dumps({"tables": [], "ownershipState": opaque}))
        check_cli(path, CASES[2][1], "unsupported", "ownership.dependencies")
        path.write_text('{"tables":[]}')
        closed = check_cli(path, CASES[2][1], "invalid", "postgresql.42704")
        assert "old_owner" not in closed["privilegeLookup"]["roles"] and closed["externalConditions"]
        path.write_text('{"tables":[],"unrelated":[]}')
        check_cli(path, CASES[2][1], "unsupported", "ownership.state")
        for sql in [CASES[0][1], CASES[2][1]]:
            sqlite = invoke(["--render-assurance", "sqlite"], stdin=sql)
            assert sqlite.returncode and json.loads(sqlite.stdout)["status"] != "rendered", sql
        rows = [json.loads(l) for l in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
        for family in ["DropOwnedStmt", "ReassignOwnedStmt"]:
            upstream = [r["raw_sql"] for r in rows if r["grammar_family"] == family]
            assert upstream
            for sql in upstream:
                assert canonical(canonical(sql)) == canonical(sql), sql
    print(f"Passed {len(CASES)} original/canonical ownership pairs, SQLSTATEs and successor catalogs.")


if __name__ == "__main__":
    main()
