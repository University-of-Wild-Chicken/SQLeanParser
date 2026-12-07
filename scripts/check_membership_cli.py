#!/usr/bin/env python3
"""Compare PG16 membership certificates with committed pg_auth_members and effective session privileges."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import STATE, canonical, native
from check_postgresql_cli import ROOT, connection
from check_role_ddl_cli import FLAG_SQL

# The only direct ACL assigned to a fixture role is database CREATE on m_target.
FREE = "(SELECT array_agg(rolname::text ORDER BY rolname) FROM pg_roles WHERE left(rolname,2)='m_' AND rolname!='m_target')"
ACL = """(SELECT (aclexplode(coalesce(datacl,acldefault('d',datdba)))).* FROM pg_database WHERE datname=current_database()) acl"""
GRAPH = f"""SELECT json_build_object('objectClear',{FREE},'databaseOwner',(SELECT pg_get_userbyid(datdba)
    FROM pg_database WHERE datname=current_database()),'databaseCreateGrantees',(SELECT coalesce(json_agg(pg_get_userbyid(grantee)),'[]') FROM {ACL}
    WHERE privilege_type='CREATE' AND grantee<>0),'publicDatabaseCreate',exists(SELECT FROM {ACL}
    WHERE privilege_type='CREATE' AND grantee=0),'edges',(SELECT coalesce(json_agg(json_build_object(
    'role',pg_get_userbyid(roleid),'member',pg_get_userbyid(member),'grantor',pg_get_userbyid(grantor),
    'admin',admin_option,'inherit',inherit_option,'set',set_option)),'[]') FROM pg_auth_members))"""
ROWS = f"""SELECT json_build_object('bootstrap',pg_get_userbyid(10),'memberships',({GRAPH}),'entries',(
    SELECT json_agg(json_build_object('name',rolname,'flags',{FLAG_SQL},'admin',pg_has_role(current_user,r.oid,'USAGE WITH ADMIN OPTION'),
      'dropClear',r.rolname::text=ANY({FREE}::text[]) AND NOT EXISTS(SELECT FROM pg_auth_members am WHERE r.oid IN (am.roleid,am.member,am.grantor)),
      'passwordFree',true) ORDER BY rolname) FROM pg_roles r WHERE r.oid=10 OR left(r.rolname,2)='m_' OR r.rolname IN ('select','references','create','alter system')))"""
SNAP = f"SELECT json_build_object('tables','[]'::json,'schemaState',({STATE}),'roleCatalog',({ROWS}))"

CASES = [
 (None, "ALTER GROUP m_target ADD USER m_member, m_noinherit", "valid", None),
 (None, "ALTER GROUP m_target ADD USER m_member, m_member", "valid", None),
 (None, "ALTER GROUP m_target DROP USER m_admin, m_leaf", "valid", None),
 ("m_admin", "ALTER GROUP m_target ADD USER m_member, m_noinherit", "valid", None),
 ("m_admin", "ALTER GROUP m_target DROP USER m_member, m_noinherit", "valid", None),
 ("m_member", "ALTER GROUP m_target ADD USER m_leaf", "invalid", "42501"),
 (None, "ALTER GROUP m_target ADD USER m_leaf, m_target", "invalid", "0LP01"),
 (None, "ALTER GROUP missing_role ADD USER m_leaf", "invalid", "42704"),
 (None, "ALTER GROUP m_target ADD USER missing_role", "invalid", "42704"),
 (None, "ALTER GROUP m_chain DROP USER m_admin, m_member", "invalid", "2BP01"),

 (None, "GRANT m_target, m_other TO m_member, m_noinherit WITH ADMIN TRUE, INHERIT FALSE, SET TRUE", "valid", None),
 (None, "GRANT m_target, m_target TO m_member, m_member", "valid", None),
 (None, "REVOKE m_pure, m_target FROM m_admin, m_noinherit", "valid", None),
 (None, "REVOKE ADMIN OPTION FOR m_chain, m_target FROM m_admin, m_member CASCADE", "valid", None),
 (None, "REVOKE SET OPTION FOR m_target FROM m_admin, m_member RESTRICT", "valid", None),
 ("m_admin", "GRANT m_target, m_chain TO m_member, m_leaf", "valid", None),
 (None, "GRANT m_target, m_other TO m_member, m_other", "invalid", "0LP01"),
 (None, "GRANT m_target(x), m_other TO m_member", "invalid", "0LP01"),
 (None, "GRANT m_target(x), m_other TO missing_role", "invalid", "42704"),
 (None, "GRANT m_target(x) TO m_member WITH bogus OPTION", "invalid", "42601"),
 (None, "REVOKE bogus OPTION FOR missing_role FROM m_member", "invalid", "42601"),
 (None, "GRANT SELECT, REFERENCES, CREATE, ALTER SYSTEM TO m_noinherit", "valid", None),
 (None, "GRANT m_target TO m_member", "valid", None),
 (None, "GRANT m_target TO m_noinherit", "valid", None),
 (None, "GRANT m_target TO m_member WITH ADMIN OPTION, INHERIT FALSE, SET FALSE", "valid", None),
 (None, "GRANT m_target TO m_admin WITH INHERIT TRUE, SET TRUE", "valid", None),
 (None, "GRANT m_target TO m_admin WITH SET FALSE, SET TRUE", "valid", None),
 (None, "GRANT m_target TO m_member GRANTED BY m_admin", "valid", None),
 (None, "GRANT m_target TO m_member GRANTED BY m_member", "invalid", "42501"),
 ("m_admin", "GRANT m_target TO m_pure", "valid", None),
 ("m_admin", "GRANT m_target TO m_member WITH ADMIN TRUE", "valid", None),
 ("m_admin", "GRANT m_target TO m_member GRANTED BY m_delegate", "invalid", "42501"),
 ("m_member", "GRANT m_target TO m_leaf", "invalid", "42501"),
 (None, "GRANT m_target TO m_target", "invalid", "0LP01"),
 (None, "GRANT m_admin TO m_chain", "invalid", "0LP01"),
 (None, "GRANT missing_account TO m_leaf", "invalid", "42704"),
 (None, "GRANT m_target TO absent_member", "invalid", "42704"),
 (None, "REVOKE INHERIT OPTION FOR m_pure FROM m_admin", "valid", None),
 (None, "REVOKE SET OPTION FOR m_pure FROM m_admin", "valid", None),
 (None, "REVOKE ADMIN OPTION FOR m_target FROM m_admin", "valid", None),
 (None, "REVOKE m_target FROM m_leaf", "valid", None),
 (None, "REVOKE m_target FROM m_leaf GRANTED BY m_delegate", "valid", None),
 (None, "REVOKE m_pure FROM m_admin RESTRICT", "valid", None),
 (None, "REVOKE m_chain FROM m_admin RESTRICT", "invalid", "2BP01"),
 (None, "REVOKE ADMIN OPTION FOR m_chain FROM m_admin CASCADE", "valid", None),
 (None, "REVOKE m_chain FROM m_admin CASCADE", "valid", None),
 ("m_admin","REVOKE SET OPTION FOR m_chain FROM m_delegate","valid",None),
 ("m_delegate","REVOKE m_chain FROM m_leaf","valid",None),
]

def setup(psql):
    native(psql, 'CREATE ROLE "select"; CREATE ROLE "references"; CREATE ROLE "create"; CREATE ROLE "alter system";'
        "CREATE ROLE m_target; CREATE ROLE m_member; CREATE ROLE m_noinherit NOINHERIT; "
        "CREATE ROLE m_admin; CREATE ROLE m_other; CREATE ROLE m_chain; CREATE ROLE m_delegate; CREATE ROLE m_leaf; "
        "CREATE ROLE m_pure; GRANT CREATE ON DATABASE postgres TO m_target; "
        "GRANT m_target TO m_admin WITH ADMIN TRUE, INHERIT FALSE, SET FALSE; "
        "GRANT m_pure TO m_admin; GRANT m_chain TO m_admin WITH ADMIN OPTION; "
        "SET ROLE m_admin; GRANT m_chain TO m_delegate WITH ADMIN OPTION; "
        "RESET ROLE; SET ROLE m_delegate; GRANT m_chain TO m_leaf; RESET ROLE; GRANT m_chain TO m_leaf;")

def normalized(s):
    s = json.loads(json.dumps(s))
    for field in ["roles","settableRoles"]:
        s['schemaState'][field].sort()
    s['schemaState']['namespaces'].sort(key=lambda x:x['name'])
    c=s['roleCatalog']
    c['entries'].sort(key=lambda x:x['name'])
    c['memberships']['edges'].sort(key=lambda e:(e['role'],e['member'],e['grantor']))
    return s

def verify(psql, path, role, query, status, state):
    prefix = f"SET ROLE {role};" if role else ""
    before = json.loads(native(psql,prefix+SNAP))
    path.write_text(json.dumps(before))
    for sql in (query,canonical(query)):
        checked = invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
        rep = json.loads(checked.stdout)
        assert (rep["status"],checked.returncode,rep["profile"]) == (status,EXIT_CODES[status],"sqlean-pg16-role-ddl-v0.1"), (sql,rep)
        if state:
            native(psql,"BEGIN;"+prefix+sql,state)
        else:
            after=json.loads(native(psql,"BEGIN;"+prefix+sql+";"+SNAP+";ROLLBACK"))
            if status=="valid":
                assert normalized(rep['outputCatalog'])==normalized(after), (sql,rep,after)
                assert rep['catalogUnchanged']==(normalized(before)==normalized(after)), sql

def source_coverage():
    upstream = (json.loads(line) for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines())
    generated = json.loads((ROOT / "fixtures/postgresql_grammar/synthetic.json").read_text())
    for cohort, count in [(upstream,78),(generated,100)]:
        cases = [r for r in cohort if r["grammar_family"] in {"GrantRoleStmt","RevokeRoleStmt"}]
        assert len(cases) == count, len(cases)
        for row in cases:
            text = canonical(row["sql"])
            assert canonical(text) == text, row["id"]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    source_coverage()
    with connection(args) as psql, TemporaryDirectory() as directory:
        version=int(native(psql,"SHOW server_version_num"))
        assert 160000<=version<170000,version
        setup(psql)
        for row in CASES:
            verify(psql,Path(directory)/"schema.json",*row)
    print(f"PASS: {len(CASES)} role membership cases, {2*len(CASES)} source/canonical graph, permission or SQLSTATE comparisons on PostgreSQL {version}")

if __name__=="__main__":
    main()
