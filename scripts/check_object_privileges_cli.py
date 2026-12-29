#!/usr/bin/env python3
"""Compare owner-issued object and column ACL transitions with stock PostgreSQL 16."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-object-privileges-v0.1"
SETUP = """CREATE ROLE aclreader; CREATE ROLE aclwriter; CREATE SCHEMA perms; CREATE SCHEMA empty_acl;
CREATE TABLE perms.t (id int, val text); CREATE TABLE perms.u (id int, val text);
CREATE SEQUENCE perms.s; CREATE DOMAIN perms.positive AS int CHECK (VALUE > 0);
CREATE TYPE perms.mood AS ENUM ('fine'); CREATE FOREIGN DATA WRAPPER demo_fdw;
CREATE SERVER demo_server FOREIGN DATA WRAPPER demo_fdw"""

# Each row describes one managed object and directly reads its native ACL, owner and columns.
REGISTRY = """
SELECT CASE relkind WHEN 'S' THEN 'sequence' ELSE 'table' END AS kind,relname AS name,
  'perms'::text AS schema,relowner AS owner,coalesce(relacl,acldefault(CASE relkind WHEN 'S' THEN 's' ELSE 'r' END::"char",relowner)) AS acl,
  ARRAY(SELECT attname::text FROM pg_attribute WHERE attrelid=c.oid AND attnum>0 AND NOT attisdropped ORDER BY attnum)
  AS columns FROM pg_class c WHERE relnamespace='perms'::regnamespace AND relkind IN ('r','S')
UNION ALL SELECT CASE typtype WHEN 'd' THEN 'domain' ELSE 'typeName' END,typname,'perms',typowner,
  coalesce(typacl,acldefault('T',typowner)),'{}' FROM pg_type WHERE typnamespace='perms'::regnamespace AND typtype IN ('e','d')
"""
SIMPLE_CATALOGS = [
    ("database", "pg_database", "datname", "postgres", "datdba", "datacl", "d"),
    ("schema", "pg_namespace", "nspname", "perms", "nspowner", "nspacl", "n"),
    ("language", "pg_language", "lanname", "sql", "lanowner", "lanacl", "l"),
    ("tablespace", "pg_tablespace", "spcname", "pg_default", "spcowner", "spcacl", "t"),
    ("foreignWrapper", "pg_foreign_data_wrapper", "fdwname", "demo_fdw", "fdwowner", "fdwacl", "F"),
    ("foreignServer", "pg_foreign_server", "srvname", "demo_server", "srvowner", "srvacl", "S"),
]
for kind, relation, field, name, owner, acl, tag in SIMPLE_CATALOGS:
    REGISTRY += f""" UNION ALL SELECT '{kind}',{field},NULL,{owner},coalesce({acl},acldefault('{tag}',{owner})),'{{}}'
        FROM {relation} WHERE {field}='{name}'"""

CASES = [
    ("GRANT SELECT (id), UPDATE(val) ON perms.t TO aclreader WITH GRANT OPTION", "valid", None),
    ("GRANT ALL PRIVILEGES (id,val) ON TABLE perms.t TO aclwriter", "valid", None),
    ("GRANT SELECT ON TABLE perms.t TO aclreader WITH GRANT OPTION GRANTED BY CURRENT_USER", "valid", None),
    ("REVOKE GRANT OPTION FOR SELECT ON perms.t FROM aclreader RESTRICT", "valid", None),
    ("REVOKE UPDATE ON perms.t FROM aclreader CASCADE", "valid", None),
    ("GRANT SELECT, INSERT ON ALL TABLES IN SCHEMA perms TO GROUP aclreader, PUBLIC", "valid", None),
    ("REVOKE ALL PRIVILEGES ON TABLE perms.t, perms.u FROM PUBLIC, aclwriter", "valid", None),
    ("GRANT ALL ON SEQUENCE perms.s TO aclreader", "valid", None),
    ("REVOKE SELECT ON ALL SEQUENCES IN SCHEMA perms FROM aclreader", "valid", None),
    ("GRANT TEMP, CONNECT ON DATABASE postgres TO aclwriter", "valid", None),
    ("GRANT CREATE ON SCHEMA perms TO aclwriter", "valid", None),
    ("GRANT USAGE ON DOMAIN perms.positive TO aclreader", "valid", None),
    ("REVOKE ALL ON TYPE perms.mood FROM PUBLIC", "valid", None),
    ("GRANT USAGE ON LANGUAGE SQL TO aclreader", "valid", None),
    ("GRANT CREATE ON TABLESPACE pg_default TO aclwriter", "valid", None),
    ("GRANT ALL ON FOREIGN DATA WRAPPER demo_fdw TO aclwriter", "valid", None),
    ("GRANT USAGE ON FOREIGN SERVER demo_server TO aclreader", "valid", None),
    ("GRANT SELECT ON ALL TABLES IN SCHEMA empty_acl TO PUBLIC WITH GRANT OPTION", "valid", None),
    ("GRANT SELECT ON TABLE perms.t TO PUBLIC WITH GRANT OPTION", "invalid", "0LP01"),
    ("GRANT SELECT ON TABLE perms.t TO missing_reader", "invalid", "42704"),
    ("REVOKE SELECT ON perms.t FROM aclreader GRANTED BY aclwriter", "invalid", "0A000"),
    ("GRANT SELECT ON TABLE perms.s TO aclreader", "valid", None),
    ("GRANT ALL ON TABLE perms.s TO aclwriter", "valid", None),
    ("REVOKE ALL ON TYPE perms.positive FROM aclreader", "valid", None),
    ("GRANT SELECT ON perms.t TO CURRENT_USER", "valid", None),
    ("GRANT CREATE ON ALL TABLES IN SCHEMA empty_acl TO aclreader", "invalid", "0LP01"),
]


def projection(registry):
    return f"""WITH objects AS ({registry}),
      ids AS (SELECT *,json_build_object('kind',kind,'name',name,'schema',schema) id FROM objects),
      acls AS (SELECT id,NULL::text AS col,acl FROM ids UNION ALL
      SELECT id,attname,attacl FROM ids JOIN pg_attribute ON attrelid=to_regclass(format('%I.%I',schema,name))
      WHERE kind='table' AND attacl IS NOT NULL)
      SELECT json_build_object('objects',(SELECT json_agg(json_build_object('id',id,
          'owner',pg_get_userbyid(owner),'columns',CASE WHEN kind='table' THEN columns ELSE ARRAY[]::text[] END)) FROM ids),
        'acl',(SELECT json_agg(json_build_object('object',id,'column',col,'privilege',lower(privilege_type),
          'grantee',CASE WHEN grantee<>0 THEN pg_get_userbyid(grantee) END,'grantor',pg_get_userbyid(grantor),'grantable',is_grantable))
          FROM acls CROSS JOIN LATERAL aclexplode(acl)))""".replace(
        "to_regclass(format('%I.%I',schema,name))", "to_regclass(format('%I.%I',coalesce(schema,'perms'),name))")


def snapshot(psql):
    rows = json.loads(native(psql, projection(REGISTRY)))
    return {**rows, "database": "postgres", "currentUser": "sqlean_test", "sessionUser": "sqlean_test",
            "roles": ["sqlean_test", "aclreader", "aclwriter"], "namespaces": ["pg_catalog","public","perms","empty_acl"],
            "searchPath": ["pg_catalog","public"], "usableSchemas": ["pg_catalog","public","perms","empty_acl"]}


def sorted_state(state):
    return {**state, **{k: sorted(state[k], key=lambda x: json.dumps(x, sort_keys=True)) for k in ("objects", "acl")}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    for render in (False, True):
        with connection(args) as psql, TemporaryDirectory() as tmp:
            native(psql, SETUP)
            path = Path(tmp) / "acl.json"
            for sql, status, error in CASES:
                before = snapshot(psql)
                path.write_text(json.dumps({"tables": [], "privilegeState": before}))
                text = canonical(sql) if render else sql
                if canonical(text) != canonical(sql):
                    raise AssertionError((sql, "canonical round trip"))
                result = invoke(["--assurance", "contract", "--schema", str(path)], stdin=text)
                report = json.loads(result.stdout)
                if (result.returncode, report["status"], report["profile"]) != (EXIT_CODES[status], status, PROFILE):
                    raise AssertionError((text, status, report))
                native(psql, text, error)
                if status == "valid":
                    actual = sorted_state(snapshot(psql))
                    predicted = sorted_state(report["outputPrivilegeState"])
                    if predicted != actual:
                        raise AssertionError((text, predicted, actual))
    print(f"PASS: {len(CASES)} object privilege commands, {2*len(CASES)} PostgreSQL comparisons with expanded object and column ACLs")


if __name__ == "__main__":
    main()
