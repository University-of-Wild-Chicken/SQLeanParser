#!/usr/bin/env python3
"""Compare sequence certificates with PG16 catalog, dependency and physical tuple successors."""
import argparse
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import STATE, canonical, native
from check_membership_cli import GRAPH, FREE
from check_postgresql_cli import connection
from check_role_ddl_cli import FLAG_SQL

PROFILE = "sqlean-pg16-sequence-ddl-v0.1"
SCHEMAS = "('seq','otherseq')"
CLOSED = ["counter", "down", "fresh", "anchor", "outside", "stranger", "enum_name", "bad", "missing", "leaf", "acl_bound"]
OWNER = "m_owner"
CASES = [
    (OWNER, "CREATE SEQUENCE counter AS SMALLINT INCREMENT 2 START 3 CACHE 5 CYCLE OWNED BY anchor.id", "valid", None),
    ("m_child", "ALTER SEQUENCE counter START WITH 8", "valid", None),
    (OWNER, "ALTER SEQUENCE counter MAXVALUE 4", "invalid", "22023"),
    (OWNER, "ALTER SEQUENCE counter MAXVALUE 9 START 8", "invalid", "22023"),
    (OWNER, "ALTER SEQUENCE counter MAXVALUE 9 START 8 RESTART", "valid", None),
    (OWNER, "ALTER SEQUENCE seq.counter RESTART WITH 5 NO CYCLE CACHE 1", "valid", None),
    (OWNER, "ALTER SEQUENCE counter NO MAXVALUE", "valid", None),
    (OWNER, "ALTER SEQUENCE counter AS INTEGER INCREMENT BY -1", "valid", None),
    (OWNER, "ALTER SEQUENCE counter OWNED BY NONE", "valid", None),
    (OWNER, "ALTER SEQUENCE counter OWNED BY seq.anchor.id", "valid", None),
    (OWNER, "ALTER SEQUENCE counter OWNED BY otherseq.outside.id", "invalid", "55000"),
    (OWNER, "ALTER SEQUENCE counter OWNED BY seq.stranger.id", "invalid", "55000"),
    (OWNER, "ALTER SEQUENCE counter OWNED BY anchor.absent", "invalid", "42703"),
    ("m_plain", "ALTER SEQUENCE seq.counter RESTART", "invalid", "42501"),
    ("m_plain", "CREATE SEQUENCE IF NOT EXISTS seq.counter INCREMENT 0", "invalid", "42501"),
    (OWNER, "CREATE SEQUENCE IF NOT EXISTS seq.anchor INCREMENT 0", "valid", None),
    (OWNER, "CREATE SEQUENCE IF NOT EXISTS leaf CACHE 0", "valid", None),
    (OWNER, "ALTER SEQUENCE IF EXISTS seq.anchor RESTART", "invalid", "42809"),
    (OWNER, "ALTER SEQUENCE IF EXISTS seq.missing CACHE 0", "valid", None),
    (OWNER, "ALTER SEQUENCE missing RESTART", "invalid", "42P01"),
    (OWNER, "CREATE SEQUENCE seq.counter", "invalid", "42P07"),
    (OWNER, "CREATE SEQUENCE enum_name", "invalid", "42710"),
    (OWNER, "CREATE SEQUENCE down AS BIGINT INCREMENT -2", "valid", None),
    (OWNER, "ALTER SEQUENCE down AS SMALLINT NO MINVALUE", "valid", None),
    (OWNER, "ALTER SEQUENCE down INCREMENT 1 NO MAXVALUE RESTART WITH 15", "valid", None),
    (OWNER, "ALTER SEQUENCE down AS INTEGER INCREMENT -4", "valid", None),
    (OWNER, "ALTER SEQUENCE down AS SMALLINT MAXVALUE 32768", "invalid", "22023"),
    (OWNER, "CREATE SEQUENCE bad CACHE 0", "invalid", "22023"),
    (OWNER, "CREATE SEQUENCE bad INCREMENT +0", "invalid", "22023"),
    (OWNER, "CREATE SEQUENCE bad AS SMALLINT MAXVALUE 2 MINVALUE 2", "invalid", "22023"),
    (OWNER, "CREATE SEQUENCE bad RESTART 0", "invalid", "22023"),
    (OWNER, "CREATE SEQUENCE bad AS INT INCREMENT -9223372036854775808", "valid", None),
    (OWNER, "CREATE SEQUENCE fresh CACHE 9223372036854775808", "invalid", "22003"),
    (OWNER, "CREATE SEQUENCE fresh START WITH 5 START 6", "invalid", "42601"),
    (OWNER, "CREATE SEQUENCE fresh AS INTEGER CACHE 9223372036854775807 RESTART WITH 12", "valid", None),
]

def snapshot(psql, actor):
    prefix = f"SET ROLE {actor};SET search_path TO seq,otherseq;"
    select = lambda sql: json.loads(native(psql, prefix + sql))
    catalog = {"tables": [], "schemaState":select(STATE), "roleCatalog":{
        "bootstrap":native(psql,"SELECT pg_get_userbyid(10)"),
        "memberships":select(GRAPH.replace(FREE,"ARRAY[]::text[]")),
        "entries":select(f"""SELECT json_agg(json_build_object('name',rolname,'flags',{FLAG_SQL},
            'admin',pg_has_role(current_user,oid,'USAGE WITH ADMIN OPTION'),'dropClear',false,'passwordFree',true) ORDER BY rolname)
            FROM pg_roles WHERE oid=10 OR left(rolname,2)='m_'""")}}
    names = ",".join("'" + n + "'" for n in CLOSED)
    types = select(f"""SELECT json_build_object('searchPath',current_schemas(true),'creationSchema',current_schema,
        'closedNamespaces',ARRAY['seq','otherseq'],'relations',(SELECT json_agg(json_build_object('schema',nspname,'name',relname)
        ORDER BY nspname,relname) FROM pg_class JOIN pg_namespace n ON n.oid=relnamespace WHERE relname IN ({names})),
        'enums',(SELECT json_agg(json_build_object('schema',nspname,'name',typname,'labels',ARRAY['one'])) FROM pg_type
        JOIN pg_namespace n ON n.oid=typnamespace WHERE nspname IN {SCHEMAS} AND typtype='e'),
        'otherTypes',(SELECT json_agg(json_build_object('schema',nspname,'name',typname) ORDER BY nspname,typname) FROM pg_type
        JOIN pg_namespace n ON n.oid=typnamespace WHERE nspname IN {SCHEMAS} AND typtype<>'e'))""")
    catalog["typeCatalog"] = types
    seq = {"actor":actor,"closedNames":CLOSED,"entries":[], "tables":[]}
    for field,priv in [("createSchemas","CREATE"),("usageSchemas","USAGE")]:
        seq[field]=select(f"SELECT coalesce(json_agg(nspname ORDER BY nspname),'[]') FROM pg_namespace WHERE has_schema_privilege(oid,'{priv}')")
    seq["defaultAclSchemas"]=select("""SELECT coalesce(json_agg(n.nspname ORDER BY n.nspname),'[]') FROM pg_namespace n
        WHERE NOT EXISTS (SELECT FROM pg_default_acl d WHERE d.defaclrole=current_user::regrole AND
        d.defaclobjtype='S' AND d.defaclnamespace IN (0,n.oid))""")
    tables=select(f"""SELECT json_agg(json_build_object('id',json_build_object('schema',nspname,'name',relname),
        'owner',pg_get_userbyid(relowner)) ORDER BY nspname,relname) FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
        WHERE nspname IN {SCHEMAS} AND relkind='r'""")
    seq["tables"]=tables
    catalog["tables"]=[dict(t["id"],columns=[{"name":"id","type":"int","nullable":True}]) for t in tables]
    entries=json.loads(native(psql,f"""SELECT coalesce(json_agg(json_build_object('id',json_build_object('schema',nspname,'name',relname),
        'owner',pg_get_userbyid(relowner),'params',json_build_object('type',seqtypid::regtype::text,'start',seqstart,'increment',seqincrement,
        'min',seqmin,'max',seqmax,'cycle',seqcycle,'cache',seqcache),'ownedBy',(SELECT json_build_object('id',json_build_object('schema',
        tn.nspname,'name',t.relname),'column',a.attname) FROM pg_depend d JOIN pg_class t ON t.oid=d.refobjid JOIN pg_namespace tn ON tn.oid=t.relnamespace
        JOIN pg_attribute a ON a.attrelid=t.oid AND a.attnum=d.refobjsubid WHERE d.classid='pg_class'::regclass AND d.objid=s.seqrelid AND
        d.refclassid='pg_class'::regclass AND d.deptype IN ('a','i')),'identity',false) ORDER BY nspname,relname),'[]')
        FROM pg_sequence s JOIN pg_class c ON c.oid=seqrelid JOIN pg_namespace n ON n.oid=relnamespace WHERE nspname IN {SCHEMAS}"""))
    for row in entries:
        q=row["id"]
        row["params"].update(json.loads(native(psql,f"""SELECT json_build_object('last',last_value,'called',is_called)
            FROM "{q['schema']}"."{q['name']}" """)))
    seq["entries"]=entries
    return catalog,seq

def normalize(catalog, seq):
    catalog["typeCatalog"]["relations"].sort(key=lambda r:(r["schema"],r["name"]))
    seq["entries"].sort(key=lambda r:(r["id"]["schema"],r["id"]["name"]))
    return catalog,seq

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    count=0
    for use_canonical in (False,True):
        with connection(args) as psql, tempfile.TemporaryDirectory() as directory:
            version=native(psql,"SHOW server_version_num")
            assert int(version)//10000==16
            native(psql,"""CREATE ROLE m_owner;CREATE ROLE m_child;CREATE ROLE m_plain;GRANT m_owner TO m_child;
                CREATE SCHEMA seq AUTHORIZATION m_owner;CREATE SCHEMA otherseq AUTHORIZATION m_owner;
                GRANT USAGE ON SCHEMA seq,otherseq TO m_plain;CREATE TABLE seq.stranger(id int);SET ROLE m_owner;
                CREATE TABLE seq.anchor(id int);CREATE INDEX leaf ON seq.anchor(id);CREATE TABLE otherseq.outside(id int);
                CREATE TYPE seq.enum_name AS ENUM('one')""")
            path=Path(directory)/"database.json"
            counters=Path(directory)/"sequences.json"
            for index,(actor,sql,status,state) in enumerate(CASES):
                if index==1:
                    assert native(psql,"SELECT nextval('seq.counter')")=="3"
                before,inventory=snapshot(psql,actor)
                path.write_text(json.dumps(before))
                counters.write_text(json.dumps(inventory))
                source=canonical(sql) if use_canonical else sql
                if index == 0:
                    index_catalog=dict(before,indexState={"indexes":[],"otherRelations":[]})
                    path.write_text(json.dumps(index_catalog))
                    sidecar=invoke(["--assurance","contract","--schema",str(path),"--sequence-state",str(counters)],stdin=source)
                    assert json.loads(sidecar.stdout)["diagnostic"]["code"]=="sequence.catalog_projection",sidecar.stdout
                    path.write_text(json.dumps(before))
                result=invoke(["--assurance","contract","--schema",str(path),"--sequence-state",str(counters)],stdin=source)
                report=json.loads(result.stdout)
                assert (report["status"],report["profile"],result.returncode)==(status,PROFILE,EXIT_CODES[status]),(source,report)
                native(psql,f"SET ROLE {actor};SET search_path TO seq,otherseq;"+source,state)
                after,observed=snapshot(psql,actor)
                expected=(report["outputCatalog"],report["outputSequenceState"]) if status=="valid" else (before,inventory)
                assert normalize(*expected)==normalize(after,observed),(source,expected,(after,observed))
                count+=1
            native(psql,"SET ROLE m_owner;ALTER DEFAULT PRIVILEGES IN SCHEMA seq GRANT SELECT ON SEQUENCES TO m_plain")
            catalog,inventory=snapshot(psql,OWNER)
            path.write_text(json.dumps(catalog))
            counters.write_text(json.dumps(inventory))
            grant_sql="CREATE SEQUENCE seq.acl_bound"
            source=canonical(grant_sql) if use_canonical else grant_sql
            result=invoke(["--assurance","contract","--schema",str(path),"--sequence-state",str(counters)],stdin=source)
            assert json.loads(result.stdout)["diagnostic"]["code"]=="sequence.default_acl",result.stdout
            native(psql,"SET ROLE m_owner;"+source)
            assert native(psql,"SELECT has_sequence_privilege('m_plain','seq.acl_bound','SELECT')")=="t"
    print(f"PASS: {len(CASES)} sequence forms, {count} original/canonical PostgreSQL {version} counter, catalog and SQLSTATE comparisons plus two default-ACL controls")

if __name__=="__main__":main()
