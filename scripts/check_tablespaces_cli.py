#!/usr/bin/env python3
"""Replay standalone tablespace DDL on private directories in a disposable PostgreSQL 16 cluster."""
import argparse
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import STATE, canonical, native
from check_database_ddl_cli import DATABASES, standalone
from check_membership_cli import GRAPH, FREE
from check_role_ddl_cli import FLAG_SQL
from check_role_settings_cli import SETTINGS
from check_postgresql_cli import connection

PROFILE="sqlean-pg16-tablespace-ddl-v0.1"
CANDIDATES="('ts_owner','ts_peer','ts_reader','ts_plain')"
CASES=[
 ("ts_plain","CREATE TABLESPACE denied LOCATION '{b}'","invalid","42501"),
 (None,"CREATE TABLESPACE pg_reserved LOCATION '{b}'","invalid","42939"),
 (None,"CREATE TABLESPACE missing_role OWNER ts_absent LOCATION '{b}'","invalid","42704"),
 (None,"CREATE TABLESPACE relative LOCATION 'relative/path'","invalid","42P17"),
 (None,"CREATE TABLESPACE spelling LOCATION '/tmp/a''b'","invalid","42602"),
 (None,"CREATE TABLESPACE ts_main OWNER ts_owner LOCATION '{a}' WITH (seq_page_cost=01.50)","valid",None),
 (None,"CREATE TABLESPACE ts_main LOCATION '{b}'","invalid","42710"),
 ("ts_plain","ALTER TABLESPACE ts_main SET (random_page_cost=4)","invalid","42501"),
 ("ts_owner","ALTER TABLESPACE ts_main SET (random_page_cost=3, effective_io_concurrency=1000)","valid",None),
 ("ts_owner","ALTER TABLESPACE ts_main SET (seq_page_cost='0002.7500',maintenance_io_concurrency=0)","valid",None),
 ("ts_owner","ALTER TABLESPACE ts_main RESET (unknown_option)","valid",None),
 ("ts_owner","ALTER TABLESPACE ts_main RESET (seq_page_cost,seq_page_cost)","valid",None),
 ("ts_owner","ALTER TABLESPACE ts_main RESET (random_page_cost=3)","invalid","42601"),
 ("ts_owner","ALTER TABLESPACE ts_main SET (random_page_cost=-1.5)","invalid","22023"),
 ("ts_owner","ALTER TABLESPACE ts_main SET (effective_io_concurrency=1001)","invalid","22023"),
 ("ts_owner","ALTER TABLESPACE ts_main SET (seq_page_cost=3,seq_page_cost=4)","invalid","22023"),
 ("ts_owner","ALTER TABLESPACE ts_main SET (unrecognized=2)","invalid","22023"),
 ("ts_plain","ALTER TABLESPACE ts_main OWNER TO ts_owner","valid",None),
 ("ts_owner","ALTER TABLESPACE ts_main OWNER TO ts_plain","invalid","42501"),
 ("ts_owner","ALTER TABLESPACE ts_main OWNER TO ts_peer","valid",None),
 (None,"CREATE TABLESPACE ts_extra LOCATION '{b}'","valid",None),
 ("ts_peer","ALTER TABLESPACE ts_main RENAME TO ts_extra","invalid","42710"),
 ("ts_peer","ALTER TABLESPACE ts_main RENAME TO pg_blocked","invalid","42939"),
 ("ts_peer","ALTER TABLESPACE ts_main RENAME TO ts_new","valid",None),
 ("ts_peer","DROP TABLESPACE ts_new","invalid","55000"),
 ("ts_peer","DROP TABLESPACE ts_new","valid",None),
 (None,"DROP TABLESPACE IF EXISTS ts_new","valid",None),
 (None,"DROP TABLESPACE ts_new","invalid","42704"),
 (None,"DROP TABLESPACE pg_default","invalid","42501"),
 (None,"ALTER TABLESPACE ts_extra SET (seq_page_cost=3)","valid",None),
 (None,"ALTER TABLESPACE ts_extra RESET (toast.seq_page_cost, ALL, AUTHORIZATION)","valid",None),
 (None,"ALTER TABLESPACE ts_extra SET (toast.seq_page_cost=NONE)","invalid","22023"),
 (None,"ALTER TABLESPACE ts_extra RESET (toast.seq_page_cost=NONE)","invalid","42601"),
 (None,"ALTER TABLESPACE ts_extra SET (ALL)","invalid","22023"),
 (None,"DROP TABLESPACE ts_extra","valid",None),
]

def snapshot(db,actor,locations):
    prefix=f"SET ROLE {actor};" if actor else ""
    rows=json.loads(native(db,"""SELECT json_agg(json_build_object('name',spcname,'owner',pg_get_userbyid(spcowner),
        'location',pg_tablespace_location(t.oid),'pinned',t.oid IN (1663,1664),'occupied', t.oid IN (1663,1664) OR
        EXISTS(SELECT FROM pg_shdepend WHERE refclassid='pg_tablespace'::regclass AND refobjid=t.oid) OR
        EXISTS(SELECT FROM pg_database WHERE dattablespace=t.oid) OR EXISTS(SELECT FROM pg_tablespace_databases(t.oid)),
        'options',coalesce((SELECT json_agg(json_build_object('name',split_part(setting,'=',1),'value',split_part(setting,'=',2))
        ORDER BY ord) FROM unnest(spcoptions) WITH ORDINALITY opts(setting,ord)),'[]'),
        'acl',CASE WHEN spcacl IS NULL THEN NULL ELSE coalesce((SELECT json_agg(json_build_object('grantee',
        CASE WHEN grantee<>0 THEN pg_get_userbyid(grantee) END,'grantor',pg_get_userbyid(grantor),'grantable',is_grantable)
        ORDER BY grantee,grantor) FROM aclexplode(spcacl)),'[]') END,'comment',shobj_description(t.oid,'pg_tablespace'))
        ORDER BY spcname) FROM pg_tablespace t"""))
    def clear(excluded):
        return json.loads(native(db,f"""SELECT coalesce(json_agg(rolname ORDER BY rolname),'[]') FROM pg_roles r WHERE
            rolname IN {CANDIDATES} AND NOT EXISTS(SELECT FROM pg_shdepend d WHERE d.refclassid='pg_authid'::regclass AND
            d.refobjid=r.oid AND d.classid NOT IN ({excluded}))"""))
    external=clear("'pg_tablespace'::regclass,'pg_auth_members'::regclass")
    space_clear=clear("'pg_auth_members'::regclass")
    schema=json.loads(native(db,prefix+STATE))
    graph=json.loads(native(db,prefix+GRAPH.replace(FREE,"ARRAY[]::text[]")))
    graph["objectClear"]=space_clear
    roles=json.loads(native(db,prefix+f"""SELECT json_agg(json_build_object('name',rolname,'flags',{FLAG_SQL},
        'passwordFree',true,'admin',pg_has_role(current_user,oid,'USAGE WITH ADMIN OPTION'),'dropClear',false) ORDER BY rolname)
        FROM pg_roles WHERE oid=10 OR left(rolname,3)='ts_'"""))
    for entry in roles:
        n=entry["name"]
        entry["dropClear"]= n in space_clear and all(n not in [e["role"],e["member"],e["grantor"]] for e in graph["edges"])
    cfg=json.loads(native(db,prefix+SETTINGS));cfg["databaseInfo"]=json.loads(native(db,DATABASES))
    return ({"tables":[],"schemaState":schema,"roleCatalog":{"bootstrap":native(db,"SELECT pg_get_userbyid(10)"),"entries":roles,
        "settings":cfg,"memberships":graph}},{"entries":rows,"locations":locations,"maxIoConcurrency":1000,"externalObjectClear":external})

def normalize(doc,spaces):
    spaces["entries"].sort(key=lambda e:e["name"])
    for e in spaces["entries"]:
        if e["acl"] is not None:e["acl"].sort(key=lambda a:json.dumps(a,sort_keys=True))
    return doc,spaces

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--local-bin",required=True);args=parser.parse_args()
    count=0
    for canon in (False,True):
        with tempfile.TemporaryDirectory() as directory,connection(args) as db:
            version=native(db,"SHOW server_version_num"); assert int(version)//10000==16
            root=Path(directory);a=root/"site-a";b=root/"site-b";a.mkdir();b.mkdir()
            native(db,"CREATE ROLE ts_owner;CREATE ROLE ts_peer;CREATE ROLE ts_reader;CREATE ROLE ts_plain;GRANT ts_peer TO ts_owner WITH SET TRUE")
            metadata=root/"role.json";storage=root/"spaces.json";locations=[str(a),str(b)]
            for i,(actor,text,status,sqlstate) in enumerate(CASES):
                if i==6:native(db,"SET ROLE ts_owner;GRANT CREATE ON TABLESPACE ts_main TO ts_peer WITH GRANT OPTION; GRANT CREATE ON TABLESPACE ts_main TO ts_reader; COMMENT ON TABLESPACE ts_main IS 'keep comment'")
                if i==23:standalone(db,None,"CREATE DATABASE ts_db TABLESPACE ts_main",None)
                if i==25:standalone(db,None,"DROP DATABASE ts_db",None)
                sql=text.format(a=a,b=b);source=canonical(sql) if canon else sql
                catalog,spaces=snapshot(db,actor,locations)
                metadata.write_text(json.dumps(catalog));storage.write_text(json.dumps(spaces))
                proc=invoke(["--assurance","contract","--schema",str(metadata),"--tablespace-state",str(storage)],stdin=source)
                assert proc.stdout,(source,proc.returncode,proc.stderr)
                r=json.loads(proc.stdout)
                assert (r["profile"],r["status"],proc.returncode)==(PROFILE,status,EXIT_CODES[status]),(source,r)
                standalone(db,actor,source,sqlstate)
                observed=snapshot(db,actor,locations)
                expected=(r["outputCatalog"],r["outputTablespaceState"]) if status=="valid" else (catalog,spaces)
                assert normalize(*expected)==normalize(*observed),(source,expected,observed)
                count+=1
    print(f"PASS: {len(CASES)} tablespace forms, {count} original/canonical committed catalog, ACL, storage or SQLSTATE comparisons on PostgreSQL {version}")
if __name__=="__main__":main()
