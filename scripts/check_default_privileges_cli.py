#!/usr/bin/env python3
"""Observe pg_default_acl, role clearance, sequence defaults and newly created objects on PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection
from check_sequence_ddl_cli import snapshot

PROFILE="sqlean-pg16-default-privileges-v0.1"
OWN="m_owner"
CASES=[
 (OWN,"GRANT USAGE ON SEQUENCES TO m_spare","valid",None),
 ("m_child","FOR ROLE m_owner IN SCHEMA seq GRANT SELECT ON SEQUENCES TO m_plain WITH GRANT OPTION","valid",None),
 (OWN,"IN SCHEMA seq REVOKE GRANT OPTION FOR SELECT ON SEQUENCES FROM m_plain CASCADE","valid",None),
 (OWN,"IN SCHEMA seq REVOKE SELECT ON SEQUENCES FROM m_plain","valid",None),
 (OWN,"REVOKE USAGE ON SEQUENCES FROM m_spare","valid",None),
 (OWN,"IN SCHEMA seq, otherseq GRANT ALL PRIVILEGES ON TABLES TO GROUP m_spare, PUBLIC","valid",None),
 (OWN,"IN SCHEMA seq REVOKE SELECT, SELECT ON TABLES FROM m_spare RESTRICT","valid",None),
 (OWN,"IN SCHEMA seq,otherseq REVOKE ALL ON TABLES FROM PUBLIC,m_spare","valid",None),
 (OWN,"REVOKE EXECUTE ON FUNCTIONS FROM PUBLIC","valid",None),
 (OWN,"IN SCHEMA otherseq GRANT EXECUTE ON ROUTINES TO PUBLIC","valid",None),
 (OWN,"GRANT EXECUTE ON ROUTINES TO PUBLIC","valid",None),
 (OWN,"IN SCHEMA otherseq REVOKE EXECUTE ON FUNCTIONS FROM PUBLIC","valid",None),
 (OWN,"REVOKE USAGE ON TYPES FROM PUBLIC","valid",None),
 (OWN,"GRANT ALL ON TYPES TO PUBLIC","valid",None),
 (OWN,"GRANT CREATE, USAGE ON SCHEMAS TO m_spare WITH GRANT OPTION","valid",None),
 (OWN,"REVOKE GRANT OPTION FOR ALL ON SCHEMAS FROM m_spare","valid",None),
 (OWN,"REVOKE ALL ON SCHEMAS FROM m_spare","valid",None),
 ("m_plain","IN SCHEMA seq GRANT USAGE ON SEQUENCES TO m_spare","valid",None),
 (None,"FOR USER m_owner,m_plain IN SCHEMA seq GRANT SELECT ON SEQUENCES TO CURRENT_USER","valid",None),
 ("m_plain","FOR ROLE m_owner GRANT SELECT ON TABLES TO m_spare","invalid","42501"),
 (OWN,"FOR ROLE missing GRANT SELECT ON TABLES TO m_spare","invalid","42704"),
 (OWN,"FOR ROLE PUBLIC GRANT USAGE ON TYPES TO m_spare","invalid","42704"),
 (OWN,"GRANT SELECT ON TABLES TO missing","invalid","42704"),
 (OWN,"GRANT SELECT ON TABLES TO PUBLIC WITH GRANT OPTION","invalid","0LP01"),
 (OWN,"IN SCHEMA missing GRANT ALL ON TABLES TO m_spare","invalid","3F000"),
 (OWN,"IN SCHEMA seq GRANT USAGE ON SCHEMAS TO m_spare","invalid","0LP01"),
 (OWN,"GRANT INSERT ON SEQUENCES TO m_spare","invalid","0LP01"),
 (OWN,"GRANT SELECT(id) ON TABLES TO PUBLIC","invalid","0LP01"),
 (OWN,"GRANT ALL(id) ON TABLES TO PUBLIC","invalid","0LP01"),
 (OWN,"GRANT garbage ON TABLES TO PUBLIC","invalid","42601"),
 (OWN,"IN SCHEMA seq IN SCHEMA seq GRANT USAGE ON SEQUENCES TO PUBLIC","invalid","42601"),
 (OWN,"FOR ROLE m_owner FOR USER m_owner GRANT USAGE ON TYPES TO PUBLIC","invalid","42601"),
 (OWN,"GRANT RULE ON TABLES TO m_spare","valid",None),
 (OWN,"GRANT SELECT ON TABLES TO CURRENT_ROLE WITH GRANT OPTION","valid",None),
 (OWN,"REVOKE ALL ON TABLES FROM CURRENT_USER","valid",None),
 (OWN,"GRANT ALL ON TABLES TO CURRENT_USER","valid",None),
]

TEMPLATES="""SELECT json_build_object('database',current_database(),'externalObjectClear',ARRAY['m_spare'],
 'rows',(SELECT coalesce(json_agg(json_build_object('key',json_build_object('owner',pg_get_userbyid(d.defaclrole),'schema',n.nspname,
 'kind',case d.defaclobjtype when 'r' then 'tables' when 'S' then 'sequences' when 'f' then 'routines' when 'n' then 'schemas'
 when 'T' then 'types' end),'acl',(SELECT coalesce(json_agg(json_build_object('grantee',case when a.grantee<>0 then pg_get_userbyid(a.grantee) end,
 'privilege',lower(a.privilege_type),'grantable',a.is_grantable)),'[]') FROM aclexplode(d.defaclacl) a))),'[]') FROM pg_default_acl d
 LEFT JOIN pg_namespace n ON n.oid=d.defaclnamespace))"""

def current(psql,actor):
    actual=actor or native(psql,"select current_user")
    database,seqs=snapshot(psql,actual)
    database["defaultPrivilegeState"]=json.loads(native(psql,TEMPLATES))
    external=native(psql,"""SELECT NOT EXISTS(SELECT FROM pg_shdepend WHERE refclassid='pg_authid'::regclass
      AND refobjid='m_spare'::regrole AND NOT (classid='pg_default_acl'::regclass AND
      dbid=(SELECT oid FROM pg_database WHERE datname=current_database())))""")=="t"
    database["defaultPrivilegeState"]["externalObjectClear"]=["m_spare"] if external else []
    spare=native(psql,"""SELECT NOT EXISTS(SELECT FROM pg_shdepend WHERE refclassid='pg_authid'::regclass AND
      refobjid='m_spare'::regrole)""")=="t"
    database["roleCatalog"]["memberships"]["objectClear"]=["m_spare"] if spare else []
    for row in database["roleCatalog"]["entries"]:
        if row["name"]=="m_spare":row["dropClear"]=spare
    return database,seqs

def expanded(psql,doc,seqs):
    sql="""WITH objects AS (SELECT json_build_object('kind',case when relkind='r' then 'table' else 'sequence' end,
        'schema',nspname,'name',relname) id, pg_get_userbyid(relowner) owner,
        CASE WHEN relkind='r' THEN ARRAY(SELECT attname::text FROM pg_attribute a WHERE a.attrelid=c.oid AND a.attnum>0
        AND NOT a.attisdropped ORDER BY a.attnum) ELSE ARRAY[]::text[] END cols,
        coalesce(relacl,acldefault(CASE WHEN relkind='r' THEN 'r' ELSE 's' END::"char",relowner)) acl
        FROM pg_class c JOIN pg_namespace n ON n.oid=relnamespace WHERE nspname IN ('seq','otherseq') AND relkind IN ('r','S'))
        SELECT json_build_object('objects',(SELECT json_agg(json_build_object('id',id,'owner',owner,'columns',cols)) FROM objects),
        'acl',(SELECT coalesce(json_agg(json_build_object('object',id,'column',NULL,'privilege',lower(a.privilege_type),'grantor',
        pg_get_userbyid(a.grantor),'grantee',case when a.grantee<>0 then pg_get_userbyid(a.grantee) end,'grantable',a.is_grantable)),'[]')
        FROM objects, LATERAL aclexplode(acl) a))"""
    session=doc["schemaState"]
    return dict(json.loads(native(psql,sql)),database="postgres",currentUser=session["currentUser"],sessionUser=session["sessionUser"],
                roles=session["roles"],namespaces=[n["name"] for n in session["namespaces"]],searchPath=doc["typeCatalog"]["searchPath"],
                usableSchemas=seqs["usageSchemas"])

def normalize(doc,seqs):
    for row in doc["defaultPrivilegeState"]["rows"]:
        row["acl"].sort(key=lambda x:(x["grantee"] or "",x["privilege"]))
    doc["defaultPrivilegeState"]["rows"].sort(key=lambda x:(x["key"]["owner"],x["key"]["schema"] or "",x["key"]["kind"]))
    if "privilegeState" in doc:
        for key in ("objects","acl"): doc["privilegeState"][key].sort(key=lambda x:json.dumps(x,sort_keys=True))
    doc["typeCatalog"]["relations"].sort(key=lambda f:(f["schema"],f["name"]))
    seqs["defaultAclSchemas"].sort()
    seqs["entries"].sort(key=lambda r:(r["id"]["schema"],r["id"]["name"]))
    return doc,seqs

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    count=0
    for canon in (False,True):
        with connection(args) as db,tempfile.TemporaryDirectory() as directory:
            version=native(db,"SHOW server_version_num")
            assert int(version)//10000==16
            native(db,"""CREATE ROLE m_owner;CREATE ROLE m_plain;CREATE ROLE m_child;CREATE ROLE m_spare;GRANT m_owner TO m_child;
              CREATE SCHEMA seq AUTHORIZATION m_owner;CREATE SCHEMA otherseq AUTHORIZATION m_owner;GRANT USAGE ON SCHEMA seq,otherseq TO m_plain;
              SET ROLE m_owner;CREATE TABLE seq.anchor(id int);CREATE TYPE seq.enum_name AS ENUM ('one')""")
            path=Path(directory)/"catalog.json"
            spath=Path(directory)/"seqs.json"
            def check(sql,doc,seq):
                path.write_text(json.dumps(doc)); spath.write_text(json.dumps(seq))
                result=invoke(["--assurance","contract","--schema",str(path),"--sequence-state",str(spath)],stdin=sql)
                return result,json.loads(result.stdout)
            for index,(actor,body,status,state) in enumerate(CASES):
                doc,seq=current(db,actor)
                sql="ALTER DEFAULT PRIVILEGES "+body
                source=canonical(sql) if canon else sql
                proc,r=check(source,doc,seq)
                assert (r["status"],r["profile"],proc.returncode)==(status,PROFILE,EXIT_CODES[status]),(sql,r)
                prefix=f"SET ROLE {actor};" if actor else ""
                native(db,prefix+source,state)
                actual=current(db,actor)
                expected=(r["outputCatalog"],r["outputSequenceState"]) if status=="valid" else (doc,seq)
                assert normalize(*expected)==normalize(*actual),(source,expected,actual)
                if index in (0,4):
                    create="CREATE SEQUENCE seq.fresh"
                    proc,report=check(create,*expected)
                    assert report["status"]==("unsupported" if index==0 else "valid"),(source,report)
                    observed=native(db,prefix+"BEGIN;"+create+";SELECT has_sequence_privilege('m_spare','seq.fresh','USAGE');ROLLBACK")
                    assert observed==("t" if index==0 else "f"),(source,observed)
                count+=1
            native(db,"SET ROLE m_plain;ALTER DEFAULT PRIVILEGES IN SCHEMA seq REVOKE USAGE ON SEQUENCES FROM m_spare")
            chain=[
              "ALTER DEFAULT PRIVILEGES GRANT USAGE ON SEQUENCES TO m_spare",
              "ALTER DEFAULT PRIVILEGES IN SCHEMA seq GRANT USAGE,UPDATE ON SEQUENCES TO m_spare WITH GRANT OPTION",
              "ALTER DEFAULT PRIVILEGES IN SCHEMA seq GRANT SELECT ON SEQUENCES TO PUBLIC",
              "CREATE SEQUENCE seq.fresh CACHE 4 OWNED BY seq.anchor.id",
              "CREATE SEQUENCE IF NOT EXISTS seq.fresh INCREMENT 0",
              "ALTER DEFAULT PRIVILEGES REVOKE USAGE ON SEQUENCES FROM m_spare",
              "ALTER DEFAULT PRIVILEGES IN SCHEMA seq REVOKE USAGE,UPDATE ON SEQUENCES FROM m_spare CASCADE",
              "ALTER DEFAULT PRIVILEGES IN SCHEMA seq REVOKE SELECT ON SEQUENCES FROM PUBLIC",
              "ALTER SEQUENCE fresh RESTART WITH 7",
            ]
            for sql in chain:
                doc,seq=current(db,OWN)
                doc["privilegeState"]=expanded(db,doc,seq)
                source=canonical(sql) if canon else sql
                proc,r=check(source,doc,seq)
                assert proc.returncode==0 and r["status"]=="valid",(source,r)
                native(db,"SET ROLE m_owner;SET search_path TO seq,otherseq;"+source)
                real,seqreal=current(db,OWN)
                real["privilegeState"]=expanded(db,real,seqreal)
                assert normalize(r["outputCatalog"],r["outputSequenceState"])==normalize(real,seqreal),(sql,r,real)
            assert native(db,"SELECT has_sequence_privilege('m_spare','seq.fresh','USAGE WITH GRANT OPTION')")=="t"
    print(f"PASS: {len(CASES)} default privilege forms, {count} original/canonical pg_default_acl and SQLSTATE comparisons plus four isolated sequence creations and 18 chained explicit object ACL transitions on PostgreSQL {version}")
if __name__=="__main__":main()
