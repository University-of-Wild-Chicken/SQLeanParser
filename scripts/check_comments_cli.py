#!/usr/bin/env python3
"""Replay PostgreSQL COMMENT ON against native object addresses and local/shared descriptions."""
import argparse
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import STATE, canonical, native
from check_membership_cli import GRAPH, FREE
from check_postgresql_cli import connection
from check_role_ddl_cli import FLAG_SQL

PROFILE="sqlean-pg16-object-comment-v0.1"
OWNER="m_owner"
NAMES=["m_data","m_idx","m_view","m_mv","shadow","ext","m_seq","m_part","m_pi","firstc","m_target","m_super","postgres","pg_default","absent","m_missing"]
CASES=[
 (OWNER,"TABLE m_data IS 'first'","table",["firstc","m_data"],None),
 ("m_child","TABLE firstc.m_data IS E'owner inherited\\nline'","table",["firstc","m_data"],None),
 (OWNER,"COLUMN m_data.later IS 'owner''s note'","column",["firstc","m_data","later"],None),
 (OWNER,"COLUMN postgres.firstc.m_data.later IS NULL","column",["firstc","m_data","later"],None),
 (OWNER,"COLUMN firstc.m_data.ctid IS 'system attribute'","column",["firstc","m_data","ctid"],None),
 (OWNER,"COLUMN firstc.m_data.ctid IS ''","column",["firstc","m_data","ctid"],None),
 (OWNER,"TABLE m_data IS ''","table",["firstc","m_data"],None),
 (OWNER,"VIEW m_view IS $$λ view$$","view",["firstc","m_view"],None),
 (OWNER,"COLUMN m_view.id IS 'view column'","column",["firstc","m_view","id"],None),
 (OWNER,"MATERIALIZED VIEW firstc.m_mv IS 'materialized'","materialized view",["firstc","m_mv"],None),
 (OWNER,"FOREIGN TABLE ext IS 'remote'","foreign table",["firstc","ext"],None),
 (OWNER,"SEQUENCE m_seq IS 'next'","sequence",["firstc","m_seq"],None),
 (OWNER,"INDEX m_idx IS 'ordinary index'","index",["firstc","m_idx"],None),
 (OWNER,"TABLE m_part IS 'partitioned'","table",["firstc","m_part"],None),
 (OWNER,"INDEX m_pi IS 'partitioned index'","index",["firstc","m_pi"],None),
 (OWNER,"TABLE shadow IS 'wrong kind'","",[],"42809"),
 (OWNER,"TABLE secondc.shadow IS 'qualified'","table",["secondc","shadow"],None),
 (OWNER,"SCHEMA firstc IS 'namespace'","schema",["firstc"],None),
 (None,"DATABASE postgres IS 'cluster database'","database",["postgres"],None),
 (None,"TABLESPACE pg_default IS 'cluster tablespace'","tablespace",["pg_default"],None),
 ("m_admin","ROLE m_target IS 'delegated'","role",["m_target"],None),
 (None,"ROLE m_target IS NULL","role",["m_target"],None),
 ("m_plain","ROLE m_target IS 'no'","",[],"42501"),
 ("m_admin","ROLE m_super IS 'no'","",[],"42501"),
 ("m_plain","TABLE m_data IS 'no'","",[],"42501"),
 (OWNER,"INDEX m_data IS 'wrong'","",[],"42809"),
 (OWNER,"COLUMN m_idx.id IS 'wrong'","",[],"42809"),
 (OWNER,"COLUMN m_seq.last_value IS 'wrong'","",[],"42809"),
 (OWNER,"COLUMN m_data.removed IS 'dropped'","",[],"42703"),
 (OWNER,"TABLE absent IS 'missing'","",[],"42P01"),
 (OWNER,"TABLE otherdb.firstc.m_data IS 'other db'","",[],"0A000"),
 ("m_plain","DATABASE absent IS 'warning'","",[],None),
]

def snapshot(db,actor):
    actual=actor or native(db,"SELECT current_user")
    prefix=f"SET ROLE {actual}; SET search_path TO firstc,secondc;"
    get=lambda sql:json.loads(native(db,prefix+sql))
    catalog={"tables":[],"schemaState":get(STATE),"roleCatalog":{"bootstrap":native(db,"SELECT pg_get_userbyid(10)"),
        "memberships":get(GRAPH.replace(FREE,"ARRAY[]::text[]")),"entries":get(f"""SELECT json_agg(json_build_object('name',rolname,
        'flags',{FLAG_SQL},'dropClear',false,'passwordFree',true,'admin',pg_has_role(current_user,oid,'USAGE WITH ADMIN OPTION')) ORDER BY rolname)
        FROM pg_roles WHERE oid=10 OR left(rolname,2)='m_'""")}}
    names="("+",".join("'"+n+"'" for n in NAMES)+")"
    objects=f"""SELECT 'pg_class' AS catalog,c.oid,c.relname AS name,n.nspname AS schema,pg_get_userbyid(c.relowner) AS owner,c.relkind::text AS relkind,
      coalesce((SELECT json_agg(json_build_object('name',attname,'number',attnum) ORDER BY attnum)
      FROM pg_attribute WHERE attrelid=c.oid AND NOT attisdropped AND attnum<>0),'[]') AS columns FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
      WHERE c.relname IN {names}"""
    for cl,name,owner in [("pg_namespace","nspname","nspowner"),("pg_database","datname","datdba"),("pg_tablespace","spcname","spcowner"),
                           ("pg_authid","rolname",None)]:
        ownerexpr=f"pg_get_userbyid({owner})" if owner else "NULL"
        objects+=f" UNION ALL SELECT '{cl}',oid,{name},NULL,{ownerexpr},NULL,'[]'::json FROM {cl} WHERE {name} IN {names}"
    rows=json.loads(native(db,"WITH o AS ("+objects+") SELECT json_agg(json_build_object('catalog',catalog,'oid',oid::bigint,'name',name,"
        "'schema',schema,'owner',owner,'relkind',relkind,'columns',columns) ORDER BY catalog,oid) FROM o"))
    desc=json.loads(native(db,"WITH o AS ("+objects+"""), d AS (SELECT o.catalog,o.oid,x.objsubid,x.description FROM o JOIN pg_description x
        ON x.classoid=o.catalog::regclass AND x.objoid=o.oid WHERE o.catalog IN ('pg_class','pg_namespace') UNION ALL
        SELECT o.catalog,o.oid,0,x.description FROM o JOIN pg_shdescription x ON x.classoid=o.catalog::regclass AND x.objoid=o.oid
        WHERE o.catalog IN ('pg_authid','pg_database','pg_tablespace')) SELECT coalesce(json_agg(json_build_object('address',
        json_build_object('catalog',catalog,'oid',oid::bigint,'subId',objsubid),'text',description) ORDER BY catalog,oid,objsubid),'[]') FROM d"""))
    return catalog,{"database":"postgres","actor":actual,"searchPath":get("SELECT to_json(current_schemas(true))"),
        "usableSchemas":get("SELECT json_agg(nspname ORDER BY nspname) FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')"),
        "closedNames":NAMES,"objects":rows,"comments":desc}

def setup(db):
    native(db,"""CREATE ROLE m_owner;CREATE ROLE m_child;CREATE ROLE m_plain;CREATE ROLE m_admin CREATEROLE;CREATE ROLE m_target;CREATE ROLE m_super SUPERUSER;
        GRANT m_owner TO m_child;GRANT m_target TO m_admin WITH ADMIN TRUE;CREATE SCHEMA firstc AUTHORIZATION m_owner;
        CREATE SCHEMA secondc AUTHORIZATION m_owner;GRANT USAGE ON SCHEMA firstc,secondc TO m_plain;
        CREATE FOREIGN DATA WRAPPER dummy NO HANDLER;CREATE SERVER remote FOREIGN DATA WRAPPER dummy;GRANT USAGE ON FOREIGN SERVER remote TO m_owner;
        SET ROLE m_owner;SET search_path TO firstc,secondc;CREATE TABLE m_data(id int,removed int,later int);ALTER TABLE m_data DROP COLUMN removed;
        CREATE INDEX m_idx ON m_data(id);CREATE VIEW m_view AS SELECT id FROM m_data;CREATE MATERIALIZED VIEW m_mv AS SELECT id FROM m_data;
        CREATE VIEW shadow AS SELECT id FROM m_data;CREATE TABLE secondc.shadow(id int);CREATE FOREIGN TABLE ext(id int) SERVER remote;
        CREATE SEQUENCE m_seq;CREATE TABLE m_part(id int) PARTITION BY LIST(id);CREATE INDEX m_pi ON m_part(id)""")

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--local-bin",required=True);args=parser.parse_args()
    count=0
    for canon in (False,True):
        with connection(args) as db,tempfile.TemporaryDirectory() as directory:
            version=native(db,"SHOW server_version_num");assert int(version)//10000==16
            setup(db)
            schema=Path(directory)/"schema.json";state=Path(directory)/"comments.json"
            for actor,body,kind,path,sqlstate in CASES:
                before,inventory=snapshot(db,actor)
                schema.write_text(json.dumps(before));state.write_text(json.dumps(inventory))
                sql="COMMENT ON "+body;source=canonical(sql) if canon else sql
                proc=invoke(["--assurance","contract","--schema",str(schema),"--comment-state",str(state)],stdin=source)
                r=json.loads(proc.stdout);expected="invalid" if sqlstate else "valid"
                assert (r["status"],r["profile"],proc.returncode)==(expected,PROFILE,EXIT_CODES[expected]),(source,r)
                prefix=(f"SET ROLE {actor};" if actor else "")+"SET search_path TO firstc,secondc;"
                native(db,prefix+source,sqlstate)
                _,actual=snapshot(db,actor)
                out=inventory if sqlstate else r["outputCommentState"]
                out["comments"].sort(key=lambda x:json.dumps(x["address"],sort_keys=True))
                actual["comments"].sort(key=lambda x:json.dumps(x["address"],sort_keys=True))
                assert out==actual,(source,out,actual)
                if path:
                    args_sql="ARRAY["+",".join("'"+s+"'" for s in path)+"]::text[]"
                    kind = "table column" if kind == "column" else kind
                    target=json.loads(native(db,f"SELECT json_build_object('catalog',classid::regclass::text,'oid',objid::bigint,'subId',objsubid) FROM pg_get_object_address('{kind}',{args_sql},ARRAY[]::text[])"))
                    assert r["commentAddress"]==target,(source,r,target)
                    assert r["commentCatalog"]==("pg_shdescription" if kind in {"role","database","tablespace"} else "pg_description")
                elif not sqlstate:
                    assert r["warnings"]==["database does not exist"] and r["commentAddress"] is None
                count+=1
    print(f"PASS: {len(CASES)} COMMENT forms and {count} original/canonical object address, description or SQLSTATE comparisons on PostgreSQL {version}")
if __name__=="__main__":main()
