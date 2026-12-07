#!/usr/bin/env python3
"""Compare PostgreSQL database DDL transitions to pg_database, role settings and real standalone commands."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import STATE, canonical, native
from check_postgresql_cli import connection, sql_literal
from check_postgresql_grammar_cli import load_cases
from check_role_ddl_cli import FLAG_SQL
from check_role_settings_cli import SETTINGS
from check_membership_cli import GRAPH, FREE

PROFILE="sqlean-pg16-database-ddl-v0.1"
ROLE_ROWS=f"""SELECT json_agg(json_build_object('name',rolname,'flags',{FLAG_SQL},'dropClear',false,'passwordFree',true,
    'admin',pg_has_role(current_user,oid,'USAGE WITH ADMIN OPTION')) ORDER BY rolname) FROM pg_roles WHERE oid=10 OR left(rolname,2)='d_'"""
DATABASES="""SELECT json_build_object('current',current_database(),'entries',(SELECT json_agg(json_build_object(
 'name',d.datname,'owner',pg_get_userbyid(d.datdba),'isTemplate',d.datistemplate,'allowConnections',d.datallowconn,
 'connectionLimit',d.datconnlimit,'defaultAcl',d.datacl IS NULL,'layout',json_build_object('encoding',pg_encoding_to_char(d.encoding),
 'tablespace',t.spcname,'provider',d.datlocprovider,'ctype',d.datctype,'collate',d.datcollate,'icuLocale',d.daticulocale,
 'icuRules',d.daticurules,'collationVersion',d.datcollversion,'actualVersion',pg_database_collation_actual_version(d.oid)),
 'quiet',NOT EXISTS(SELECT FROM pg_stat_activity a WHERE a.datid=d.oid AND a.pid<>pg_backend_pid())
 AND NOT EXISTS(SELECT FROM pg_prepared_xacts WHERE database=d.datname),
 'dropReady',NOT EXISTS(SELECT FROM pg_replication_slots WHERE datoid=d.oid) AND NOT EXISTS(SELECT FROM pg_subscription WHERE subdbid=d.oid),
 'cloneReady',true) ORDER BY d.datname) FROM pg_database d JOIN pg_tablespace t ON t.oid=d.dattablespace))"""

CASES=[
 (None,"CREATE DATABASE d_new CONNECTION LIMIT 6 ALLOW_CONNECTIONS TRUE","valid",None),
 (None,"ALTER DATABASE d_new SET enable_seqscan TO 'YeS'","valid",None),
 (None,"ALTER DATABASE d_new RENAME TO d_renamed","valid",None),
 (None,"ALTER DATABASE d_renamed CONNECTION LIMIT 2 ALLOW_CONNECTIONS FALSE","valid",None),
 (None,"ALTER DATABASE d_renamed IS_TEMPLATE TRUE","valid",None),
 ("d_creator","CREATE DATABASE d_child TEMPLATE d_renamed OWNER d_owner","valid",None),
 (None,"DROP DATABASE d_renamed","invalid","42809"),
 (None,"ALTER DATABASE d_renamed IS_TEMPLATE FALSE","valid",None),
 (None,"ALTER DATABASE d_renamed OWNER TO d_owner","valid",None),
 ("d_plain","ALTER DATABASE d_renamed OWNER TO d_owner","valid",None),
 ("d_creator","ALTER DATABASE d_renamed SET enable_hashjoin FROM CURRENT","valid",None),
 ("d_plain","ALTER DATABASE d_renamed RESET ALL","invalid","42501"),
 (None,"ALTER DATABASE d_renamed RESET enable_seqscan","valid",None),
 (None,"ALTER DATABASE d_renamed RESET ALL","valid",None),
 (None,"ALTER DATABASE d_child CONNECTION LIMIT -2","invalid","22023"),
 (None,"ALTER DATABASE d_child CONNECTION LIMIT 1 CONNECTION LIMIT 2","invalid","42601"),
 ("d_plain","CREATE DATABASE d_denied","invalid","42501"),
 ("d_creator","CREATE DATABASE d_denied OWNER d_plain","invalid","42501"),
 ("d_creator","CREATE DATABASE d_denied TEMPLATE postgres","invalid","42501"),
 (None,"CREATE DATABASE d_child","invalid","42P04"),
 (None,"CREATE DATABASE d_denied TEMPLATE missing","invalid","3D000"),
 (None,"ALTER DATABASE postgres RENAME TO d_active","invalid","0A000"),
 (None,"ALTER DATABASE postgres ALLOW_CONNECTIONS FALSE","invalid","22023"),
 (None,"DROP DATABASE postgres","invalid","55006"),
 (None,"ALTER DATABASE absent RESET ALL","invalid","3D000"),
 (None,"DROP DATABASE IF EXISTS absent","valid",None),
 (None,"DROP DATABASE absent","invalid","3D000"),
 ("d_owner","DROP DATABASE d_child WITH (FORCE)","valid",None),
 (None,"DROP DATABASE d_renamed","valid",None),
]

def standalone(psql,role,sql,state):
    args=[*psql,"-XqAt","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose"]
    if role: args+=["-c","SET ROLE "+role]
    proc=subprocess.run([*args,"-c",sql],text=True,capture_output=True,timeout=30)
    if state is None:
        assert proc.returncode==0,(sql,proc.stderr)
    else:
        assert proc.returncode!=0 and f"ERROR:  {state}:" in proc.stderr,(sql,state,proc.stderr)

def snapshot(psql,role):
    prefix=f"SET ROLE {role};" if role else ""
    schema=json.loads(native(psql,prefix+STATE))
    roles=json.loads(native(psql,prefix+ROLE_ROWS))
    settings=json.loads(native(psql,prefix+SETTINGS))
    settings["databaseInfo"]=json.loads(native(psql,DATABASES))
    graph=json.loads(native(psql,prefix+GRAPH.replace(FREE,"ARRAY[]::text[]")))
    return {"tables":[],"application":17,"schemaState":schema,"roleCatalog":{
        "bootstrap":native(psql,"SELECT pg_get_userbyid(10)"),"entries":roles,"settings":settings,"memberships":graph}}

def normalized(src):
    out=json.loads(json.dumps(src))
    for k in ("roles","settableRoles"):out["schemaState"][k].sort()
    out["schemaState"]["namespaces"].sort(key=lambda r:r["name"])
    rc=out["roleCatalog"]
    rc["entries"].sort(key=lambda r:r["name"])
    rc["memberships"]["edges"].sort(key=lambda e:(e["role"],e["member"],e["grantor"]))
    s=rc["settings"]
    s["databases"].sort()
    s["databaseInfo"]["entries"].sort(key=lambda r:r["name"])
    s["rows"].sort(key=lambda r:(r["role"] or "",r["database"] or ""))
    return out

def exercise(args,path,pretty):
    with connection(args) as psql:
        version=int(native(psql,"SHOW server_version_num"))
        assert 160000<=version<170000,version
        native(psql,"CREATE ROLE d_creator CREATEDB; CREATE ROLE d_owner; CREATE ROLE d_plain; GRANT d_owner TO d_creator;")
        for role,src,status,state in CASES:
            sql=canonical(src) if pretty else src
            before=snapshot(psql,role)
            path.write_text(json.dumps(before))
            proc=invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
            assert proc.stdout,(sql,proc.returncode,proc.stderr)
            rep=json.loads(proc.stdout)
            assert (rep["status"],rep["profile"],proc.returncode)==(status,PROFILE,EXIT_CODES[status]),(sql,rep)
            standalone(psql,role,sql,state)
            after=snapshot(psql,role)
            if status=="valid":
                assert normalized(after)==normalized(rep["outputCatalog"]),(sql,rep,after)
                assert rep["catalogUnchanged"]==(normalized(before)==normalized(after)),sql
            else:assert normalized(before)==normalized(after),sql
    return version

def physical(args, path, pretty):
    count = 0
    with TemporaryDirectory() as folder, connection(args) as pg:
        native(pg, "CREATE ROLE d_owner CREATEDB; CREATE ROLE d_other;")
        standalone(pg, None, "CREATE TABLESPACE move_dest LOCATION " + sql_literal(folder), None)
        standalone(pg, None, "CREATE DATABASE d_source OWNER d_owner", None)

        def compare(sql, *, role=None, state=None, move=None):
            nonlocal count
            before = snapshot(pg,role)
            if move:
                db,dest = move
                space = native(pg, "SELECT oid FROM pg_tablespace WHERE spcname=" + sql_literal(dest))
                create = bool(space) and native(pg, "SELECT has_tablespace_privilege(" +
                    sql_literal(role or native(pg,"SELECT current_user")) + "," + space + ",'CREATE')") == "t"
                target_connection = list(pg)
                target_connection[target_connection.index("-d")+1] = db
                # movedb forces a checkpoint and ignores an empty directory left by dropped relations.
                occupied = bool(space) and native(target_connection,
                    "SELECT EXISTS(SELECT FROM pg_class WHERE reltablespace="+space+")") == "t"
                before["databaseMove"] = dict(database=db,destination=dest,present=bool(space),createAllowed=create,occupied=occupied)
            text = canonical(sql) if pretty else sql
            path.write_text(json.dumps(before))
            for tier,wanted in (("contract","invalid" if state else "valid"), ("checked","rejected" if state else "checked")):
                proc = invoke(["--assurance",tier,"--schema",str(path)],stdin=text)
                doc = json.loads(proc.stdout)
                assert (doc["status"],doc["profile"],proc.returncode)==(wanted,PROFILE,EXIT_CODES[wanted]),(sql,doc)
                if state and doc["diagnostic"]["code"].startswith("postgresql."):
                    assert doc["diagnostic"]["code"]=="postgresql."+state,(sql,doc)
            standalone(pg,role,text,state)
            after = snapshot(pg,role)
            expected = before if state else doc["outputCatalog"]
            expected.pop("databaseMove",None)
            assert normalized(expected)==normalized(after),(sql,expected,after)
            count += 1

        def move(dest, **opts):
            compare("ALTER DATABASE d_source SET TABLESPACE "+dest,move=("d_source",dest),**opts)
        move("missing",state="42704")
        move("move_dest",role="d_other",state="42501")
        move("move_dest",role="d_owner",state="42501")
        move("pg_global",state="22023")
        compare("ALTER DATABASE postgres SET TABLESPACE missing",move=("postgres","missing"),state="55006")
        native(pg,"GRANT CREATE ON TABLESPACE move_dest TO d_owner")
        other=list(pg);other[other.index("-d")+1]="d_source"
        native(other,"CREATE TABLE in_dest(i int) TABLESPACE move_dest; CREATE TABLE original(i int); INSERT INTO original VALUES(7)")
        move("move_dest",state="55000",role="d_owner")
        native(other,"DROP TABLE in_dest")
        move("move_dest",role="d_owner")
        compare("ALTER DATABASE d_source WITH TABLESPACE move_dest",move=("d_source","move_dest"),role="d_owner")
        move("pg_default")
        assert native(other,"SELECT i FROM original")=="7"
        compare("ALTER DATABASE d_source REFRESH COLLATION VERSION",role="d_owner")
        compare("ALTER DATABASE d_source REFRESH COLLATION VERSION",role="d_other",state="42501")
        compare("ALTER DATABASE absent REFRESH COLLATION VERSION",state="3D000")
        native(pg,"UPDATE pg_database SET datcollversion='stale' WHERE datname='d_source'")
        compare("ALTER DATABASE d_source REFRESH COLLATION VERSION",state="XX000")
        native(pg,"UPDATE pg_database SET datcollversion=NULL WHERE datname='d_source'")
        original = next(r["sql"] for r in load_cases() if r["sql"].startswith("CREATE DATABASE regression_tbd"))
        compare(original)
        compare("DROP DATABASE regression_tbd (FORCE, FORCE)")
        compare("CREATE DATABASE never_built unknown_option 1.25",state="42601")
        compare("ALTER DATABASE missing unknown_option 1.25",state="42601")
        compare("DROP DATABASE IF EXISTS absent WITH (FORCE, FORCE)")
        relevant = ("CreatedbStmt","AlterDatabaseStmt","DropdbStmt")
        for r in load_cases():
            if r.get("grammar_family") in relevant:
                sql=r["sql"]
                assert canonical(canonical(sql))==canonical(sql),sql
    return count


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    with TemporaryDirectory() as work:
        count = 0
        for pretty in (False,True):
            version=exercise(args,Path(work)/"schema.json",pretty)
            count += physical(args,Path(work)/"schema.json",pretty)
    print(f"PASS: {len(CASES)} database DDL forms, {2*len(CASES)+count} original/canonical committed catalogs or SQLSTATE comparisons on PostgreSQL {version}")

if __name__=="__main__":
    main()
