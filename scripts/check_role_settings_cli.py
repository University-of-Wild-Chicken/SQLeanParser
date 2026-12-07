#!/usr/bin/env python3
"""Compare persistent role settings with pg_db_role_setting and new-login behavior on PostgreSQL 16."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import STATE, canonical, native
from check_postgresql_cli import connection
from check_role_ddl_cli import ROWS

SETTINGS = """SELECT json_build_object('databases',(SELECT json_agg(datname ORDER BY datname) FROM pg_database),
  'current',json_build_object('enable_seqscan',current_setting('enable_seqscan')::boolean,
    'enable_hashjoin',current_setting('enable_hashjoin')::boolean,'enable_indexscan',current_setting('enable_indexscan')::boolean),
  'rows',(SELECT coalesce(json_agg(json_build_object('role',CASE WHEN setrole<>0 THEN pg_get_userbyid(setrole) END,
     'database',(SELECT datname FROM pg_database WHERE oid=setdatabase),
     'values',(SELECT json_agg(json_build_object('name',split_part(item,'=',1),'value',substr(item,strpos(item,'=')+1)) ORDER BY ix)
        FROM unnest(setconfig) WITH ORDINALITY AS cfg(item,ix)))),'[]') FROM pg_db_role_setting))"""
SNAP = f"SELECT json_build_object('tables','[]'::json,'schemaState',({STATE}),'roleCatalog',({ROWS})::jsonb || jsonb_build_object('settings',({SETTINGS})))"

CASES = [
 (None,"ALTER ROLE r_login SET enable_seqscan TO 'YeS'","valid",None),
 (None,"ALTER USER r_login SET enable_indexscan TO 0","valid",None),
 (None,'ALTER ROLE r_login SET "ENABLE_HASHJOIN" = TRUE',"valid",None),
 (None,"ALTER ROLE r_login SET enable_seqscan FROM CURRENT","valid",None),
 (None,"ALTER ROLE r_login SET enable_hashjoin TO DEFAULT","valid",None),
 (None,"ALTER USER r_login RESET enable_hashjoin","valid",None),
 (None,"ALTER ROLE r_login RESET ALL","valid",None),
 (None,"ALTER ROLE r_login IN DATABASE postgres SET enable_seqscan TO OFF","valid",None),
 (None,"ALTER ROLE ALL IN DATABASE postgres SET enable_indexscan TO OFF","valid",None),
 (None,"ALTER ROLE ALL SET enable_hashjoin TO FALSE","valid",None),
 ("r_plain","ALTER ROLE CURRENT_USER SET enable_seqscan TO NO","valid",None),
 ("r_plain","ALTER ROLE CURRENT_ROLE RESET ALL","valid",None),
 ("r_manager","ALTER USER r_managed SET enable_hashjoin TO OFF","valid",None),
 ("r_manager","ALTER USER r_managed RESET ALL","valid",None),
 ("r_plain","ALTER USER r_managed SET enable_seqscan TO YES","invalid","42501"),
 ("r_plain","ALTER ROLE SESSION_USER SET enable_hashjoin TO OFF","invalid","42501"),
 ("r_plain","ALTER ROLE ALL RESET enable_hashjoin","invalid","42501"),
 ("r_plain","ALTER ROLE ALL IN DATABASE postgres RESET enable_hashjoin","unsupported","42501"),
 (None,"ALTER ROLE r_login IN DATABASE missing_db SET enable_hashjoin TO ON","invalid","3D000"),
 (None,"ALTER USER absent_role SET enable_seqscan TO ON","invalid","42704"),
 (None,"ALTER ROLE r_login SET enable_seqscan TO 'o'","invalid","22023"),
 (None,"ALTER ROLE r_login SET application_name TO 'name'","valid",None),
 (None,"ALTER ROLE r_login RENAME TO r_moved","valid",None),
 (None,"DROP ROLE r_free","valid",None),
]


def normalized(src):
    out=json.loads(json.dumps(src))
    for key in ("roles","settableRoles"):
        out["schemaState"][key].sort()
    out["roleCatalog"]["entries"].sort(key=lambda r:r["name"])
    out["schemaState"]["namespaces"].sort(key=lambda r:r["name"])
    rows=out["roleCatalog"]["settings"]["rows"]
    rows.sort(key=lambda r:(r["role"] or "",r["database"] or ""))
    return out


def report(sql,path,status):
    proc=invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
    res=json.loads(proc.stdout)
    assert (proc.returncode,res["profile"],res["status"]) == (EXIT_CODES[status],"sqlean-pg16-role-ddl-v0.1",status), (sql,res)
    return res


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    with connection(args) as psql, TemporaryDirectory() as work:
        path=Path(work)/"catalog.json"
        version=int(native(psql,"SHOW server_version_num"))
        assert 160000<=version<170000,version
        native(psql,"CREATE ROLE r_free; ALTER ROLE r_free SET enable_seqscan TO OFF; CREATE ROLE r_plain; CREATE ROLE r_login LOGIN; CREATE ROLE r_manager CREATEROLE; CREATE ROLE r_managed; "
            "GRANT r_managed TO r_manager WITH ADMIN TRUE; ALTER ROLE r_login SET enable_hashjoin TO TRUE; "
            "ALTER ROLE r_login SET enable_indexscan TO ON; ALTER ROLE r_managed SET application_name TO 'leave=this';")
        for actor,cmd,status,err in CASES:
            prefix=(f"SET ROLE {actor};" if actor else "")+"SET enable_seqscan TO OFF;"
            before=json.loads(native(psql,prefix+SNAP))
            path.write_text(json.dumps(before))
            for sql in (cmd,canonical(cmd)):
                res=report(sql,path,status)
                if err:
                    native(psql,"BEGIN;"+prefix+sql,err)
                else:
                    after=json.loads(native(psql,"BEGIN;"+prefix+sql+";"+SNAP+";ROLLBACK"))
                    if status=="valid":
                        assert normalized(res["outputCatalog"])==normalized(after), (sql,res,after)
                        assert res["catalogUnchanged"]==(normalized(before)==normalized(after)), sql
        before=json.loads(native(psql,SNAP))
        del before["roleCatalog"]["settings"]["current"]
        path.write_text(json.dumps(before))
        report("ALTER ROLE r_login SET enable_seqscan FROM CURRENT",path,"unsupported")
        native(psql,"ALTER ROLE r_login SET enable_seqscan TO 'off'")
        assert native([*psql,"-U","r_login"],"SHOW enable_seqscan")=="off"
        native(psql,"ALTER ROLE r_login RESET enable_seqscan")
        assert native([*psql,"-U","r_login"],"SHOW enable_seqscan")=="on"
    print(f"PASS: {len(CASES)} persistent setting forms, {2*len(CASES)} original/canonical pg_db_role_setting or SQLSTATE comparisons, two fresh logins on PostgreSQL {version}")

if __name__=="__main__":
    main()
