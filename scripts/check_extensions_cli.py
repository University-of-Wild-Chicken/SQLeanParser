#!/usr/bin/env python3
"""Compare extension catalogs, memberships and initial ACLs on an isolated PostgreSQL 16 installation."""
import argparse
import json
import os
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-extension-v0.1"
EMPTY = "sqlean_empty"
CLOSED = [EMPTY, "access", "sqlean_trusted", "sqlean_complex", "sqlean_absent", "plpgsql"]
CASES = [
    ("ext_owner","CREATE LANGUAGE ACCESS","invalid","0A000"),
    ("ext_owner","CREATE EXTENSION sqlean_absent","invalid","0A000"),
    ("ext_owner","CREATE EXTENSION sqlean_empty VERSION '1' VERSION '2'","invalid","42601"),
    ("ext_owner","CREATE EXTENSION sqlean_empty VERSION '../bad'","invalid","22023"),
    ("ext_owner","CREATE EXTENSION sqlean_empty SCHEMA missing","invalid","3F000"),
    ("ext_owner","CREATE EXTENSION sqlean_empty SCHEMA app VERSION '1'","valid",None),
    ("ext_plain","CREATE EXTENSION IF NOT EXISTS sqlean_empty VERSION '../bad' SCHEMA missing","valid",None),
    ("ext_owner","CREATE EXTENSION sqlean_empty","invalid","42710"),
    ("ext_plain","ALTER EXTENSION sqlean_empty UPDATE","invalid","42501"),
    ("ext_owner","ALTER EXTENSION sqlean_empty UPDATE TO '1'","valid",None),
    ("ext_owner","ALTER EXTENSION sqlean_empty UPDATE TO '2' TO '1'","invalid","42601"),
    ("ext_owner","ALTER EXTENSION sqlean_empty UPDATE TO '9'","invalid","22023"),
    ("ext_owner","ALTER EXTENSION sqlean_empty UPDATE","valid",None),
    ("ext_owner","ALTER EXTENSION sqlean_empty ADD SCHEMA app","invalid","55000"),
    ("ext_owner","ALTER EXTENSION sqlean_empty ADD TABLE app.missing","invalid","42P01"),
    ("ext_owner","ALTER EXTENSION sqlean_empty ADD INDEX app.idx","invalid","42P17"),
    ("ext_owner","ALTER EXTENSION sqlean_empty ADD TABLE app.v","invalid","42809"),
    ("ext_owner","ALTER EXTENSION sqlean_empty ADD TABLE app.neighbor","invalid","42501"),
    ("ext_owner","ALTER EXTENSION sqlean_empty DROP TABLE app.t","invalid","55000"),
    ("ext_owner","ALTER EXTENSION sqlean_empty ADD TABLE app.t","valid",None),
    ("ext_owner","ALTER EXTENSION sqlean_empty ADD TABLE app.t","invalid","55000"),
    ("ext_owner","ALTER EXTENSION sqlean_empty DROP TABLE app.t","valid",None),
    ("ext_owner","ALTER EXTENSION sqlean_empty ADD VIEW v","valid",None),
    ("ext_owner","ALTER EXTENSION sqlean_empty ADD SEQUENCE app.seq","valid",None),
    ("ext_owner","ALTER EXTENSION sqlean_empty ADD SCHEMA elsewhere","valid",None),
    ("ext_owner","ALTER EXTENSION sqlean_empty DROP SCHEMA elsewhere","valid",None),
    ("ext_plain","CREATE EXTENSION sqlean_trusted VERSION '1'","invalid","42501"),
    ("ext_owner","CREATE EXTENSION sqlean_trusted WITH SCHEMA app VERSION '1'","valid",None),
    ("ext_owner","ALTER EXTENSION sqlean_trusted ADD VIEW v","invalid","55000"),
    ("ext_owner","CREATE EXTENSION sqlean_complex","unsupported",None),
    (None,"ALTER EXTENSION sqlean_config DROP TABLE app.cfg","valid",None),
    (None,"CREATE EXTENSION IF NOT EXISTS plpgsql","valid",None),
    (None,"ALTER EXTENSION plpgsql UPDATE","valid",None),
]

def private_binaries(local_bin, work):
    """Mirror the distribution layout so PostgreSQL resolves a private SHAREDIR."""
    source = Path(local_bin).resolve()
    if source.parent.parent.name != "postgresql":
        raise AssertionError(f"Expected the PostgreSQL distribution layout lib/postgresql/16/bin: {source}")
    prefix = source.parents[3]
    share = prefix / "share/postgresql/16"
    dest = work / "usr"
    local = dest / source.relative_to(prefix)
    local.mkdir(parents=True)
    for name in ("postgres","initdb","pg_ctl","psql"):
        try: os.link(source/name,local/name)
        except OSError: shutil.copy2(source/name,local/name)
    (local.parent/"lib").symlink_to(source.parent/"lib",target_is_directory=True)
    target = dest / share.relative_to(prefix)
    target.mkdir(parents=True)
    for file in share.iterdir():
        if file.name != "extension":
            (target/file.name).symlink_to(file,target_is_directory=file.is_dir())
    ext = target/"extension"
    ext.mkdir()
    for file in (share/"extension").iterdir():
        (ext/file.name).symlink_to(file)
    packages=[]
    for name,privileged,trusted,required in [(EMPTY,False,False,[]),("sqlean_trusted",True,True,[EMPTY]),("sqlean_complex",False,False,[])]:
        default="2" if name==EMPTY else "1"
        comment="private replay package"
        text=(f"default_version = '{default}'\ncomment = '{comment}'\nrelocatable = true\n"
              f"superuser = {'true' if privileged else 'false'}\ntrusted = {'true' if trusted else 'false'}\n")
        if required: text+=f"requires = '{','.join(required)}'\n"
        (ext/(name+".control")).write_text(text)
        scripts=[]; controls=[]
        for start,end,sql in [(None,"1","SELECT 1;\n" if name=="sqlean_complex" else "\n\t")]+([("1","2"," \n")] if name==EMPTY else []):
            script=ext/(name+"--"+(start+"--" if start else "")+end+".sql")
            script.write_text(sql)
            scripts.append({"fromVersion":start,"toVersion":end,"source":script.read_text()})
            controls.append({"version":end,"namespaceName":None,"relocatable":True,"superuser":privileged,
                             "trusted":trusted,"requires":required,"comment":comment})
        packages.append({"name":name,"defaultVersion":default,"versions":controls,"scripts":scripts})
    # This package is installed as native setup. Dropping its registered configuration
    # table exercises extconfig/extcondition removal without simulating the setup script.
    (ext/"sqlean_config.control").write_text("default_version='1'\nrelocatable=true\n")
    (ext/"sqlean_config--1.sql").write_text(
        "CREATE TABLE cfg(x int); SELECT pg_catalog.pg_extension_config_dump('cfg','WHERE x > 0');")
    packages.append({"name":"plpgsql","defaultVersion":"1.0","versions":[{"version":"1.0","namespaceName":"pg_catalog",
        "relocatable":False,"superuser":True,"trusted":True,"requires":[],"comment":"PL/pgSQL procedural language"}],
        "scripts":[{"fromVersion":None,"toVersion":"1.0","source":(ext/"plpgsql--1.0.sql").read_text()}]})
    return local,packages

def snapshot(db, packages, role):
    pre=(f"SET ROLE {role}; " if role else "")+"SET search_path=app,public; "
    def q(sql):return json.loads(native(db,pre+sql))
    # Everything except script/control data and declared finite named inventories is observed on the server.
    state=q("""SELECT json_build_object('database',current_database(),'actor',current_user,'superuser',rolsuper,
      'databaseCreate',has_database_privilege(current_database(),'CREATE'),'ownedRoles',(SELECT json_agg(rolname ORDER BY rolname) FROM pg_roles
      WHERE pg_has_role(oid,'USAGE')),'schemas',(SELECT json_agg(nspname ORDER BY nspname) FROM pg_namespace),
      'creationSchema',current_schema(),'usableSchemas',(SELECT json_agg(nspname ORDER BY nspname) FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
      'searchPath',current_schemas(true)) FROM pg_roles WHERE rolname=current_user""")
    state.update(packages=packages,closedPackages=CLOSED,closedObjects=["t","v","seq","neighbor","idx","missing","app","elsewhere","cfg"])
    state["installed"]=q("""SELECT json_agg(json_build_object('name',e.extname,'owner',pg_get_userbyid(e.extowner),
      'schema',e.extnamespace::regnamespace::text,'version',extversion,'relocatable',extrelocatable,'comment',obj_description(e.oid,'pg_extension'),
      'requires',coalesce((SELECT json_agg(t.extname ORDER BY t.extname) FROM pg_depend d JOIN pg_extension t ON t.oid=d.refobjid
        WHERE d.classid='pg_extension'::regclass AND d.objid=e.oid AND d.refclassid='pg_extension'::regclass AND d.deptype='n'),'[]'),
      'config',coalesce((SELECT json_agg(json_build_object('tableOid',o::bigint,'condition',cond) ORDER BY i)
          FROM unnest(extconfig,extcondition) WITH ORDINALITY f(o,cond,i)),'[]')) ORDER BY e.extname) FROM pg_extension e""")
    state["objects"]=q("""WITH objects AS (
      SELECT 'pg_class'::regclass cl,c.oid,relname name,n.nspname ns,relowner owner,relkind kind,relacl acl
       FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace WHERE n.nspname='app'
      UNION ALL SELECT 'pg_namespace'::regclass,n.oid,nspname,NULL,nspowner,NULL,nspacl FROM pg_namespace n
       WHERE nspname IN ('app','elsewhere'))
      SELECT json_agg(json_build_object('object',json_build_object('catalog',cl::text,'oid',o.oid::bigint,'name',name,
        'schema',ns,'owner',pg_get_userbyid(owner),'relkind',kind,'columns',coalesce((SELECT json_agg(json_build_object('name',attname,
        'number',attnum) ORDER BY attnum) FROM pg_attribute WHERE attrelid=o.oid AND cl='pg_class'::regclass AND attnum>0 AND NOT attisdropped),'[]')),
        'extension',(SELECT e.extname FROM pg_depend d JOIN pg_extension e ON e.oid=d.refobjid WHERE d.deptype='e' AND d.classid=cl AND d.objid=o.oid),
        'acl',coalesce((SELECT json_agg(json_build_object('subId',attnum,'items',acl::text[]) ORDER BY attnum) FROM
          (SELECT 0 attnum,o.acl UNION ALL SELECT attnum,attacl FROM pg_attribute WHERE attrelid=o.oid AND cl='pg_class'::regclass AND attnum>0) a
          WHERE acl IS NOT NULL),'[]'),'initialAcl',coalesce((SELECT json_agg(json_build_object('subId',objsubid,'items',initprivs::text[]) ORDER BY objsubid)
          FROM pg_init_privs WHERE classoid=cl AND objoid=o.oid AND privtype='e'),'[]')) ORDER BY name) FROM objects o""")
    return state

def normalize(state):
    state["installed"].sort(key=lambda e:e["name"])
    return state

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--local-bin",required=True);args=parser.parse_args()
    checked=0
    with TemporaryDirectory() as directory:
        base=Path(directory);binpath,packages=private_binaries(args.local_bin,base)
        schema=base/"state.json"
        for pretty in (False,True):
            with connection(SimpleNamespace(local_bin=binpath)) as db:
                version=int(native(db,"SHOW server_version_num"));assert 160000<=version<170000
                assert native(db,"SELECT default_version FROM pg_available_extensions WHERE name='sqlean_empty'")=="2"
                native(db,"CREATE ROLE ext_owner; CREATE ROLE ext_plain; CREATE SCHEMA app AUTHORIZATION ext_owner; CREATE SCHEMA elsewhere AUTHORIZATION ext_owner; GRANT CREATE ON DATABASE postgres TO ext_owner; GRANT USAGE ON SCHEMA app TO PUBLIC; SET ROLE ext_owner; CREATE TABLE app.t(x int); CREATE INDEX idx ON app.t(x); CREATE VIEW app.v AS SELECT 1; CREATE SEQUENCE app.seq; GRANT SELECT ON app.t TO ext_plain; GRANT UPDATE(x) ON app.t TO ext_plain; RESET ROLE; CREATE TABLE app.neighbor(x int); CREATE EXTENSION sqlean_config SCHEMA app")
                for actor,sql,status,sqlstate in CASES:
                    source=canonical(sql) if pretty else sql
                    before=snapshot(db,packages,actor)
                    schema.write_text(json.dumps({"tables":[],"extensionState":before}))
                    proc=invoke(["--assurance","contract","--schema",str(schema)],stdin=source)
                    assert proc.stdout,(source,proc.stderr)
                    report=json.loads(proc.stdout)
                    assert (report["status"],report["profile"],proc.returncode)==(status,PROFILE,EXIT_CODES[status]),(source,report)
                    prefix=(f"SET ROLE {actor};" if actor else "")+"SET search_path=app,public;"
                    native(db,prefix+("BEGIN;" if status=="unsupported" else "")+source+(";ROLLBACK" if status=="unsupported" else ""),sqlstate)
                    expected=report["outputExtensionState"] if status=="valid" else before
                    after=snapshot(db,packages,actor)
                    for key in normalize(expected):
                        assert expected[key]==normalize(after)[key],(source,key,expected[key],after[key])
                    checked+=1
    print(f"PASS: {len(CASES)} extension forms; {checked} original/canonical catalog, membership, ACL or SQLSTATE comparisons on PostgreSQL {version}")

if __name__=="__main__": main()
