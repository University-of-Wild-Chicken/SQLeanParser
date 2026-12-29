#!/usr/bin/env python3
"""Replay local foreign relation creation and PG16 postgres_fdw imports across a private Unix-socket loopback."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_foreign_catalog_cli import options
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-foreign-tables-v0.1"
ROOT, USER = "sqlean_test", "local_reader"
SCHEMAS = ["pg_catalog","app","limited","remaining","plain","emptydest","collision","defaults"]
PREFIX="SET search_path=app; "
LOOP = " FROM SERVER loopback INTO "
CASES = [
    ("CREATE FOREIGN TABLE app.f (k int OPTIONS (column_name 'id') NOT NULL, v varchar(7) OPTIONS (column_name 'label') COLLATE \"C\") SERVER loopback OPTIONS (schema_name 'origin', table_name 'rows')","valid",None),
    ("CREATE FOREIGN TABLE f (k int) SERVER loopback","invalid","42P07"),
    ("CREATE FOREIGN TABLE IF NOT EXISTS f (k int) SERVER absent","valid",None),
    ("CREATE FOREIGN TABLE no_remote (k int) SERVER loopback OPTIONS (schema_name 'missing',table_name 'x')","valid",None),
    ("CREATE FOREIGN TABLE dup (x int,x text) SERVER loopback","invalid","42701"),
    ("CREATE FOREIGN TABLE bad (ctid integer) SERVER loopback","invalid","42701"),
    ("CREATE FOREIGN TABLE bad (x int) SERVER absent","invalid","42704"),
    ("CREATE FOREIGN TABLE bad (x int) SERVER loopback OPTIONS (table_name 'x',table_name 'y')","invalid","42710"),
    ("CREATE FOREIGN TABLE bad (x int) SERVER loopback OPTIONS (fetch_size '10')","unsupported",None),
    ("CREATE FOREIGN TABLE freehand () SERVER handlerless OPTIONS (anything 'a=b')","valid",None),
    ("CREATE FOREIGN TABLE def (n bigint DEFAULT 7 NOT NULL) SERVER handlerless","valid",None),
    ("CREATE FOREIGN TABLE bad (n int) SERVER loopback","invalid","42501",USER),
    ("IMPORT FOREIGN SCHEMA origin"+LOOP+"emptydest","invalid","42501",USER),
    ("IMPORT FOREIGN SCHEMA origin LIMIT TO (rows)"+LOOP+"emptydest","invalid","42704",USER,"GRANT USAGE ON FOREIGN SERVER loopback TO local_reader; GRANT CREATE ON SCHEMA emptydest TO local_reader"),
    ("CREATE FOREIGN TABLE emptydest.localonly (id int) SERVER loopback","valid",None,USER),
    ("IMPORT FOREIGN SCHEMA missing"+LOOP+"plain","invalid","HV00Q"),
    ("IMPORT FOREIGN SCHEMA origin FROM SERVER absent INTO plain","invalid","42704"),
    ("IMPORT FOREIGN SCHEMA origin FROM SERVER handlerless INTO plain","invalid","55000"),
    ("IMPORT FOREIGN SCHEMA origin"+LOOP+"absent","invalid","3F000"),
    ("IMPORT FOREIGN SCHEMA origin LIMIT TO (rows,part_a,no_such)"+LOOP+"limited","valid",None),
    ("IMPORT FOREIGN SCHEMA origin EXCEPT (rows,calculated,part_a)"+LOOP+"remaining","valid",None),
    ("IMPORT FOREIGN SCHEMA origin LIMIT TO (none_here)"+LOOP+"emptydest","valid",None),
    ("IMPORT FOREIGN SCHEMA origin LIMIT TO (rows)"+LOOP+"limited","invalid","42P07"),
    ("IMPORT FOREIGN SCHEMA origin LIMIT TO (calculated)"+LOOP+"defaults","unsupported",None),
    ("IMPORT FOREIGN SCHEMA origin LIMIT TO (rows,calculated)"+LOOP+"defaults OPTIONS (import_generated 'false',import_default 'true')","valid",None),
    ("IMPORT FOREIGN SCHEMA origin"+LOOP+"plain OPTIONS (import_generated 'false',import_not_null 'true',import_not_null 'false',import_collate 'false')","valid",None),
    ("IMPORT FOREIGN SCHEMA origin"+LOOP+"collision OPTIONS (unknown_option '1')","invalid","HV00D"),
    ("IMPORT FOREIGN SCHEMA origin LIMIT TO (rows)"+LOOP+"collision OPTIONS (import_not_null 'broken')","unsupported","42601"),
    ("IMPORT FOREIGN SCHEMA origin LIMIT TO (parent,rows)"+LOOP+"collision","invalid","42P07",ROOT,"CREATE TABLE collision.rows(x int)"),
]

def bootstrap(db):
    # Use the socket supplied by the temporary cluster. The server listens on no TCP interface.
    sock=db[db.index("-h")+1].replace("'","''")
    native(db,"CREATE EXTENSION postgres_fdw; CREATE ROLE local_reader")
    for schema in SCHEMAS[1:]+["origin"]:
        native(db,f"CREATE SCHEMA {schema}; GRANT USAGE ON SCHEMA {schema} TO PUBLIC")
    native(db,f"""CREATE SERVER loopback FOREIGN DATA WRAPPER postgres_fdw OPTIONS (host '{sock}',dbname 'postgres');
        CREATE USER MAPPING FOR sqlean_test SERVER loopback OPTIONS (user 'sqlean_test');
        CREATE FOREIGN DATA WRAPPER bare; CREATE SERVER handlerless FOREIGN DATA WRAPPER bare;
        CREATE TABLE origin.rows (id integer NOT NULL DEFAULT 7,label varchar(7) COLLATE "C");
        INSERT INTO origin.rows VALUES (1,'one'),(2,NULL);
        CREATE TABLE origin.parent (id integer) PARTITION BY RANGE(id);
        CREATE TABLE origin.part_a PARTITION OF origin.parent FOR VALUES FROM (1) TO (10);
        INSERT INTO origin.parent VALUES (4);
        CREATE TABLE origin.calculated (x int,y int GENERATED ALWAYS AS (x+1) STORED);
        CREATE TABLE origin.empty_source ();
        CREATE VIEW origin.v AS SELECT id FROM origin.rows; CREATE MATERIALIZED VIEW origin.mv AS SELECT id FROM origin.rows""")

def snapshot(db,actor,*,prefix=PREFIX,namespaces=SCHEMAS):
    def q(sql,as_actor=False):
        pre=prefix+(f"SET ROLE {actor};" if as_actor else "")
        return json.loads(native(db,pre+sql))
    schemas="("+",".join("'"+n+"'" for n in namespaces)+")"
    f={"actor":actor,"sessionUser":ROOT,"roles":[ROOT,USER],"superuser":actor==ROOT}
    func=lambda id_: f"""(SELECT json_build_array(n.nspname,p.proname) FROM pg_proc p JOIN pg_namespace n
        ON n.oid=p.pronamespace WHERE p.oid={id_})"""
    f["wrappers"]=q(f"""SELECT json_agg(json_build_object('name',fdwname,'owner',pg_get_userbyid(fdwowner),'usage',
        has_foreign_data_wrapper_privilege(current_user,oid,'USAGE'),'handler',{func("fdwhandler")},
        'validator',{func("fdwvalidator")},'options',{options("fdwoptions")}) ORDER BY fdwname) FROM pg_foreign_data_wrapper""",True)
    f["servers"]=q(f"""SELECT json_agg(json_build_object('name',srvname,'owner',pg_get_userbyid(srvowner),'wrapper',fdwname,
        'kind',srvtype,'version',srvversion,'options',{options("srvoptions")},'usage',has_server_privilege(current_user,v.oid,'USAGE'))
        ORDER BY srvname) FROM pg_foreign_server v JOIN pg_foreign_data_wrapper w ON w.oid=srvfdw""",True)
    f["mappings"]=q(f"""SELECT json_agg(json_build_object('role',CASE WHEN umuser<>0 THEN pg_get_userbyid(umuser) END,
        'server',srvname,'options',{options("umoptions")}) ORDER BY srvname,umuser)
        FROM pg_user_mapping JOIN pg_foreign_server v ON umserver=v.oid""")
    ns=q(f"""SELECT json_build_object('creationSchema',current_schema,'namespaces',ARRAY(SELECT nspname FROM pg_namespace
        WHERE nspname IN {schemas} ORDER BY 1),'searchPath',current_schemas(true),'createSchemas',ARRAY(SELECT nspname
        FROM pg_namespace WHERE nspname IN {schemas} AND has_schema_privilege(oid,'CREATE') ORDER BY 1),
        'relations',(SELECT json_agg(json_build_array(nspname,relname) ORDER BY nspname,relname) FROM pg_class
         JOIN pg_namespace ON relnamespace=pg_namespace.oid WHERE nspname IN {schemas}),
        'types',(SELECT json_agg(json_build_array(nspname,typname) ORDER BY nspname,typname) FROM pg_type
         JOIN pg_namespace ON typnamespace=pg_namespace.oid WHERE nspname IN {schemas}))""",True)
    s={"names":ns,"builtinUsage":q("""SELECT json_agg(typname ORDER BY typname) FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace
        AND typname IN ('int2','int4','int8','text','varchar','bool') AND has_type_privilege(current_user,oid,'USAGE')""",True),
        "postgresWrapper":"postgres_fdw","extensionSchema":"public","tables":[],"remotes":[]}
    ext=q("""SELECT json_agg(json_build_array(proname,prosrc,probin) ORDER BY proname) FROM pg_proc WHERE oid IN (
        SELECT objid FROM pg_depend WHERE refclassid='pg_extension'::regclass AND refobjid=(SELECT oid FROM pg_extension WHERE extname='postgres_fdw')
        AND classid='pg_proc'::regclass AND deptype='e') AND proname IN ('postgres_fdw_handler','postgres_fdw_validator')""")
    assert ext==[[x,x,"$libdir/postgres_fdw"] for x in ("postgres_fdw_handler","postgres_fdw_validator")],ext
    def columns(oid,remote):
        fields = ("'defaultSQL',pg_get_expr(adbin,adrelid),'generated',attgenerated<>''" if remote else
            "'defaultValue',CASE WHEN adbin IS NOT NULL THEN regexp_replace(pg_get_expr(adbin,adrelid),'[^0-9-]','','g')::bigint END,"
            f"'options',{options('attfdwoptions')}")
        return q(f"""SELECT coalesce(json_agg(json_build_object('name',attname,'notNull',attnotnull,'type',
            json_build_object('name',t.typname,'modifier',atttypmod,'collation',collname),{fields}) ORDER BY attnum),'[]')
            FROM pg_attribute a JOIN pg_type t ON t.oid=atttypid LEFT JOIN pg_collation co ON co.oid=attcollation
            LEFT JOIN pg_attrdef ad ON adrelid=attrelid AND adnum=attnum WHERE attrelid={oid} AND attnum>0 AND NOT attisdropped""")
    tabs=q(f"""SELECT coalesce(json_agg(json_build_object('oid',c.oid::bigint,'schema',nspname,'name',relname,'server',srvname,
        'owner',pg_get_userbyid(relowner),'options',{options("ftoptions")}) ORDER BY nspname,relname),'[]')
        FROM pg_class c JOIN pg_namespace n ON n.oid=relnamespace JOIN pg_foreign_table ft ON ftrelid=c.oid
        JOIN pg_foreign_server v ON v.oid=ftserver WHERE nspname IN {schemas}""")
    for t in tabs:
        oid=t.pop("oid")
        t["columns"]=columns(oid,False)
        # PostgreSQL records a normal pg_class -> pg_foreign_server dependency for each foreign table.
        assert native(db,f"SELECT EXISTS(SELECT FROM pg_depend WHERE classid='pg_class'::regclass AND objid={oid} AND refclassid='pg_foreign_server'::regclass AND refobjid=(SELECT oid FROM pg_foreign_server WHERE srvname='{t['server']}') AND deptype='n')")=="t"
    s["tables"]=tabs
    remote=q("""SELECT json_agg(json_build_object('oid',oid::bigint,'name',relname,'partition',relispartition) ORDER BY relname)
        FROM pg_class WHERE relnamespace='origin'::regnamespace AND relkind IN ('r','p','m','f','v')""")
    for r in remote:
        r["columns"]=columns(r.pop("oid"),True)
    for remote_schema,tables,present in [("origin",remote,True),("missing",[],False)]:
        s["remotes"].append({"server":"loopback","mappingRole":ROOT,"schema":remote_schema,"present":present,"tables":tables})
    return f,s

def normalize(s):
    s["tables"].sort(key=lambda t:(t["schema"],t["name"]))
    for key in ("relations","types"):
        s["names"][key].sort()
    return s

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    count=0
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"foreign.json"
        for rendered in (False,True):
            with connection(args) as db:
                version=int(native(db,"SHOW server_version_num"))
                assert 160000<=version<170000
                bootstrap(db)
                for case in CASES:
                    source,status,sqlstate=case[:3]
                    actor=case[3] if len(case)>3 else ROOT
                    if len(case)>4:
                        native(db,case[4])
                    f,before=snapshot(db,actor)
                    path.write_text(json.dumps({"tables":[],"foreignState":f,"foreignTableState":before}))
                    sql=canonical(source) if rendered else source
                    proc=invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
                    assert proc.stdout,(sql,proc.stderr)
                    report=json.loads(proc.stdout)
                    assert (report["status"],report["profile"],proc.returncode)==(status,PROFILE,EXIT_CODES[status]),(sql,report.get("diagnostic"),report.get("status"))
                    native(db,PREFIX+f"SET ROLE {actor};"+("BEGIN;" if status=="unsupported" else "")+sql+
                           (";ROLLBACK" if status=="unsupported" else ""),sqlstate)
                    f2,after=snapshot(db,actor)
                    expected=normalize(report["outputForeignTableState"] if status=="valid" else before)
                    assert f==f2,sql
                    after=normalize(after)
                    for key in expected:
                        assert expected[key]==after[key],(sql,key) if key=="names" else (sql,key,expected[key],after[key])
                    count+=1
                assert native(db,"SELECT json_agg(json_build_array(k,v) ORDER BY k) FROM app.f")== '[[1, "one"], [2, null]]'
                assert native(db,"SELECT json_agg(id ORDER BY id) FROM limited.part_a")=="[4]"
                assert native(db,"SELECT json_agg(id ORDER BY id) FROM remaining.v")=="[1, 2]"
    print(f"PASS: {len(CASES)} foreign table/import forms, {count} original/canonical catalog/SQLSTATE comparisons and six loopback result probes on PostgreSQL {version}")
if __name__=="__main__":
    main()
