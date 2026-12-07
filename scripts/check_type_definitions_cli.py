#!/usr/bin/env python3
"""Compare PostgreSQL 16 domain defaults and checks, composite attribute slots and base-type storage."""
import argparse
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection, sql_identifier

PROFILE = "sqlean-pg16-type-definitions-v0.1"
OWNER, READER, ROOT = "type_owner", "type_reader", "sqlean_test"
PATH = "SET search_path=app,later; "
NAMES = ["score","fresh","pair","parcel","fixed","nested","absent","empty","other","mask"]
STORAGE = {"p":"plain","x":"extended","e":"external","m":"main"}
OPS = {"=":"eq","<>":"ne","<":"lt","<=":"le",">":"gt",">=":"ge"}
CASES = [
    ("CREATE DOMAIN score AS integer DEFAULT 7 CONSTRAINT boundary CHECK (VALUE >= 0)", "valid", None),
    ("CREATE DOMAIN score AS integer", "invalid", "42710"),
    ("ALTER DOMAIN app.score SET DEFAULT '42'", "valid", None),
    ("ALTER DOMAIN score SET DEFAULT NULL", "valid", None),
    ("ALTER DOMAIN score DROP DEFAULT", "valid", None),
    ("ALTER DOMAIN score SET NOT NULL", "invalid", "23502",
     "CREATE TABLE app.cells (s app.score); INSERT INTO app.cells VALUES (NULL),(2),(8)"),
    ("ALTER DOMAIN score ADD CONSTRAINT cap CHECK (VALUE < 5)", "invalid", "23514"),
    ("ALTER DOMAIN score ADD CONSTRAINT cap CHECK (VALUE < 5) NOT VALID", "valid", None),
    ("ALTER DOMAIN score VALIDATE CONSTRAINT cap", "invalid", "23514"),
    ("ALTER DOMAIN score VALIDATE CONSTRAINT cap", "valid", None, "DELETE FROM app.cells WHERE s=8"),
    ("ALTER DOMAIN score ADD CONSTRAINT cap CHECK (VALUE = 2)", "invalid", "42710"),
    ("ALTER DOMAIN score DROP CONSTRAINT cap", "valid", None),
    ("ALTER DOMAIN score DROP CONSTRAINT IF EXISTS cap CASCADE", "valid", None),
    ("ALTER DOMAIN score DROP CONSTRAINT cap", "invalid", "42704"),
    ("ALTER DOMAIN score ADD CONSTRAINT missing_value CHECK (VALUE IS NOT NULL) NOT VALID", "valid", None),
    ("ALTER DOMAIN score VALIDATE CONSTRAINT missing_value", "invalid", "23514"),
    ("ALTER DOMAIN score VALIDATE CONSTRAINT missing_value", "valid", None, "DELETE FROM app.cells WHERE s IS NULL"),
    ("ALTER DOMAIN score SET NOT NULL", "valid", None),
    ("ALTER DOMAIN score DROP NOT NULL", "valid", None),
    ("ALTER DOMAIN score SET DEFAULT 1", "invalid", "42501", None, READER),
    ("CREATE DOMAIN fresh AS INTEGER", "invalid", "42501", None, READER),
    ("CREATE DOMAIN fresh AS INTEGER DEFAULT 2 DEFAULT 4", "invalid", "42601"),
    ("CREATE DOMAIN fresh AS INTEGER NULL NOT NULL", "invalid", "42601"),
    ("CREATE DOMAIN fresh AS SMALLINT DEFAULT '12' NOT NULL CONSTRAINT positive CHECK (VALUE > 0)", "valid", None),
    ("CREATE DOMAIN nested AS fresh", "unsupported", None),
    ("CREATE TYPE pair AS (code varchar(4), active boolean)", "valid", None),
    ("CREATE TYPE empty AS ()", "valid", None),
    ("CREATE TYPE absent AS (x int,x text)", "invalid", "42701"),
    ("ALTER TYPE pair ADD ATTRIBUTE ctid integer", "valid", None),
    ("ALTER TYPE pair ADD ATTRIBUTE active boolean", "invalid", "42701"),
    ("ALTER TYPE pair DROP ATTRIBUTE active", "valid", None),
    ("ALTER TYPE pair DROP ATTRIBUTE IF EXISTS active RESTRICT", "valid", None),
    ("ALTER TYPE pair DROP ATTRIBUTE active", "invalid", "42703"),
    ("ALTER TYPE pair ADD ATTRIBUTE active smallint", "valid", None),
    ("ALTER TYPE pair ALTER ATTRIBUTE active SET DATA TYPE boolean CASCADE", "valid", None),
    ("ALTER TYPE pair ALTER ATTRIBUTE code TYPE varchar(8)", "valid", None),
    ("ALTER TYPE pair DROP ATTRIBUTE ctid", "invalid", "42501", None, READER),
    ("ALTER TYPE pair DROP ATTRIBUTE ctid", "valid", None),
    ("ALTER TYPE pair ADD ATTRIBUTE extra text RESTRICT", "unsupported", "2BP01",
     "CREATE TABLE app.typed OF app.pair"),
    ("ALTER TYPE pair ADD ATTRIBUTE extra text CASCADE", "unsupported", None),
    ("ALTER TYPE app.parcel SET (STORAGE=main)", "invalid", "42501"),
    ("ALTER TYPE app.parcel SET (STORAGE=extended)", "valid", None, None, ROOT),
    ("ALTER TYPE app.parcel SET (STORAGE=external)", "valid", None),
    ("ALTER TYPE app.parcel SET (STORAGE=plain)", "invalid", "42P17"),
    ("ALTER TYPE app.fixed SET (STORAGE=extended)", "invalid", "42P17"),
    ("ALTER TYPE app.fixed SET (STORAGE=plain)", "valid", None),
    ("ALTER TYPE app.parcel SET (STORAGE=bad)", "invalid", "22023"),
    ("ALTER TYPE app.parcel SET (STORAGE=main)", "invalid", "42501", None, READER),
    ("ALTER TYPE app.parcel SET (STORAGE=main)", "unsupported", None, "CREATE DOMAIN later.dep AS app.parcel"),
    ("CREATE TYPE later.score AS (z integer)", "valid", None),
    ("ALTER TYPE score ADD ATTRIBUTE after_shadow text", "valid", None),
    ("ALTER DOMAIN score SET DEFAULT 6", "valid", None),
    ("CREATE TYPE later.mask AS (x integer)", "valid", None),
    ("ALTER TYPE mask ADD ATTRIBUTE y integer", "invalid", "42809", "CREATE INDEX mask ON app.cells(s)"),
    ("ALTER DOMAIN absent SET DEFAULT 1", "invalid", "42704"),
]

def bootstrap(db):
    native(db,"""CREATE ROLE type_owner; CREATE ROLE type_reader;
        CREATE SCHEMA app AUTHORIZATION type_owner; CREATE SCHEMA later AUTHORIZATION type_owner;
        GRANT USAGE ON SCHEMA app,later TO PUBLIC;
        CREATE TYPE app.parcel;
        CREATE FUNCTION app.pin(cstring) RETURNS app.parcel LANGUAGE internal IMMUTABLE STRICT AS 'textin';
        CREATE FUNCTION app.pout(app.parcel) RETURNS cstring LANGUAGE internal IMMUTABLE STRICT AS 'textout';
        CREATE TYPE app.parcel (input=app.pin,output=app.pout,internallength=variable,storage=plain);
        ALTER TYPE app.parcel OWNER TO type_owner;
        CREATE TYPE app.fixed;
        CREATE FUNCTION app.fin(cstring) RETURNS app.fixed LANGUAGE internal IMMUTABLE STRICT AS 'int4in';
        CREATE FUNCTION app.fout(app.fixed) RETURNS cstring LANGUAGE internal IMMUTABLE STRICT AS 'int4out';
        CREATE TYPE app.fixed (input=app.fin,output=app.fout,internallength=4,passedbyvalue);
        ALTER TYPE app.fixed OWNER TO type_owner""")

def predicate(src):
    if "IS NOT NULL" in src or "IS NULL" in src:
        return {"isNull":{"negated":"IS NOT NULL" in src}}
    match=re.search(r"VALUE\s*(<=|>=|<>|=|<|>)\s*'?(-?\d+)",src)
    assert match,src
    return {"compare":{"limit":int(match[2]),"op":OPS[match[1]]}}

def snapshot(db, actor):
    def q(sql,as_actor=False):
        return json.loads(native(db,PATH+(f"SET ROLE {actor};" if as_actor else "")+sql))
    state=q("""SELECT json_build_object('actor',current_user,'superuser',rolsuper,
        'ownedRoles',ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE') ORDER BY 1),
        'schemas',ARRAY['pg_catalog','app','later'],'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace
         WHERE nspname IN ('pg_catalog','app','later') AND has_schema_privilege(oid,'USAGE') ORDER BY 1),
        'createSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE nspname IN ('pg_catalog','app','later') AND
         has_schema_privilege(oid,'CREATE') ORDER BY 1),'creationSchema',current_schema,'searchPath',current_schemas(true),
        'builtinUsage',ARRAY(SELECT typname FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace AND
         typname IN ('int2','int4','int8','text','varchar','bool') AND has_type_privilege(oid,'USAGE') ORDER BY 1))
        FROM pg_roles WHERE rolname=current_user""",True)
    state.update(closedNames=NAMES,domains=[],composites=[],bases=[],otherTypes=[])
    types=q("""SELECT json_agg(json_build_object('id',json_build_object('schema',nspname,'name',typname),
        'kind',typtype,'owner',pg_get_userbyid(typowner),'oid',t.oid::bigint,'relation',typrelid::bigint,'relkind',c.relkind,
        'base',typbasetype::bigint,'null',typnotnull,'default',typdefault,'modifier',typtypmod,'storage',typstorage,'length',typlen)
        ORDER BY t.oid) FROM pg_type t JOIN pg_namespace n ON n.oid=typnamespace LEFT JOIN pg_class c ON c.oid=typrelid
        WHERE nspname IN ('app','later')""")
    state["otherRelations"]=q("""SELECT coalesce(json_agg(json_build_object('schema',nspname,'name',relname) ORDER BY c.oid),'[]')
        FROM pg_class c JOIN pg_namespace n ON n.oid=relnamespace WHERE nspname IN ('app','later') AND relkind<>'c' """)
    for t in types:
        id_,oid=t["id"],t["oid"]
        row={"id":id_,"owner":t["owner"]}
        if id_["name"] in ("parcel","fixed"):
            row.update(length=t["length"],storage=STORAGE[t["storage"]],
                noDomains=q(f"SELECT to_json(NOT EXISTS(SELECT FROM pg_type WHERE typbasetype={oid}))"))
            state["bases"].append(row)
        elif t["kind"]=="d" and id_["name"] in ("score","fresh"):
            base=native(db,f"SELECT typname FROM pg_type WHERE oid={t['base']}")
            default=int(native(db,"SELECT "+t["default"])) if t["default"] is not None else None
            row.update(base={"name":base,"collation":None,"modifier":t["modifier"]},notNull=t["null"],defaultValue=default)
            checks=q(f"""SELECT coalesce(json_agg(json_build_object('name',conname,'definition',pg_get_expr(conbin,0),
                'validated',convalidated,'dropClear',NOT EXISTS(SELECT FROM pg_depend WHERE refclassid='pg_constraint'::regclass
                AND refobjid=c.oid)) ORDER BY c.oid),'[]') FROM pg_constraint c WHERE contypid={oid}""")
            for c in checks:
                c["predicate"]=predicate(c.pop("definition"))
            row["constraints"]=checks
            cols=q(f"""SELECT coalesce(json_agg(json_build_object('name',attname,'rel',attrelid::regclass::text)),'[]')
                FROM pg_attribute a JOIN pg_class c ON c.oid=attrelid WHERE atttypid={oid} AND attnum>0 AND NOT attisdropped AND c.relkind='r'""")
            row["values"]=[]
            for col in cols:
                row["values"]+=q(f"SELECT coalesce(json_agg({sql_identifier(col['name'])}::bigint),'[]') FROM {col['rel']}")
            state["domains"].append(row)
        elif t["relkind"]=="c":
            row["slots"]=q(f"""SELECT coalesce(json_agg(CASE WHEN attisdropped THEN NULL ELSE json_build_object('name',attname,
                'type',json_build_object('name',typname,'modifier',atttypmod,'collation',collname)) END ORDER BY attnum),'[]')
                FROM pg_attribute a LEFT JOIN pg_type t ON t.oid=atttypid LEFT JOIN pg_collation co ON co.oid=attcollation
                WHERE attrelid={t['relation']} AND attnum>0""")
            row["independent"]=q(f"""SELECT to_json(NOT EXISTS(SELECT FROM pg_class WHERE reloftype={oid})
                AND NOT EXISTS(SELECT FROM pg_attribute WHERE attnum>0 AND atttypid={oid}))""")
            state["composites"].append(row)
        else:
            state["otherTypes"].append(id_)
    return state

def normalize(state):
    for key in ("otherTypes","otherRelations"):
        state[key].sort(key=lambda i:(i["schema"],i["name"]))
    for key in ("domains","composites","bases"):
        state[key].sort(key=lambda r:(r["id"]["schema"],r["id"]["name"]))
    return state

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    count=0
    with TemporaryDirectory() as tmp:
        schema=Path(tmp)/"types.json"
        for rendered in (False,True):
            with connection(args) as db:
                version=int(native(db,"SHOW server_version_num"))
                assert 160000<=version<170000
                bootstrap(db)
                for case in CASES:
                    source,status,sqlstate=case[:3]
                    setup=case[3] if len(case)>3 else None
                    actor=case[4] if len(case)>4 else OWNER
                    if setup:
                        native(db,PATH+"SET ROLE type_owner;"+setup)
                    before=snapshot(db,actor)
                    schema.write_text(json.dumps({"tables":[],"typeDefinitionState":before}))
                    sql=canonical(source) if rendered else source
                    proc=invoke(["--assurance","contract","--schema",str(schema)],stdin=sql)
                    assert proc.stdout,(sql,proc.stderr)
                    report=json.loads(proc.stdout)
                    assert (report["status"],report["profile"],proc.returncode)==(status,PROFILE,EXIT_CODES[status]),(sql,report)
                    native(db,PATH+f"SET ROLE {actor};"+("BEGIN;" if status=="unsupported" else "")+sql+
                           (";ROLLBACK" if status=="unsupported" else ""),sqlstate)
                    expected=normalize(report["outputTypeDefinitionState"] if status=="valid" else before)
                    after=normalize(snapshot(db,actor))
                    for k in expected:
                        assert expected[k]==after[k],(sql,k,expected[k],after[k])
                    count+=1
    print(f"PASS: {len(CASES)} domain/composite/base-type forms, {count} original/canonical stored definitions, data validation, physical slots, ownership, storage and SQLSTATE comparisons on PostgreSQL {version}")
if __name__=="__main__":
    main()
