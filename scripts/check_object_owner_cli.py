#!/usr/bin/env python3
"""Compare PostgreSQL 16 owner transfers, ACL merges and implicit array owners."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import ROOT, connection


PROFILE = "sqlean-pg16-object-owner-v0.1"
SETUP = """
CREATE ROLE recipient; CREATE ROLE limited; CREATE ROLE unpriv; CREATE ROLE superowner SUPERUSER;
GRANT recipient TO limited WITH SET TRUE;
CREATE SCHEMA app; GRANT USAGE ON SCHEMA app TO PUBLIC;
GRANT CREATE ON SCHEMA app TO recipient, limited;
SET search_path=app,pg_catalog,public;
CREATE TYPE shade AS ENUM ('blue'); CREATE DOMAIN small_id AS int CHECK (VALUE > 0);
CREATE TABLE pairs(a int,b int);
CREATE STATISTICS st ON a,b FROM pairs;
CREATE FUNCTION fun(x integer) RETURNS int RETURN x;
CREATE FUNCTION fun(text) RETURNS text RETURN $1;
REVOKE EXECUTE ON FUNCTION fun(int) FROM PUBLIC;
GRANT EXECUTE ON FUNCTION fun(int) TO recipient,limited WITH GRANT OPTION;
CREATE PROCEDURE p() LANGUAGE SQL AS 'SELECT 1';
CREATE AGGREGATE total(integer) (sfunc=int4pl, stype=integer);
CREATE OPERATOR app.## (LEFTARG=integer,RIGHTARG=integer,FUNCTION=int4pl);
CREATE OPERATOR FAMILY grp USING btree;
CREATE OPERATOR CLASS cls FOR TYPE integer USING btree FAMILY grp AS OPERATOR 1 < (integer,integer);
CREATE COLLATION cc FROM "C";
CREATE CONVERSION cv FOR 'LATIN1' TO 'UTF8' FROM iso8859_1_to_utf8;
CREATE TEXT SEARCH DICTIONARY dict (TEMPLATE=simple);
CREATE TEXT SEARCH CONFIGURATION cfg (COPY=pg_catalog.simple);
CREATE TRUSTED LANGUAGE ownlang HANDLER plpgsql_call_handler;
CREATE FOREIGN DATA WRAPPER w NO HANDLER;
CREATE SERVER remote FOREIGN DATA WRAPPER w;
GRANT USAGE ON FOREIGN DATA WRAPPER w TO recipient;
CREATE PUBLICATION pub; CREATE PUBLICATION allpub FOR ALL TABLES;
CREATE SUBSCRIPTION ownsub CONNECTION 'dbname=postgres' PUBLICATION pub WITH (connect=false);
CREATE FUNCTION on_event() RETURNS event_trigger LANGUAGE plpgsql AS $$BEGIN END$$;
CREATE EVENT TRIGGER ownev ON ddl_command_end EXECUTE FUNCTION on_event();
ALTER EVENT TRIGGER ownev DISABLE;
CREATE COLLATION "between" FROM "C";
CREATE CONVERSION "between" FOR 'LATIN1' TO 'UTF8' FROM iso8859_1_to_utf8;
SELECT lo_create(543210);
CREATE SCHEMA owned_space;
"""

# Each row supplies the PostgreSQL identifiers needed by this fixture. Every
# owner, signature, grant, and dependent array identity comes from the server.
def catalog_row(catalog, name, owner, where, *, ns=None, acl=None, kind="''",
                args="'{}'::oid[]", method="NULL::name", array_oid="NULL::oid",
                implicit="false", row_type="false", wrapper="NULL::name",
                super_pub="false", password="true", oid="o.oid"):
    schema = f"(SELECT nspname FROM pg_namespace WHERE oid=o.{ns})" if ns else "NULL::name"
    grants = "NULL::json" if not acl else f"""CASE WHEN o.{acl} IS NOT NULL THEN
      (SELECT coalesce(json_agg(json_build_object('grantor',pg_get_userbyid(g.grantor),
      'grantee',CASE WHEN g.grantee<>0 THEN pg_get_userbyid(g.grantee) END,
      'privilege',g.privilege_type,'grantable',g.is_grantable) ORDER BY g.grantor,g.grantee,g.privilege_type),'[]')
       FROM aclexplode(o.{acl}) g) END"""
    address = "pg_largeobject" if catalog == "pg_largeobject_metadata" else catalog
    return f"""SELECT json_build_object('catalog','{address}','oid',{oid}::bigint,'schema',{schema},
     'name',{name},'owner',pg_get_userbyid(o.{owner}),'kind',{kind},'args',({args})::bigint[],
     'method',{method},'acl',{grants},'arrayOid',({array_oid})::bigint,'implicitArray',{implicit},
     'relationRow',{row_type},'wrapper',{wrapper},'superPublication',{super_pub},
     'passwordRequired',{password}) AS obj FROM {catalog} o WHERE {where}"""


APP = "='app'::regnamespace"
CATALOGS = [
    catalog_row("pg_proc","proname","proowner","pronamespace"+APP,ns="pronamespace",
                acl="proacl",kind="prokind",args="proargtypes::oid[]"),
    catalog_row("pg_type","typname","typowner","typnamespace"+APP+" OR oid IN (23,25)",ns="typnamespace",
                acl="typacl",kind="typtype",array_oid="nullif(typarray,0)",implicit="typsubscript='array_subscript_handler'::regproc",
                row_type="EXISTS (SELECT FROM pg_class c WHERE c.oid=o.typrelid AND c.relkind<>'c')"),
    catalog_row("pg_operator","oprname","oprowner","oprnamespace"+APP,ns="oprnamespace",args="ARRAY[oprleft,oprright]"),
    catalog_row("pg_opfamily","opfname","opfowner","opfnamespace"+APP,ns="opfnamespace",
                method="(SELECT amname FROM pg_am WHERE oid=opfmethod)"),
    catalog_row("pg_opclass","opcname","opcowner","opcnamespace"+APP,ns="opcnamespace",
                method="(SELECT amname FROM pg_am WHERE oid=opcmethod)"),
    catalog_row("pg_collation","collname","collowner","collnamespace"+APP,ns="collnamespace"),
    catalog_row("pg_conversion","conname","conowner","connamespace"+APP,ns="connamespace"),
    catalog_row("pg_statistic_ext","stxname","stxowner","stxnamespace"+APP,ns="stxnamespace"),
    catalog_row("pg_ts_dict","dictname","dictowner","dictnamespace"+APP,ns="dictnamespace"),
    catalog_row("pg_ts_config","cfgname","cfgowner","cfgnamespace"+APP,ns="cfgnamespace"),
    catalog_row("pg_largeobject_metadata","o.oid::text","lomowner","oid=543210",acl="lomacl"),
    catalog_row("pg_namespace","nspname","nspowner","nspname='owned_space'",acl="nspacl"),
    catalog_row("pg_language","lanname","lanowner","lanname='ownlang'",acl="lanacl"),
    catalog_row("pg_event_trigger","evtname","evtowner","evtname='ownev'"),
    catalog_row("pg_foreign_data_wrapper","fdwname","fdwowner","fdwname='w'",acl="fdwacl"),
    catalog_row("pg_foreign_server","srvname","srvowner","srvname='remote'",acl="srvacl",
                wrapper="(SELECT fdwname FROM pg_foreign_data_wrapper WHERE oid=srvfdw)"),
    catalog_row("pg_publication","pubname","pubowner","pubname IN ('pub','allpub')",super_pub="puballtables"),
    catalog_row("pg_subscription","subname","subowner","subname='ownsub'",password="subpasswordrequired"),
]
OBJECTS = ("SELECT json_agg(obj ORDER BY obj->>'catalog',(obj->>'oid')::bigint) FROM (" +
           " UNION ALL ".join(CATALOGS) + ") objs")
ROLES = """SELECT json_agg(json_build_object('name',rolname,'superuser',rolsuper,
 'inherited',pg_has_role(ACTOR,oid,'USAGE'),'settable',pg_has_role(ACTOR,oid,'SET'),
 'createDatabaseObjects',has_database_privilege(oid,current_database(),'CREATE'),
 'createSchemas',ARRAY(SELECT nspname FROM pg_namespace n WHERE has_schema_privilege(r.oid,n.oid,'CREATE')),
 'useWrappers',ARRAY(SELECT fdwname FROM pg_foreign_data_wrapper w WHERE
    has_foreign_data_wrapper_privilege(r.oid,w.oid,'USAGE'))) ORDER BY rolname) FROM pg_roles r"""
CASES = [
    ("FUNCTION app.fun(IN x int)", "recipient", None, None),
    ("FUNCTION fun(integer)", "recipient", "unpriv", None),
    ("FUNCTION fun(integer)", "limited", "unpriv", "42501"),
    ("FUNCTION fun(text)", "nosuch", None, "42704"), ("FUNCTION fun(text)", "PUBLIC", None, "42704"),
    ("PROCEDURE p()", "recipient", None, None), ("ROUTINE p", "limited", None, None),
    ("AGGREGATE total(integer)", "recipient", None, None),
    ("OPERATOR app.## (integer,integer)", "recipient", None, None),
    ("OPERATOR CLASS cls USING btree", "recipient", None, None),
    ("OPERATOR FAMILY grp USING btree", "recipient", None, None),
    ("COLLATION cc","limited",None,None), ("COLLATION cc","recipient","limited",None),
    ("CONVERSION cv","recipient",None,None), ("STATISTICS st","recipient",None,None),
    ("TYPE shade","recipient",None,None), ("TYPE _shade","recipient",None,"42809"),
    ("DOMAIN shade","recipient",None,"42809"), ("TYPE pairs","SESSION_USER",None,"42809"), ("DOMAIN small_id","recipient",None,None),
    ("TEXT SEARCH DICTIONARY dict","recipient",None,None), ("TEXT SEARCH CONFIGURATION cfg","recipient",None,None),
    ("PROCEDURAL LANGUAGE ownlang","recipient",None,None),
    ("FOREIGN DATA WRAPPER w","recipient",None,"42501"), ("FOREIGN DATA WRAPPER w","superowner",None,None),
    ("COLLATION BETWEEN","recipient",None,None), ("CONVERSION BETWEEN","recipient",None,None),
    ("LARGE OBJECT 1.25","recipient",None,"22P02"), ("LARGE OBJECT -2147483649","recipient",None,"22003"),
    ("FOREIGN DATA WRAPPER w","superowner","limited","42501"),
    ("SERVER remote","limited",None,None), ("SERVER remote","recipient","limited",None),
    ("PUBLICATION pub","recipient",None,None), ("PUBLICATION allpub","limited",None,None),
    ("PUBLICATION allpub","recipient","limited","42501"), ("SUBSCRIPTION ownsub","limited",None,None),
    ("SUBSCRIPTION ownsub","recipient","limited","42501"), ("EVENT TRIGGER ownev","recipient",None,"42501"),
    ("EVENT TRIGGER ownev","superowner",None,None), ("SCHEMA owned_space","limited",None,None),
    ("SCHEMA owned_space","recipient","limited","42501"), ("LARGE OBJECT 543210","recipient",None,None),
]


def ordered(objects):
    for obj in objects:
        if obj["acl"] is not None:
            obj["acl"].sort(key=lambda g:(g["grantor"],g["grantee"] or "",g["privilege"]))
    return objects


def replay(psql, path, render):
    native(psql, SETUP)
    session = native(psql,"SELECT session_user")
    for target, recipient, actor, error in CASES:
        sql = render(f"ALTER {target} OWNER TO {recipient}")
        before = json.loads(native(psql,OBJECTS))
        role = actor or session
        roles = json.loads(native(psql,ROLES.replace("ACTOR",f"'{role}'::name")))
        state = dict(database="postgres",actor=role,sessionUser=session,roles=roles,searchPath=["app","pg_catalog","public"],
                     usableSchemas=["app","pg_catalog","public"],objects=before)
        path.write_text(json.dumps({"tables":[],"objectOwners":state}))
        cmd = invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
        assert cmd.stdout,(sql,cmd.stderr)
        report = json.loads(cmd.stdout)
        expected = "invalid" if error else "valid"
        assert (report["status"],report["profile"],cmd.returncode)==(expected,PROFILE,EXIT_CODES[expected]),(sql,report)
        if error:
            assert report["diagnostic"]["code"]=="postgresql."+error,(sql,report)
        prefix = "SET search_path=app,pg_catalog,public;" + (f"SET ROLE {actor};" if actor else "")
        native(psql,prefix+sql,error)
        actual = ordered(json.loads(native(psql,OBJECTS)))
        predicted = ordered(before if error else report["outputObjectOwners"])
        assert actual==predicted,(sql,[(a,b) for a,b in zip(actual,predicted) if a!=b])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    rows=[json.loads(line) for line in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    sources=[r["raw_sql"] for r in rows if r["grammar_family"]=="AlterOwnerStmt"]
    assert len(sources)==50
    for source in sources:
        assert canonical(canonical(source))==canonical(source),source
    for render in (lambda s:s,canonical):
        with connection(args) as psql, TemporaryDirectory() as d:
            replay(psql,Path(d)/"catalog.json",render)
    print(f"PASS: 50 pinned ALTER OWNER statements and {2*len(CASES)} native owner, ACL and SQLSTATE comparisons")


if __name__=="__main__":
    main()
