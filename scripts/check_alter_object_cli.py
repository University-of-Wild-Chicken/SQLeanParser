#!/usr/bin/env python3
"""Compare PostgreSQL 16 SET SCHEMA and auto-extension dependency transitions by object address."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
import json
from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native

PROFILE = "sqlean-pg16-object-schema-dependencies-v0.1"
SETUP = """
CREATE ROLE mover; CREATE ROLE observer;
CREATE SCHEMA a AUTHORIZATION mover; CREATE SCHEMA b; CREATE SCHEMA c;
GRANT USAGE ON SCHEMA a,b,c TO observer,mover; GRANT CREATE ON SCHEMA b TO mover;
CREATE TABLE a.t(id serial PRIMARY KEY, v integer CHECK(v>0));
ALTER TABLE a.t OWNER TO mover;
CREATE INDEX t_second ON a.t(v);
CREATE VIEW a.v AS SELECT v FROM a.t;
CREATE MATERIALIZED VIEW a.m AS SELECT v FROM a.t;
CREATE INDEX m_idx ON a.m(v);
CREATE SEQUENCE a.s;
CREATE FUNCTION a.f(int) RETURNS int LANGUAGE SQL AS 'SELECT $1';
CREATE FUNCTION a.f(text) RETURNS text LANGUAGE SQL AS 'SELECT $1';
CREATE FUNCTION a.no() RETURNS int LANGUAGE SQL AS 'SELECT 1';
CREATE FUNCTION a.authorization() RETURNS int RETURN 1;
CREATE FUNCTION a.g() RETURNS trigger LANGUAGE plpgsql AS 'BEGIN RETURN NEW; END';
CREATE PROCEDURE a.p() LANGUAGE plpgsql AS 'BEGIN END';
CREATE TRIGGER check_t BEFORE INSERT ON a.t FOR EACH ROW EXECUTE FUNCTION a.g();
CREATE TABLE c.t(id int);
CREATE FUNCTION c.f(int) RETURNS int LANGUAGE SQL AS 'SELECT $1';
CREATE TYPE c.v AS ENUM ('busy');
"""
# The array parent is projected through its composite element type. Trigger and
# constraint namespace/owner fields are observed through their owning relation.
CATALOG = """
WITH rels AS (
 SELECT cl.oid,cl.relkind,cl.relname AS name,n.nspname AS ns,cl.relowner,cl.reltype
 FROM pg_class cl JOIN pg_namespace n ON n.oid=cl.relnamespace
 WHERE n.nspname IN ('a','b','c') AND cl.relkind IN ('r','i','S','v','m')),
 objs(kind,oid,ns,name,owner,parent,args) AS (
 SELECT CASE x.relkind WHEN 'r' THEN 'table' WHEN 'v' THEN 'view' WHEN 'm' THEN 'materializedView'
    WHEN 'S' THEN 'sequence' WHEN 'i' THEN 'index' END, x.oid,x.ns,x.name,x.relowner,
    CASE x.relkind WHEN 'i' THEN (SELECT indrelid FROM pg_index WHERE indexrelid=x.oid)
      WHEN 'S' THEN (SELECT refobjid FROM pg_depend WHERE classid='pg_class'::regclass AND objid=x.oid
                    AND refclassid='pg_class'::regclass AND deptype IN ('a','i') LIMIT 1) END, ARRAY[]::text[] FROM rels x
 UNION ALL SELECT 'function',p.oid,n.nspname,p.proname,p.proowner,NULL,
   ARRAY(SELECT format_type(t,NULL) FROM unnest(p.proargtypes) t) FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
   WHERE n.nspname IN ('a','b','c') AND p.prokind='f'
 UNION ALL SELECT 'procedure',p.oid,n.nspname,p.proname,p.proowner,NULL,ARRAY[]::text[] FROM pg_proc p
   JOIN pg_namespace n ON n.oid=p.pronamespace WHERE n.nspname IN ('a','b','c') AND p.prokind='p'
 UNION ALL SELECT 'rowType',t.oid,n.nspname,t.typname,t.typowner,r.oid,ARRAY[]::text[] FROM pg_type t
   JOIN rels r ON t.oid=r.reltype JOIN pg_namespace n ON n.oid=t.typnamespace
 UNION ALL SELECT 'arrayType',t.oid,n.nspname,t.typname,t.typowner,r.oid,ARRAY[]::text[] FROM pg_type elem
   JOIN rels r ON r.reltype=elem.oid JOIN pg_type t ON t.oid=elem.typarray JOIN pg_namespace n ON n.oid=t.typnamespace
 UNION ALL SELECT 'otherType',t.oid,n.nspname,t.typname,t.typowner,NULL,ARRAY[]::text[] FROM pg_type t
   JOIN pg_namespace n ON n.oid=t.typnamespace WHERE t.typtype='e' AND n.nspname IN ('a','b','c')
 UNION ALL SELECT 'trigger',t.oid,r.ns,t.tgname,r.relowner,r.oid,ARRAY[]::text[] FROM pg_trigger t
   JOIN rels r ON r.oid=t.tgrelid WHERE NOT t.tgisinternal
 UNION ALL SELECT 'constraint',k.oid,n.nspname,k.conname,r.relowner,r.oid,ARRAY[]::text[] FROM pg_constraint k
   JOIN rels r ON r.oid=k.conrelid JOIN pg_namespace n ON n.oid=k.connamespace)
SELECT json_build_object('objects',(SELECT json_agg(json_build_object('kind',kind,'oid',oid::int,
  'schema',ns,'name',name,'owner',pg_get_userbyid(owner),'parent',parent::int,'arguments',args)) FROM objs),
  'dependencies',(SELECT coalesce(json_agg(json_build_object('catalog',d.classid::regclass::text,'oid',d.objid::int,
    'extensionName',x.extname)), '[]') FROM pg_depend d JOIN pg_extension x ON x.oid=d.refobjid
    WHERE d.refclassid='pg_extension'::regclass AND d.deptype='x' AND d.objid IN (SELECT oid FROM objs)))
"""
CASES = [
    ("sqlean_test","ALTER FUNCTION AUTHORIZATION DEPENDS ON EXTENSION plpgsql","valid",None,None),
    ("sqlean_test", "ALTER TABLE ONLY (a.t) SET SCHEMA b", "valid", None, None),
    ("sqlean_test", "ALTER TABLE a.t * SET SCHEMA a", "valid", None, None),
    ("mover", "ALTER TABLE a.t SET SCHEMA b", "valid", None, None),
    ("sqlean_test", "ALTER MATERIALIZED VIEW a.m SET SCHEMA b", "valid", None, None),
    ("sqlean_test", "ALTER VIEW a.v SET SCHEMA b", "valid", None, None),
    ("sqlean_test", "ALTER SEQUENCE a.s SET SCHEMA b", "valid", None, None),
    ("observer", "ALTER TABLE IF EXISTS absent SET SCHEMA no_such_schema", "valid", None, None),
    ("sqlean_test", "ALTER ROUTINE a.f(integer) SET SCHEMA b", "valid", None, None),
    ("sqlean_test", "ALTER PROCEDURE a.p SET SCHEMA b", "valid", None, None),
    ("sqlean_test", "ALTER FUNCTION a.f(integer) SET SCHEMA c", "invalid", "postgresql.42723", "42723"),
    ("sqlean_test", "ALTER TABLE a.t SET SCHEMA c", "invalid", "postgresql.42P07", "42P07"),
    ("sqlean_test", "ALTER VIEW a.v SET SCHEMA c", "invalid", "postgresql.42710", "42710"),
    ("mover", "ALTER TABLE a.t SET SCHEMA c", "invalid", "postgresql.42501", "42501"),
    ("observer", "ALTER TABLE a.t SET SCHEMA b", "invalid", "postgresql.42501", "42501"),
    ("sqlean_test", "ALTER SEQUENCE a.t_id_seq SET SCHEMA b", "invalid", "postgresql.0A000", "0A000"),
    ("sqlean_test", "ALTER VIEW a.t SET SCHEMA b", "invalid", "postgresql.42809", "42809"),
    ("sqlean_test", "ALTER TABLE a.t SET SCHEMA no_such_schema", "invalid", "postgresql.3F000", "3F000"),
    ("sqlean_test", "ALTER FUNCTION a.f(text) DEPENDS ON EXTENSION plpgsql", "valid", None, None),
    ("sqlean_test", "ALTER FUNCTION a.no DEPENDS ON EXTENSION plpgsql", "valid", None, None),
    ("sqlean_test", "ALTER FUNCTION a.no NO DEPENDS ON EXTENSION plpgsql", "valid", None, None),
    ("sqlean_test", "ALTER PROCEDURE a.p() DEPENDS ON EXTENSION plpgsql", "valid", None, None),
    ("sqlean_test", "ALTER ROUTINE a.p() NO DEPENDS ON EXTENSION plpgsql", "valid", None, None),
    ("mover", "ALTER INDEX a.t_second DEPENDS ON EXTENSION plpgsql", "valid", None, None),
    ("mover", "ALTER TRIGGER check_t ON a.t DEPENDS ON EXTENSION plpgsql", "valid", None, None),
    ("sqlean_test", "ALTER MATERIALIZED VIEW a.m DEPENDS ON EXTENSION plpgsql", "valid", None, None),
    ("sqlean_test", "ALTER INDEX a.t_second DEPENDS ON EXTENSION absent", "invalid", "postgresql.42704", "42704"),
    ("observer", "ALTER TRIGGER check_t ON a.t DEPENDS ON EXTENSION plpgsql", "invalid", "postgresql.42501", "42501"),
    ("sqlean_test", "ALTER TRIGGER missing ON a.t DEPENDS ON EXTENSION plpgsql", "invalid", "alter_object.trigger", "42704"),
    ("sqlean_test", "ALTER INDEX a.t DEPENDS ON EXTENSION plpgsql", "invalid", "postgresql.42809", "42809"),
    ("sqlean_test", "ALTER PROCEDURE a.f(int) DEPENDS ON EXTENSION plpgsql", "invalid", "postgresql.42809", "42809"),
]


def sample(pg, actor, sql=""):
    return json.loads(native(pg, f"BEGIN; SET ROLE {actor}; SET search_path=a,b,c; {sql}; RESET ROLE; "
                                 f"SET search_path=pg_catalog; {CATALOG}; ROLLBACK;"))


def fixture(pg, actor):
    return {**sample(pg,actor), "database":"postgres","actor":actor,"ownedRoles":[actor],
            "schemas":["a","b","c"],"superuser":actor=="sqlean_test","usable":["a","b","c"],
            "writable":{"sqlean_test":["a","b","c"],"mover":["a","b"],"observer":[]}[actor],
            "searchPath":["a","b","c"],"extensions":["plpgsql"]}


def check(path, sql, status="valid", code=None, tier="contract"):
    r = invoke(["--assurance",tier,"--schema",str(path)],stdin=sql)
    d = json.loads(r.stdout)
    assert (r.returncode,d["status"],d["profile"]) == (EXIT_CODES[status],status,PROFILE), (sql,d)
    if code:
        assert d["diagnostic"]["code"] == code, (sql,d)
    return d


def compare(actual, predicted):
    for field in ("objects","dependencies"):
        ordered = lambda d: sorted(d[field],key=lambda x:json.dumps(x,sort_keys=True))
        assert ordered(actual) == ordered(predicted), (field, ordered(actual), ordered(predicted))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as tmp:
        assert int(native(pg,"SHOW server_version_num")) // 10000 == 16
        native(pg,SETUP)
        path=Path(tmp)/"state.json"
        for actor,sql,status,code,native_code in CASES:
            path.write_text(json.dumps({"tables":[],"alterObjectState":fixture(pg,actor)}))
            text=canonical(sql)
            assert canonical(text)==text
            for spelling in (sql,text):
                d=check(path,spelling,status,code)
                if native_code:
                    native(pg,f"BEGIN; SET ROLE {actor}; SET search_path=a,b,c; {spelling};",native_code)
                else:
                    compare(sample(pg,actor,spelling),d["outputAlterObjectState"])
        # A dependent object can repeat ADD, move while retaining its edge, then detach twice.
        sqls=["ALTER MATERIALIZED VIEW a.m DEPENDS ON EXTENSION plpgsql"]*2+[
            "ALTER MATERIALIZED VIEW a.m SET SCHEMA b"]+["ALTER MATERIALIZED VIEW b.m NO DEPENDS ON EXTENSION plpgsql"]*2
        for sql in sqls:
            path.write_text(json.dumps({"tables":[],"alterObjectState":fixture(pg,"sqlean_test")}))
            d=check(path,sql)
            native(pg,sql)
            compare(sample(pg,"sqlean_test"),d["outputAlterObjectState"])
        check(path,"ALTER MATERIALIZED VIEW b.m NO DEPENDS ON EXTENSION plpgsql","checked",tier="checked")
        for sql in [CASES[0][1],CASES[17][1]]:
            r=invoke(["--render-assurance","sqlite"],stdin=sql)
            assert r.returncode and json.loads(r.stdout)["status"]!="rendered"
    print(f"Passed {len(CASES)} original/canonical ALTER object pairs and five OID-preserving successor transitions.")


if __name__=="__main__":
    main()
