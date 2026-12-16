#!/usr/bin/env python3
"""Compare catalog-object and member renames against PostgreSQL 16 catalogs by OID."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_object_owner_cli import APP, CATALOGS, ROLES, SETUP, catalog_row
from check_postgresql_cli import ROOT, connection
from check_postgresql_grammar_cli import run_batch

PROFILE = "sqlean-pg16-rename-v0.1"
SEARCH = "SET search_path=app,pg_catalog,public;"
EXTRA = """
CREATE TABLE items(i integer PRIMARY KEY, x int CONSTRAINT x_valid CHECK(x>0));
CREATE VIEW itemview AS SELECT x FROM items;
CREATE MATERIALIZED VIEW itemmv AS SELECT x FROM items;
CREATE SEQUENCE seq;
CREATE FOREIGN TABLE ft(i int) SERVER remote;
CREATE FUNCTION tr() RETURNS trigger LANGUAGE plpgsql AS $$BEGIN RETURN NEW; END$$;
CREATE TRIGGER trg BEFORE INSERT ON items FOR EACH ROW EXECUTE FUNCTION tr();
CREATE RULE rule1 AS ON DELETE TO items DO ALSO NOTIFY del;
CREATE POLICY pol ON items USING(true);
CREATE TYPE pair_type AS (a int,b int);
ALTER DOMAIN small_id ADD CONSTRAINT dom_ok CHECK(VALUE<>0);
CREATE TEXT SEARCH PARSER prs (START=prsd_start, GETTOKEN=prsd_nexttoken,
  END=prsd_end, LEXTYPES=prsd_lextype, HEADLINE=prsd_headline);
CREATE TEXT SEARCH TEMPLATE tmpl (LEXIZE=dsimple_lexize);
CREATE PROCEDURE mixed(IN i integer, OUT response text) LANGUAGE sql AS 'SELECT i::text';
CREATE PROCEDURE mixed(IN i integer, IN msg text) LANGUAGE sql AS 'SELECT 1';
CREATE AGGREGATE my_rank(VARIADIC "any" ORDER BY VARIADIC "any") (
 stype=internal, sfunc=ordered_set_transition_multi, finalfunc=rank_final, finalfunc_extra=true, hypothetical);
CREATE TABLE ancestor(base int CONSTRAINT valid_base CHECK(base>0));
CREATE TABLE left_child() INHERITS(ancestor);
CREATE TABLE right_child() INHERITS(ancestor);
CREATE TABLE diamond() INHERITS(left_child,right_child);
CREATE TABLE limited_item(i integer);
ALTER TABLE limited_item OWNER TO limited;
REVOKE CREATE ON SCHEMA app FROM limited,recipient;
"""
# Use the address of each original row for all post-state reads. Rows selected
# by their previous spelling would disappear on a successful rename.
OBJECT_QUERIES = [*(q.replace("oid IN (23,25)", "oid IN (23,25,2276)") for q in CATALOGS),
    catalog_row("pg_class", "relname", "relowner", "relnamespace"+APP,
                ns="relnamespace", kind="relkind")]
for cat, prefix in (("pg_ts_parser","prs"),("pg_ts_template","tmpl")):
    q = catalog_row(cat, prefix+"name", "unused", prefix+"namespace"+APP, ns=prefix+"namespace")
    OBJECT_QUERIES.append(q.replace("pg_get_userbyid(o.unused)", "session_user"))

RELATIONS = """SELECT coalesce(json_agg(json_build_object('oid',c.oid::bigint,
  'rowType',nullif(c.reltype,0)::bigint,'systemProtected',false,
  'parents',ARRAY(SELECT inhparent::bigint FROM pg_inherits WHERE inhrelid=c.oid ORDER BY inhseqno),
  'typed',c.reloftype<>0,'typedDependents',EXISTS(SELECT FROM pg_class t WHERE t.reloftype=c.reltype AND c.reltype<>0))
  ORDER BY c.oid),'[]') FROM pg_class c WHERE c.relnamespace='app'::regnamespace"""
MEMBERS = """SELECT coalesce(json_agg(json_build_object('catalog',cat,'oid',id::bigint,'subId',subid,
  'parentCatalog',pc,'parent',par::bigint,'name',n,'inheritedCount',inh,'inheritable',recurse,'index',idx::bigint)
  ORDER BY cat,id,subid),'[]') FROM (
  SELECT 'pg_class' cat, attrelid id,attnum subid,'pg_class' pc,attrelid par,attname n,attinhcount inh,false recurse,NULL::oid idx
    FROM pg_attribute WHERE attnum>0 AND NOT attisdropped AND attrelid IN (CLASSES)
  UNION ALL SELECT 'pg_constraint',oid,0,CASE WHEN contypid<>0 THEN 'pg_type' ELSE 'pg_class' END,
    coalesce(nullif(contypid,0),conrelid),conname,coninhcount,contype='c' AND NOT connoinherit,CASE WHEN contype IN ('p','u','x') THEN nullif(conindid,0) END
    FROM pg_constraint WHERE conrelid IN (CLASSES) OR contypid IN (TYPES)
  UNION ALL SELECT 'pg_trigger',oid,0,'pg_class',tgrelid,tgname,(tgparentid<>0)::int,false,NULL FROM pg_trigger WHERE tgrelid IN (CLASSES)
  UNION ALL SELECT 'pg_policy',oid,0,'pg_class',polrelid,polname,0,false,NULL FROM pg_policy WHERE polrelid IN (CLASSES)
  UNION ALL SELECT 'pg_rewrite',oid,0,'pg_class',ev_class,rulename,0,false,NULL FROM pg_rewrite WHERE ev_class IN (CLASSES)
  ) items"""

# Each test starts in the same database state. The oracle observes positive
# transactions before rolling back and verifies the SQLSTATE for errors.
CASES = [
    ("FUNCTION fun(IN x integer) RENAME TO new_fun", None),
    ("FUNCTION f(numeric(5,'2')) RENAME TO g", None),
    ("ROUTINE app.f(IN x numeric(5,'2')) RENAME TO g", None),
    ("FUNCTION f(numeric(5,1+1)) RENAME TO g", "42601"),
    ("FUNCTION f(numeric(0,'2')) RENAME TO g", "22023"),
    ("FUNCTION fun(text) RENAME TO fun", "42723"),
    ("PROCEDURE p() RENAME TO new_p", None),
    ("PROCEDURE mixed(IN i int,OUT answer text) RENAME TO returned", None),
    ("ROUTINE mixed(IN int,IN text) RENAME TO two_inputs", None),
    ("PROCEDURE mixed(int,text) RENAME TO ambiguous_proc", "42725"),
    ("ROUTINE mixed RENAME TO ambiguous_proc", "42725"),
    ('AGGREGATE my_rank(VARIADIC "any" ORDER BY VARIADIC "any") RENAME TO test_rank', None),
    ("FUNCTION p() RENAME TO wrong_kind", "42809"),
    ("FUNCTION p RENAME TO wrong_kind", "42883"),
    ("ROUTINE p RENAME TO new_p", None),
    ("AGGREGATE total(integer) RENAME TO new_total", None),
    ("DOMAIN small_id RENAME TO small_new", None),
    ("DOMAIN shade RENAME TO new_name", "42809"),
    ("TYPE shade RENAME TO new_type", None),
    ("TYPE pairs RENAME TO new_type", "42809"),
    ("TYPE _shade RENAME TO new_type", "42809"),
    ("TYPE pair_type RENAME TO new_pair", None),
    ("TYPE pair_type RENAME ATTRIBUTE a TO other CASCADE", None),
    ("DOMAIN small_id RENAME CONSTRAINT dom_ok TO dom_new", None),
    ("DOMAIN small_id RENAME CONSTRAINT missing TO dom_new", "42704"),
    ("TABLE items RENAME TO renamed", None),
    ("TABLE app.items RENAME TO renamed", None),
    ("TABLE ONLY (app.items) RENAME CONSTRAINT items_pkey TO new_pkey", None),
    ("TABLE app.items RENAME TO pairs", "42P07"),
    ("TABLE items RENAME COLUMN x TO y", None),
    ("TABLE app.items * RENAME COLUMN x TO i", "42701"),
    ("TABLE ancestor * RENAME COLUMN base TO renamed_base", None),
    ("TABLE ONLY ancestor RENAME COLUMN base TO renamed_base", "42P16"),
    ("TABLE app.left_child RENAME COLUMN base TO renamed_base", "42P16"),
    ("TABLE ancestor RENAME CONSTRAINT valid_base TO renamed_check", None),
    ("TABLE ONLY ancestor RENAME CONSTRAINT valid_base TO renamed_check", "42P16"),
    ("TABLE IF EXISTS absent RENAME x TO y", None),
    ("VIEW itemview RENAME x TO y", None),
    ("VIEW items RENAME TO new_view", "42809"),
    ("MATERIALIZED VIEW itemmv RENAME TO mapped", None),
    ("MATERIALIZED VIEW itemmv RENAME COLUMN x TO z", None),
    ("INDEX app.items_pkey RENAME TO new_key", None),
    ("INDEX IF EXISTS absent RENAME TO whatever", None),
    ("SEQUENCE seq RENAME TO new_seq", None),
    ("FOREIGN TABLE ft RENAME i TO j", None),
    ("FOREIGN TABLE ft RENAME TO renamed_ft", None),
    ("TRIGGER trg ON items RENAME TO new_trg", None),
    ("TRIGGER missing ON items RENAME TO x", "42704"),
    ("POLICY pol ON items RENAME TO new_pol", None),
    ("POLICY pol ON items RENAME TO pol", "42710"),
    ("POLICY IF EXISTS missing ON items RENAME TO x", "42704"),
    ("POLICY IF EXISTS missing ON items RENAME TO pol", "42710"),
    ("POLICY IF EXISTS x ON missing RENAME TO y", "42P01"),
    ("RULE rule1 ON items RENAME TO new_rule", None),
    ('RULE "_RETURN" ON itemview RENAME TO changed_rule', "42P17"),
    ("SCHEMA owned_space RENAME TO new_space", None),
    ("SCHEMA owned_space RENAME TO owned_space", "42P06"),
    ("COLLATION cc RENAME TO new_cc", None),
    ("CONVERSION cv RENAME TO new_cv", None),
    ("STATISTICS st RENAME TO new_st", None),
    ("LANGUAGE ownlang RENAME TO new_lang", None),
    ("PUBLICATION pub RENAME TO new_pub", None),
    ("SUBSCRIPTION ownsub RENAME TO new_sub", None),
    ("FOREIGN DATA WRAPPER w RENAME TO new_w", None),
    ("SERVER remote RENAME TO new_server", None),
    ("EVENT TRIGGER ownev RENAME TO new_ev", None),
    ("OPERATOR CLASS cls USING btree RENAME TO new_cls", None),
    ("OPERATOR FAMILY grp USING btree RENAME TO new_grp", None),
    ("TEXT SEARCH CONFIGURATION cfg RENAME TO new_cfg", None),
    ("TEXT SEARCH DICTIONARY dict RENAME TO new_dict", None),
    ("TEXT SEARCH PARSER prs RENAME TO new_prs", None),
    ("TEXT SEARCH TEMPLATE tmpl RENAME TO new_tmpl", None),
    ("ROLE none RENAME TO x", "42939"),
    ("AGGREGATE total(OUT int) RENAME TO x", "0A000"),
    ('AGGREGATE my_rank(VARIADIC "any" ORDER BY int) RENAME TO x', "0A000"),
    ("ROLE CURRENT_ROLE RENAME TO CURRENT_ROLE", "42939"),
    ("USER CURRENT_USER RENAME TO x", "42939"),
    ("GROUP x RENAME TO SESSION_USER", "42939"),
]
LIMITED = [
    ("TABLE app.items RENAME TO new_item", "42501"),
    ("TABLE limited_item RENAME TO new_item", "42501"),
    ("TABLE limited_item RENAME i TO j", None),
    ("TEXT SEARCH PARSER prs RENAME TO new_prs", "42501"),
    ("SUBSCRIPTION ownsub RENAME TO new_sub", "42501"),
]


def registry():
    rows = list(map(json.loads, (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()))
    originals = [r for r in rows if r["grammar_family"] == "RenameStmt"]
    assert len(originals) == 50 and all(r["raw_sql"] == r["sql"] for r in originals)
    witnesses = [r for r in map(json.loads, (ROOT/"fixtures/postgresql_grammar/production_witnesses.jsonl").read_text().splitlines())
                 if r["mode"] == "default" and r["sql"].lstrip().upper().startswith("ALTER") and "RENAME" in r["sql"]]
    generated = [r for r, tree in zip(witnesses, run_batch(witnesses)) if "RenameStmt" in tree.get("statementFamilies", [])]
    assert len(generated) == 55
    for row in originals + generated:
        sql = row["sql"]
        assert canonical(canonical(sql)) == canonical(sql), sql


def objects_sql(queries):
    return "SELECT json_agg(obj ORDER BY obj->>'catalog',(obj->>'oid')::bigint) FROM (" + " UNION ALL ".join(queries) + ") objs"


def stable_queries(rows):
    queries = []
    for q in OBJECT_QUERIES:
        base, _ = q.rsplit(" WHERE ", 1)
        source = base.split(" FROM ")[-1].split()[0]
        cat = "pg_largeobject" if source == "pg_largeobject_metadata" else source
        ids = ",".join(str(r["oid"]) for r in rows if r["catalog"] == cat) or "0"
        queries.append(base + f" WHERE o.oid IN ({ids})")
    return objects_sql(queries)


def replay(psql, path):
    session = native(psql, "SELECT session_user")
    queries = [q.replace("23,25,2276", "23,25,2276,1700") for q in OBJECT_QUERIES]
    objects = json.loads(native(psql, objects_sql(queries)))
    rels = json.loads(native(psql, RELATIONS))
    members_sql = MEMBERS
    for key, cat in (("CLASSES","pg_class"),("TYPES","pg_type")):
        members_sql = members_sql.replace(key, ",".join(str(o["oid"]) for o in objects if o["catalog"] == cat))
    members = json.loads(native(psql, members_sql))
    proc_ids = ",".join(str(o["oid"]) for o in objects if o["catalog"] == "pg_proc")
    signatures = json.loads(native(psql, "SELECT json_agg(json_build_object('oid',oid::bigint,'allArgs',"
        "coalesce(proallargtypes,proargtypes::oid[])::bigint[])) FROM pg_proc WHERE oid IN (" + proc_ids + ")"))
    after_sql = stable_queries(objects)
    for role, cases in ((session,CASES),("limited",LIMITED)):
        roles = json.loads(native(psql, ROLES.replace("ACTOR", f"'{role}'::name")))
        state = dict(database="postgres",actor=role,sessionUser=session,roles=roles,
                     searchPath=["app","pg_catalog","public"],usableSchemas=["app","pg_catalog","public"],objects=objects)
        path.write_text(json.dumps({"tables":[], "renameState":{"owners":state,"relations":rels,"members":members,"signatures":signatures}}))
        for body, code in cases:
            source = "ALTER " + body
            for sql in (source, canonical(source)):
                result = invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
                report = json.loads(result.stdout)
                status = "invalid" if code else "valid"
                assert (report["status"],report["profile"],result.returncode) == (status,PROFILE,EXIT_CODES[status]), (sql, report)
                command = "BEGIN;" + SEARCH + f"SET LOCAL ROLE {role};" + sql.rstrip(';') + ";"
                if code:
                    assert report["diagnostic"]["code"] == "postgresql."+code, (sql, report)
                    native(psql, command, code)
                else:
                    assert report["outputColumns"] == [], (sql,report)
                    observed = native(psql, command + "RESET ROLE;" + after_sql + ";" + members_sql + ";ROLLBACK;")
                    actual = dict(zip(("objects","members"),map(json.loads, observed.splitlines())))
                    expected = report["outputRenameCatalog"]
                    for k in ("objects","members"):
                        assert actual[k] == expected[k], (sql,k,[(a,b) for a,b in zip(actual[k],expected[k]) if a!=b])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--local-bin", required=True)
    args = p.parse_args()
    registry()
    with connection(args) as psql, TemporaryDirectory() as tmp:
        assert int(native(psql, "SHOW server_version_num")) // 10000 == 16
        native(psql, SETUP + SEARCH + EXTRA + "CREATE FUNCTION app.f(numeric) RETURNS numeric RETURN $1;")
        replay(psql, Path(tmp)/"rename.json")
    print(f"PASS: 50 unchanged and 55 generated RenameStmt round trips; {2*(len(CASES)+len(LIMITED))} native OID, member, privilege and SQLSTATE comparisons")


if __name__ == "__main__":
    main()
