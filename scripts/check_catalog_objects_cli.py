#!/usr/bin/env python3
"""Check COMMENT addresses and ALTER EXTENSION membership against PostgreSQL 16 catalogs."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_object_owner_cli import ROLES, SETUP, catalog_row
from check_postgresql_cli import ROOT, connection, sql_literal
from check_rename_cli import EXTRA, MEMBERS, OBJECT_QUERIES, SEARCH, objects_sql


def registry(pg):
    originals = [json.loads(line) for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    synthetic = json.loads((ROOT / "fixtures/postgresql_grammar/synthetic.json").read_text())
    for rows, expected in [(originals, (50, 46)), (synthetic, (50, 50))]:
        for family, size in zip(("CommentStmt", "AlterExtensionContentsStmt"), expected, strict=True):
            group = [r for r in rows if r["grammar_family"] == family]
            assert len(group) == size
            for row in group:
                sql = row["sql"]
                assert row.get("raw_sql", sql) == sql
                if sql == "ALTER EXTENSION witness_1 ADD AGGREGATE witness_1 . * ( * );":
                    assert invoke(["--postgres"], stdin=sql).returncode == 1
                    native(pg, sql, "42601")
                else:
                    assert canonical(canonical(sql)) == canonical(sql), sql


def snapshot(pg, role):
    queries = [q.replace("23,25,2276", "23,25,2276,1007,1700,1231") for q in OBJECT_QUERIES]
    queries += [
        catalog_row("pg_extension", "extname", "extowner", "true"),
        catalog_row("pg_type", "typname", "typowner", "typname='hstore' AND typnamespace='public'::regnamespace",
                    ns="typnamespace", kind="typtype", array_oid="typarray"),
        catalog_row("pg_language", "lanname", "lanowner", "lanname='plpython3u'"),
        catalog_row("pg_am", "amname", "unused", "amname='btree'").replace("pg_get_userbyid(o.unused)", "session_user"),
    ]
    read = lambda q: json.loads(native(pg, q))
    objects = read(objects_sql(queries))
    pair_query = lambda table, left, right, where: read(
        f"SELECT coalesce(json_agg(json_build_object('oid',oid::bigint,'first',{left}::bigint, "
        f"'second',{right}::bigint)),'[]') FROM {table} WHERE {where}")
    casts = pair_query("pg_cast", "castsource", "casttarget",
                       "(castsource='app.shade'::regtype AND casttarget='text'::regtype) OR "
                       "(castsource,casttarget) IN ((1700,23),(23,1700))")
    transforms = pair_query("pg_transform", "trftype", "trflang", "trftype='public.hstore'::regtype")
    members_sql = MEMBERS
    for key, cat in (("CLASSES", "pg_class"), ("TYPES","pg_type")):
        members_sql = members_sql.replace(key, ",".join(str(o["oid"]) for o in objects if o["catalog"] == cat))
    members = read(members_sql)
    sigs = read("SELECT json_agg(json_build_object('oid',oid::bigint,'allArgs',coalesce(proallargtypes,proargtypes::oid[])::bigint[])) "
                "FROM pg_proc WHERE pronamespace='app'::regnamespace")
    actor = role or native(pg, "SELECT session_user")
    owners = dict(database=native(pg, "SELECT current_database()"), actor=actor, sessionUser=native(pg, "SELECT session_user"),
                  roles=read(ROLES.replace("ACTOR", sql_literal(actor) + "::name")), searchPath=["app","pg_catalog","public"],
                  usableSchemas=["app","pg_catalog","public"], objects=objects)
    inventory = dict(owners=owners, relations=[], members=members, signatures=sigs)
    addresses = {(o["catalog"], o["oid"]) for o in objects + members}
    addresses.update(("pg_cast", p["oid"]) for p in casts)
    addresses.update(("pg_transform", p["oid"]) for p in transforms)
    values = ",".join(f"({sql_literal(cat)}::regclass,{oid}::oid)" for cat,oid in sorted(addresses))
    registry_sql = f"WITH registered(classoid,objoid) AS (VALUES {values}) "
    desc_sql = registry_sql + """SELECT coalesce(json_agg(json_build_object('address',
      json_build_object('catalog',classoid::regclass::text,'oid',objoid::bigint,'subId',subid),'value',description)
      ORDER BY classoid,objoid,subid),'[]') FROM registered JOIN (
       SELECT classoid,objoid,objsubid AS subid,description FROM pg_description UNION ALL
       SELECT classoid,objoid,0,description FROM pg_shdescription) all_desc USING (classoid,objoid)"""
    acl_sql = " UNION ALL ".join(f"SELECT '{cat}'::regclass classoid,oid AS objoid,{column}::text[] acl FROM {cat}"
        for cat,column in [("pg_proc","proacl"),("pg_type","typacl"),("pg_foreign_server","srvacl"),
                           ("pg_foreign_data_wrapper","fdwacl"),("pg_language","lanacl")])
    membership_sql = registry_sql + f""", acls AS ({acl_sql}) SELECT json_agg(json_build_object(
      'address',json_build_object('catalog',r.classoid::regclass::text,'oid',r.objoid::bigint,'subId',0),
      'extension',(SELECT d.refobjid::bigint FROM pg_depend d WHERE d.classid=r.classoid AND d.objid=r.objoid
        AND d.objsubid=0 AND d.refclassid='pg_extension'::regclass AND d.deptype='e'),
      'acl',CASE WHEN a.acl IS NULL THEN '[]'::json ELSE json_build_array(json_build_array(0,a.acl)) END,
      'initialAcl',coalesce((SELECT json_agg(json_build_array(p.objsubid,p.initprivs::text[]) ORDER BY p.objsubid)
        FROM pg_init_privs p WHERE p.classoid=r.classoid AND p.objoid=r.objoid AND p.privtype='e'),'[]'))
      ORDER BY r.classoid,r.objoid) FROM registered r LEFT JOIN acls a USING(classoid,objoid)"""
    closed = {(o["catalog"],o["name"]) for o in objects} | {("pg_proc","absent"),("pg_extension","absent")}
    closed.update(("pg_largeobject", n) for n in ["0", "2147483648", "4294967295"])
    state = dict(inventory=inventory, closedNames=sorted(closed), casts=casts, transforms=transforms,
                 loCompatPrivileges=native(pg, "SHOW lo_compat_privileges")=="on",
                 descriptions=read(desc_sql), membership=read(membership_sql))
    return state, desc_sql, membership_sql


def cases():
    targets = ["FUNCTION app.fun(IN value integer)", "PROCEDURE p()", "ROUTINE mixed(IN int,OUT text)",
               "AGGREGATE total(integer)", 'AGGREGATE my_rank(VARIADIC "any" ORDER BY VARIADIC "any")',
               "TYPE shade", "DOMAIN small_id", "TYPE SETOF INT ARRAY[1]", "TYPE INT[3][]",
               "FUNCTION typed_fun(numeric(5,'2'))", "ROUTINE typed_fun(IN SETOF numeric(5,'2'))",
               "OPERATOR app.## (SETOF int,int)", "TYPE numeric(5,'2')", "TYPE numeric(5,-2)", "TYPE SETOF numeric(5,'2') ARRAY[1]",
               "CAST (numeric(5,'2') AS integer)", "CAST (integer AS numeric(5,'2'))",
               "OPERATOR app.## (integer,integer)", "OPERATOR CLASS cls USING btree", "OPERATOR FAMILY grp USING btree",
               "CONSTRAINT x_valid ON items", "CONSTRAINT dom_ok ON DOMAIN app.small_id", "TRIGGER trg ON items",
               "RULE rule1 ON items", "POLICY pol ON app.items", "LARGE OBJECT 543210", "CAST (shade AS text)",
               "TRANSFORM FOR public.hstore LANGUAGE plpython3u", "COLLATION cc", "CONVERSION cv", "STATISTICS st",
               "TEXT SEARCH CONFIGURATION cfg", "TEXT SEARCH DICTIONARY dict", "TEXT SEARCH TEMPLATE tmpl",
               "TEXT SEARCH PARSER prs", "PUBLICATION pub", "SUBSCRIPTION ownsub", "LANGUAGE ownlang",
               "FOREIGN DATA WRAPPER w", "SERVER remote", "EVENT TRIGGER ownev", "ACCESS METHOD btree",
               "EXTENSION plpgsql"]
    for target in targets:
        yield None, "COMMENT ON " + target + " IS 'Alice''s λ comment'", None
    yield None, "COMMENT ON FUNCTION fun(int) IS NULL", None
    yield None, "COMMENT ON TYPE shade IS ''", None
    for target,state in [("FUNCTION absent()", "42883"), ("PROCEDURE mixed(int,text)", "42725"),
                         ("DOMAIN shade","42809"), ("OPERATOR ~ (int)","42601"),
                         ("DOMAIN numeric(5,'2')","42809"), ("TYPE numeric(0,'2')","22023"),
                         ("TYPE numeric(5,'abc')","22P02"), ("TYPE numeric(5,1+1)","42601"),
                         ("TYPE a.b.numeric(5,'2')","0A000"), ("TYPE a.b.c.numeric(5,'2')","42601"),
                         ("FUNCTION typed_fun(numeric(5,1+1))","42601"),
                         ("OPERATOR app.## (numeric(5,1+1),int)","42601"),
                         ("OPERATOR a.b.## (int,int)","0A000"),
                         ("CAST (numeric(5,1+1) AS integer)","42601"),
                         ("TRANSFORM FOR numeric(5,1+1) LANGUAGE plpython3u","42601"),
                         ("CONSTRAINT missing ON items","42704"), ("RULE missing ON items","42704"),
                         ("AGGREGATE total(OUT int)","0A000")]:
        yield None, "COMMENT ON "+target+" IS NULL", state
    for token, code in [("+543210", None), ("-1", "42704"), ("-2147483648", "42704"),
                        ("4294967295", "42704"), ("0", "42704"), ("4294967296", "22003"),
                        ("-2147483649", "22003"), ("2.1", "22P02"), ("2e0", "22P02")]:
        yield None, "COMMENT ON LARGE OBJECT " + token + " IS NULL", code
    yield None, "ALTER EXTENSION absent ADD FUNCTION fun(int)", "42704"
    yield None, "ALTER EXTENSION plpgsql ADD TYPE numeric(5,1+1)", "42601"
    for target in ("FUNCTION fun(int)", "TYPE shade", "TRIGGER trg ON items", "TEXT SEARCH PARSER prs",
                   "LARGE OBJECT 543210", "TRANSFORM FOR public.hstore LANGUAGE plpython3u"):
        yield "unpriv", "COMMENT ON "+target+" IS NULL", "42501"
    for target in ["FUNCTION typed_fun(numeric(5,'2'))", "CAST (shade AS text)", "TYPE shade", "FUNCTION fun(text)", "PROCEDURE p()", "AGGREGATE total(int)",
                   "OPERATOR app.##(integer,integer)", "OPERATOR CLASS cls USING btree", "OPERATOR FAMILY grp USING btree",
                   "TEXT SEARCH DICTIONARY dict", "TEXT SEARCH CONFIGURATION cfg", "CONVERSION cv", "SERVER remote",
                   "FOREIGN DATA WRAPPER w", "EVENT TRIGGER ownev", "LANGUAGE ownlang", "COLLATION cc"]:
        yield None, "ALTER EXTENSION plpgsql ADD "+target, None
    yield None, "ALTER EXTENSION plpgsql DROP FUNCTION fun(int)", None
    yield None, "ALTER EXTENSION plpgsql ADD FUNCTION fun(int)", "55000"
    yield None, "ALTER EXTENSION plpgsql DROP PROCEDURE p()", "55000"
    yield None, "ALTER EXTENSION hstore_plpython3u DROP TRANSFORM FOR public.hstore LANGUAGE plpython3u", None
    for k in ["DATABASE postgres", "PUBLICATION pub", "SUBSCRIPTION ownsub", "STATISTICS st", "EXTENSION plpgsql"]:
        yield None, "ALTER EXTENSION absent ADD "+k, "42P17"
    yield "unpriv", "ALTER EXTENSION plpgsql ADD FUNCTION fun(text)", "42501"


def ordered(rows):
    return sorted(rows, key=lambda row: (row["address"]["catalog"],row["address"]["oid"],row["address"]["subId"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as tmp:
        version = int(native(pg, "SHOW server_version_num"))
        assert version // 10000 == 16
        registry(pg)
        native(pg, "CREATE EXTENSION hstore_plpython3u CASCADE;" + SETUP + SEARCH + EXTRA +
               "CREATE FUNCTION app.typed_fun(numeric) RETURNS numeric RETURN $1;"
               "CREATE CAST (app.shade AS text) WITH INOUT; ALTER EXTENSION plpgsql ADD FUNCTION fun(int);"
               "COMMENT ON FUNCTION fun(int) IS 'prior'; COMMENT ON TYPE shade IS 'prior';")
        catalog = Path(tmp) / "catalog.json"
        rows = list(cases())
        for role in (None,"unpriv"):
            state, desc_sql, membership_sql = snapshot(pg, role)
            catalog.write_text(json.dumps({"tables":[], "catalogObjects":state}))
            for actor,source,code in rows:
                if actor != role:
                    continue
                for sql in (source,canonical(source)):
                    res = invoke(["--assurance","contract","--schema",str(catalog)],stdin=sql)
                    report = json.loads(res.stdout)
                    status = "invalid" if code else "valid"
                    assert (report["status"],res.returncode)==(status,EXIT_CODES[status]), (sql,report)
                    prefix = "BEGIN;" + SEARCH + (("SET LOCAL ROLE "+role+";") if role else "")
                    command = prefix + sql.rstrip(";") + ";"
                    if code:
                        assert report["diagnostic"]["code"]=="postgresql."+code, (sql,report)
                        native(pg,command,code)
                        continue
                    assert report["evidence"]=="declarative-derivation" and report["outputColumns"]==[]
                    comments = source.startswith("COMMENT")
                    read = desc_sql if comments else membership_sql
                    observed = json.loads(native(pg,command + "RESET ROLE;" + read + ";ROLLBACK"))
                    projected = report["outputDescriptions" if comments else "outputMembership"]
                    assert ordered(observed)==ordered(projected), (sql,[(a,b) for a,b in zip(ordered(observed),ordered(projected)) if a!=b][:2])
                    addr = report["commentAddress" if comments else "memberAddress"]
                    after = next((x for x in observed if x["address"]==addr), None)
                    if comments and "IS NULL" not in source and "IS ''" not in source:
                        assert after["value"]=="Alice's λ comment"
                    elif comments:
                        assert after is None
                    else:
                        assert (after["extension"] is not None)==(" ADD " in source)
        print(f"PASS: 96 unchanged and 100 generated object address inputs; "
              f"{2*len(rows)} original/canonical PostgreSQL {version} checks, {dict(Counter(c or 'valid' for _,_,c in rows))}")


if __name__ == "__main__":
    main()
