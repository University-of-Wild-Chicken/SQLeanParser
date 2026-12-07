#!/usr/bin/env python3
"""Bind embedded PL/pgSQL comments to routine OIDs and compare pg_description."""
import argparse
import json
from pathlib import Path
import tempfile

from check_object_owner_cli import ROLES, catalog_row
from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import report
from check_postgresql_cli import connection, sql_literal
from check_procedure_call_cli import canonical, native
from check_rename_cli import objects_sql


def snapshot(pg, actor):
    session = native(pg, "SELECT session_user")
    namespace = "pronamespace='public'::regnamespace"
    query = catalog_row("pg_proc","proname","proowner",namespace,ns="pronamespace",
                        acl="proacl",kind="prokind",args="proargtypes::oid[]")
    objs = json.loads(native(pg, objects_sql([query])))
    roles = json.loads(native(pg, ROLES.replace("ACTOR", sql_literal(actor) + "::name")))
    owners = dict(database=native(pg, "SELECT current_database()"), actor=actor, sessionUser=session,
                  roles=roles, searchPath=["pg_catalog","public"], usableSchemas=["public","pg_catalog"],objects=objs)
    descriptions = json.loads(native(pg,"""SELECT coalesce(json_agg(json_build_object('address',
        json_build_object('catalog','pg_proc','oid',p.oid::bigint,'subId',0),'value',d.description)),'[]')
        FROM pg_proc p JOIN pg_description d ON (d.classoid,d.objoid,d.objsubid)=('pg_proc'::regclass,p.oid,0)
        WHERE p.pronamespace='public'::regnamespace"""))
    return dict(inventory=dict(owners=owners,relations=[],members=[],signatures=[dict(oid=o["oid"],allArgs=o["args"]) for o in objs]),
                closedNames=[["pg_proc","unreserved_test"],["pg_proc","absent"]],casts=[],transforms=[],
                loCompatPrivileges=False,descriptions=descriptions,membership=[])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    src = next(s for i,_,s in statements(SOURCE.read_text()) if i == 779)
    with connection(args) as pg, tempfile.TemporaryDirectory() as tmp:
        assert int(native(pg,"SHOW server_version_num")) // 10000 == 16
        native(pg,src)
        native(pg,"CREATE ROLE comment_reader")
        session = native(pg, "SELECT session_user")
        path = Path(tmp)/"catalog.json"
        def provide(actor):
            path.write_text(json.dumps(dict(tables=[],catalogObjects=snapshot(pg,actor))))
        description = "SELECT coalesce(obj_description('unreserved_test()'::regprocedure,'pg_proc'),'gone')"
        path.write_text('{"tables":[]}')
        report(path,src,"unsupported","object_address.catalog")
        for spelling in (src,canonical(src)):
            provide(session)
            report(path,spelling)
            assert native(pg,"BEGIN;"+spelling+";SELECT unreserved_test();"+description+";ROLLBACK") == "42\nthis is a test"
            provide("comment_reader")
            report(path,spelling,"invalid","postgresql.42501")
            native(pg, "BEGIN;"+spelling+";SET ROLE comment_reader;SELECT unreserved_test()", "42501")
        for literal in ("NULL","''"):
            native(pg,"COMMENT ON FUNCTION unreserved_test() IS 'previous'")
            provide(session)
            ddl = src.replace("'this is a test';", "'temporary'; COMMENT ON ROUTINE public.unreserved_test() IS "+literal+";")
            for spelling in (ddl,canonical(ddl)):
                report(path,spelling)
                assert native(pg,"BEGIN;"+spelling+";SELECT unreserved_test();"+description+";ROLLBACK") == "42\ngone"
        missing = src.replace("comment on function unreserved_test()", "comment on function absent()")
        for spelling in (missing,canonical(missing)):
            report(path,spelling,"invalid","postgresql.42883")
            native(pg,"BEGIN;"+spelling+";SELECT unreserved_test()","42883")
    print("PostgreSQL 16 matched the source return 42, routine comment update and removal, caller ownership and missing function")


if __name__ == "__main__":
    main()
