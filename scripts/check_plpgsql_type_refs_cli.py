#!/usr/bin/env python3
"""Compare PL/pgSQL scalar %TYPE resolution and SQL-standard TRIM with PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import tempfile

from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args=parser.parse_args()
    original=next(sql for i,_,sql in statements(SOURCE.read_text()) if i==44)
    with connection(args) as pg, tempfile.TemporaryDirectory() as folder:
        assert int(native(pg,"SHOW server_version_num"))//10000==16
        path=Path(folder)/"catalog.json"
        def table(name,cols):
            return {"schema":"public","name":name,"exposeUnqualified":True,
                    "columns":[{"name":n,"type":t,"nullable":nullable} for n,t,nullable in cols]}
        tables=[table("t",[("s","varchar(3)",False),("nums","int[]",True),("coll","text",True)]),
                table("hslot",[("slotname","varchar(20)",True),("hubname","text",True),("slotno","int",True)]),
                table("hub",[("name","text",True),("nslots","int",True)])]
        tables[0]["columnCollations"]=[{"column":"coll","collation":"C"}]
        path.write_text(json.dumps({"tables":tables}))
        native(pg,'CREATE TABLE t(s varchar(3) NOT NULL,nums int[],coll text COLLATE "C");'
                  'CREATE TABLE hslot(slotname varchar(20),hubname text,slotno int);'
                  "CREATE TABLE hub(name text,nslots int);INSERT INTO hub VALUES('h',4)")
        defs=[
            (function("","text","DECLARE v public.t.s%TYPE; BEGIN RETURN v; END"),"f() IS NULL","t"),
            (function("arg text","text","DECLARE v t.s%TYPE; BEGIN v:=arg; RETURN v; END"),"f('abc')","abc"),
            (function("","integer[]","DECLARE a t.nums%TYPE; BEGIN a[2]:=5;RETURN a;END"),"f()","[2:2]={5}"),
            (function("","integer","DECLARE x CONSTANT int NOT NULL:=6; v x%TYPE; BEGIN v:=3; RETURN v; END"),"f()","3"),
            (function("x int","integer","<<blk>> DECLARE x text:='abc'; v f.x%TYPE:=7; BEGIN RETURN v;END blk"),"f(3)","7"),
            (function("","text","DECLARE x varchar(3) NOT NULL:='abc'; v x%TYPE; BEGIN RETURN v; END"),"f() IS NULL","t"),
            (function("","integer","DECLARE v int4%TYPE DEFAULT 3;BEGIN RETURN v; END"),"f()","3"),
        ]
        for source,query,want in defs:
            for ddl in (source,canonical(source)):
                report(path,ddl)
                assert native(pg,"BEGIN;"+ddl+";SELECT "+query+";ROLLBACK")==want
        for ddl in (defs[1][0],canonical(defs[1][0])):
            native(pg,"BEGIN;"+ddl+";SELECT f('long')","22001")
        missing=function("","integer","DECLARE x public.t.missing%TYPE; BEGIN RETURN x; END")
        for ddl in (missing,canonical(missing)):
            report(path,ddl,"invalid","postgresql.42601")
            native(pg,ddl,"42601")
        collation=function("","text","DECLARE x t.coll%TYPE; BEGIN RETURN x; END")
        for ddl in (collation,canonical(collation)):
            report(path,ddl)
            assert native(pg,"BEGIN;"+ddl+";SELECT f() IS NULL;ROLLBACK")=="t"
        # A table-column %TYPE copies the collation OID and supports an
        # explicit override. Observe the identity inside the PL expression.
        for decl, expr, expected in [
            ('x t.coll%TYPE;', 'COLLATION FOR (x)', '"C"'),
            ('x public.t.coll%TYPE; y x%TYPE;', 'COLLATION FOR (y)', '"C"'),
            ('x public.t.coll%TYPE COLLATE "POSIX";', 'COLLATION FOR (x)', '"POSIX"'),
            ('x t.coll%TYPE;', 'COLLATION FOR (x) FROM hub', '"C"'),
            ('x t.coll%TYPE; y x%TYPE COLLATE "POSIX";', 'COLLATION FOR (y)', '"POSIX"'),
        ]:
            src=function("","text","DECLARE "+decl+" BEGIN RETURN "+expr+"; END")
            for sql in (src,canonical(src)):
                report(path,sql)
                assert native(pg,"BEGIN;"+sql+";SELECT f();ROLLBACK")==expected
        for decl,state in [('x t.coll%TYPE COLLATE missing_coll;', "42704"),
                           ('x hub.nslots%TYPE COLLATE "C";', "42804")]:
            src=function("","text","DECLARE "+decl+" BEGIN RETURN NULL; END")
            for sql in (src,canonical(src)):
                report(path,sql,"invalid","postgresql."+state)
                native(pg,"BEGIN;"+sql+";ROLLBACK",state)
        # Resolve a custom collation by catalog identity, including a
        # nondefault type modifier. Verify the native datum and length bound.
        columns=table("narrow",[("s","varchar(3)",False)])
        columns["columnCollations"]=[{"column":"s","collation":"custom:short"}]
        collations=[{"id":n,"schema":"pg_catalog","name":n,"exposeUnqualified":True}
                    for n in ["default","C","POSIX"]]
        collations.append({"id":"custom:short","schema":"public","name":"short_sort",
                           "exposeUnqualified":True})
        path.write_text(json.dumps({"tables":tables+[columns],
            "collations":{"encoding":"UTF8","entries":collations}}))
        native(pg,'CREATE COLLATION public.short_sort FROM "C";'
                  'CREATE TABLE narrow(s varchar(3) COLLATE public.short_sort NOT NULL)')
        for expr in ["COLLATION FOR (x)", "COLLATION FOR (x) FROM hub"]:
            src=function("v text","text","DECLARE x narrow.s%TYPE; BEGIN x:=v; RETURN "+expr+"; END")
            for sql in (src,canonical(src)):
                report(path,sql)
                assert native(pg,"BEGIN;"+sql+";SELECT f('abc');ROLLBACK")=="short_sort"
                native(pg,"BEGIN;"+sql+";SELECT f('long');ROLLBACK","22001")
        path.write_text(json.dumps({"tables":tables}))
        constant=function("","text","DECLARE x CONSTANT t.s%TYPE:='ok'; BEGIN x:='abc'; RETURN x; END")
        for ddl in (constant,canonical(constant)):
            report(path,ddl,"invalid","plpgsql_constant")
            native(pg,ddl,"22005")
        for sql,want,fn in [("SELECT TRIM(' a ')","a","btrim"),("SELECT TRIM(BOTH 'x' FROM 'xxaxx')","a","btrim"),
                            ("SELECT TRIM(LEADING FROM '  a  ')","a  ","ltrim"),
                            ("SELECT TRIM(TRAILING 'x' FROM 'xaxx')","xa","rtrim"),
                            ("SELECT TRIM('axb','ab')","x","btrim")]:
            rendered=canonical(sql)
            assert f'"pg_catalog"."{fn}"' in rendered, rendered
            for spelling in (sql,rendered):
                report(path,spelling)
                assert native(pg,"SELECT '['||v||']' FROM ("+spelling+") AS t(v)")=="["+want+"]"
        sql="SELECT TRIM(LEADING $1 FROM $2)"
        for spelling in (sql,canonical(sql)):
            assert native(pg,"PREPARE trimtest(text,text) AS "+spelling+"; EXECUTE trimtest('x','xxok')")=="ok"
        for sql in ['SELECT "trim"(\'aaa\')',"SELECT pg_catalog.trim('aaa')"]:
            for spelling in (sql,canonical(sql)):
                report(path,spelling,"unsupported")
                native(pg,spelling,"42883")
        for op in ("insert","update"):
            path.write_text(json.dumps({"tables":tables,"triggerInvocation":{
                "schema":"public","table":"hslot","operation":op,"timing":"before","rowLevel":True}}))
            for ddl in (original,canonical(original)):
                assert report(path,ddl)["triggerInvocationChecked"]
                setup="BEGIN;"+ddl+";CREATE TRIGGER tr BEFORE INSERT OR UPDATE ON hslot FOR EACH ROW EXECUTE FUNCTION tg_hslot_biu();"
                assert native(pg,setup+"INSERT INTO hslot(hubname,slotno) VALUES('h',2) RETURNING slotname;"
                              "UPDATE hslot SET slotno=3 RETURNING slotname;ROLLBACK")=="HS.h.2\nHS.h.3"
                native(pg,setup+"INSERT INTO hslot(hubname,slotno) VALUES('h',8)","P0001")
    print("PostgreSQL 16 matched %TYPE scope, typmods, independent nullability, SQL TRIM and both original trigger operations")


if __name__ == "__main__":
    main()
