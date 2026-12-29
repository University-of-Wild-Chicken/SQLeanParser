#!/usr/bin/env python3
"""Compare table-backed PL/pgSQL row binding, assignment and control flow with PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def function(args, returns, body):
    return f"CREATE FUNCTION f({args}) RETURNS {returns} LANGUAGE plpgsql AS " + "$$" + body + "$$"


def report(path, sql, status="valid", reason=None):
    r = invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
    if not r.stdout.strip():
        raise AssertionError((sql, r.returncode, r.stderr))
    doc = json.loads(r.stdout)
    assert r.returncode == EXIT_CODES[doc["status"]], (sql,doc,r.stderr)
    if status == "unsupported" and "bodyContext" in doc:
        # Legacy binding tests check the diagnostic before adding the
        # missing context. The invocation gates check its specialization.
        from plpgsql_body_context import symbolic_body
        doc = symbolic_body(doc)
    assert doc["status"] == status, (sql,doc,r.stderr)
    if reason:
        assert reason == doc["diagnostic"]["code"], (sql,doc)
    return doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    sets = "SETOF integer"
    with connection(args) as psql, tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"catalog.json"
        path.write_text(json.dumps({"tables":[{"schema":"public","name":"samples","exposeUnqualified":True,"columns":[
            {"name":"id","type":"int","nullable":False},{"name":"reading","type":"int","nullable":True}]}]}))
        assert int(native(psql,"SHOW server_version_num")) // 10000 == 16
        native(psql,"CREATE TABLE public.samples(id int NOT NULL, reading int); INSERT INTO public.samples VALUES (1,10),(2,NULL),(3,30);")
        pairs = [
          (function("n int",sets,"BEGIN RETURN QUERY SELECT s.id+$1 FROM public.samples AS s WHERE s.id>=f.n ORDER BY s.id; END"),
           "SELECT array_agg(i) FROM f(2) i","{4,5}"),
          (function("n int",sets,"DECLARE n int := 100; BEGIN RETURN QUERY SELECT n+$1+f.n+s.id FROM samples s ORDER BY s.id; END"),
           "SELECT array_agg(i) FROM f(2) i","{105,106,107}"),
          (function("id int",sets,"BEGIN RETURN QUERY SELECT s.id AS id FROM samples s WHERE s.id>$1 ORDER BY id DESC; END"),
           "SELECT array_agg(i) FROM f(1) i","{3,2}"),
          (function("",sets,"BEGIN RETURN QUERY SELECT reading FROM samples s ORDER BY s.id; END"),
           "SELECT array_agg(i) FROM f() i","{10,NULL,30}"),
          (function("n int","integer","DECLARE a int; b int; total int := 0; BEGIN "
                    "<<rows>> FOR a,b IN SELECT s.id,s.reading FROM samples s WHERE s.id >= n ORDER BY s.id LOOP "
                    "CONTINUE rows WHEN b IS NULL; total := total+a+b; END LOOP rows; RETURN total; END"),
           "SELECT f(1),f(2),f(8)","44|33|0"),
          (function("","integer","DECLARE x int := 8; BEGIN FOR x IN SELECT s.id FROM samples s WHERE false LOOP "
                    "RETURN 100; END LOOP; IF NOT found AND x IS NULL THEN RETURN 7; END IF; RETURN 99; END"),
           "SELECT f()","7"),
          (function("n int","integer","DECLARE v int; BEGIN SELECT reading INTO v FROM samples AS s WHERE s.id>=n ORDER BY s.id; RETURN v; END"),
           "SELECT f(1),f(2) IS NULL,f(10) IS NULL","10|t|t"),
          (function("n int","integer","DECLARE v int NOT NULL := 0; BEGIN SELECT INTO STRICT v s.id FROM samples s WHERE s.id>=n; RETURN v; END"),
           "SELECT f(3)","3"),
          (function("id int",sets,'DECLARE "$1" int := 10; BEGIN RETURN QUERY SELECT s.id+$1+f.id FROM samples s ORDER BY s.id; END'),
           "SELECT array_agg(i) FROM f(2) i","{13,14,15}"),
          (function("n int","integer","BEGIN FOR $1 IN SELECT s.id FROM samples s ORDER BY s.id LOOP NULL;END LOOP;RETURN f.n;END"),
           "SELECT f(11)","3"),
          (function("",sets,"DECLARE x int := 1; BEGIN RETURN QUERY SELECT x+1 WHERE x=1; END"),
           "SELECT array_agg(i) FROM f() i","{2}"),
          (function("","integer","DECLARE x int; BEGIN SELECT 7 INTO STRICT x; RETURN x; END"),"SELECT f()","7"),
          (function("","integer","DECLARE r record; BEGIN SELECT 1 AS a INTO r; "
                    "RAISE NOTICE '%',r USING HINT='seen'; RETURN r.a; END"),"SELECT f()","1"),
          (function("","integer","DECLARE a int[] := '{10,20,30}'; BEGIN "
                    "RAISE NOTICE '% %',ROW(10,'aaa',NULL,30),a; RETURN a[2]; END"),"SELECT f()","20"),
          (function("","text[]","DECLARE a text[]; BEGIN a := '{1.23, 4.56}'::numeric[]; RETURN a; END"),
           "SELECT f()","{1.23,4.56}"),
          (function("x real[]","real[]","BEGIN x[1] := x[1] + 1; RETURN x; END"),
           "SELECT f(ARRAY[3.5,4.5]::real[])","{4.5,4.5}"),
          (function("","boolean","BEGIN RETURN 1; END"),"SELECT f()","t"),
          (function("","boolean","BEGIN RETURN 0; END"),"SELECT f()","f"),
          *[(function("", "text", f"DECLARE o {ty}; BEGIN GET DIAGNOSTICS o = PG_ROUTINE_OID; RETURN o::text; END"),
             "SELECT f() = 'f()'::regprocedure::oid::text", "t") for ty in ("oid", "pg_catalog.oid")],
        ]
        for sql,query,expected in pairs:
            for spelling in (sql,canonical(sql)):
                report(path,spelling)
                assert native(psql, "BEGIN;" + spelling + ";" + query + ";ROLLBACK;") == expected, (sql,query,expected)
        strict = pairs[7][0]
        for spelling in (strict,canonical(strict)):
            for input_,code in [(9,"P0002"),(1,"P0003")]:
                native(psql,"BEGIN;" + spelling + f"; SELECT f({input_});",code)
        controls = [
          (function("","integer","DECLARE a text[] := 'bad'; BEGIN RETURN 1; END"),
           "invalid","postgresql.22P02","SELECT f()","22P02"),
          (function("","boolean","BEGIN RETURN 2; END"),
           "invalid","postgresql.22P02","SELECT f()","22P02"),
          (function("","integer","BEGIN RAISE NOTICE '%',ROW(1,missing); RETURN 1; END"),
           "invalid","column_binding","SELECT f()","42703"),
          (function("id int",sets,"BEGIN RETURN QUERY SELECT id FROM samples; END"),"invalid","postgresql.42702","SELECT * FROM f(2)","42702"),
          (function("id int",sets,"BEGIN RETURN QUERY SELECT f.id FROM samples f; END"),"invalid","postgresql.42702","SELECT * FROM f(2)","42702"),
          (function("samples int",sets,"BEGIN RETURN QUERY SELECT samples FROM samples; END"),"invalid","postgresql.42702","SELECT * FROM f(2)","42702"),
          (function("int",sets,"BEGIN RETURN QUERY SELECT $2 FROM samples; END"),"invalid","postgresql.42P02","SELECT * FROM f(2)","42P02"),
          (function("",sets,"BEGIN RETURN QUERY SELECT * FROM samples; END"),"invalid","plpgsql_return_query_type","SELECT * FROM f()","42804"),
          (function("",sets,"BEGIN RETURN QUERY SELECT reading::bigint FROM samples; END"),"invalid","plpgsql_return_query_type","SELECT * FROM f()","42804"),
          (function("","integer","DECLARE x CONSTANT int := 0; BEGIN SELECT id INTO x FROM samples; RETURN x; END"),
           "invalid","plpgsql_constant","SELECT f()","22005"),
          (function("","integer","BEGIN FOR missing IN SELECT id FROM samples LOOP NULL;END LOOP;RETURN 1;END"),
           "invalid","plpgsql_query_target","SELECT f()","42601"),
          (function("","integer","DECLARE x int NOT NULL := 0; BEGIN FOR x IN SELECT id FROM samples WHERE false LOOP NULL; END LOOP; RETURN x; END"),
           "invalid","postgresql.22004","SELECT f()","22004"),
          (function("","integer","DECLARE x int; BEGIN FOR x IN SELECT id FROM samples WHERE false LOOP RETURN x; END LOOP; END"),
           "invalid","postgresql.2F005","SELECT f()","2F005"),
          (function("","integer","DECLARE x int NOT NULL := 0; BEGIN SELECT reading INTO STRICT x FROM samples WHERE id=2; RETURN x; END"),
           "unsupported","plpgsql_query_null","SELECT f()","22004"),
        ]
        for sql,status,reason,query,code in controls:
            for spelling in (sql,canonical(sql)):
                report(path,spelling,status,reason)
                native(psql,"BEGIN;"+spelling+";"+query+";",code)
        multi = function("","integer","DECLARE x int; BEGIN FOR x IN SELECT id,reading FROM samples ORDER BY id LOOP NULL;END LOOP;RETURN x;END")
        # The complete source query is checked before positional movement.
        # A short row supplies NULL. A long row loses the unconsumed suffix.
        base=json.loads(path.read_text())
        for ddl,result in [
            (multi,"3"),
            (function("","int","DECLARE x int; y int := 7; BEGIN FOR x,y IN SELECT id FROM samples ORDER BY id LOOP NULL; END LOOP; RETURN y; END"),""),
            (function("","int","DECLARE x int; BEGIN SELECT id,reading INTO x FROM samples WHERE id=1; RETURN x; END"),"1"),
            (function("","int","DECLARE x int; y int := 7; BEGIN SELECT id INTO STRICT x,y FROM samples WHERE id=2; RETURN y; END"),""),
        ]:
            for spelling in (ddl,canonical(ddl)):
                path.write_text(json.dumps(base))
                report(path,spelling)
                assert native(psql,"BEGIN;"+spelling+";SELECT f();ROLLBACK;")==result
                # Schema alone does not guarantee any source rows. In strict
                # mode the same statement can fail or never move a row.
                path.write_text(json.dumps(dict(base,plpgsqlStrictMultiAssignment=True)))
                report(path,spelling,"unsupported","plpgsql_query_width")
                native(psql,"BEGIN;SET LOCAL plpgsql.extra_errors='strict_multi_assignment';"+
                       spelling+";SELECT f();ROLLBACK;","42804")
        path.write_text(json.dumps(base))
        for body,reason in [
            ("DECLARE x int; BEGIN SELECT id,missing INTO x FROM samples; RETURN x; END","column_binding"),
            ("DECLARE x int; y int NOT NULL := 7; BEGIN SELECT id INTO x,y FROM samples; RETURN y; END","plpgsql_query_width"),
        ]:
            ddl=function("","int",body)
            for spelling in (ddl,canonical(ddl)):
                state="42703" if reason=="column_binding" else "22004"
                report(path,spelling,"invalid" if state=="42703" else "unsupported",reason)
                native(psql,"BEGIN;"+spelling+";SELECT f();ROLLBACK",state)
        # A known literal row distinguishes assignment width from
        # SELECT's own STRICT cardinality rule.
        for enabled,decl,stmt,state in [
            (False,"x int NOT NULL := 1;", "SELECT NULL::int INTO STRICT x;", "22004"),
            (False,"x int NOT NULL := 1;", "SELECT NULL::int AS n INTO STRICT x;", "22004"),
            (False,"x int NOT NULL := 1;", "FOR x IN SELECT NULL::int LOOP NULL; END LOOP;", "22004"),
            (True,"x int;", "FOR x IN SELECT 1,2 LOOP NULL; END LOOP;", "42804"),
            (True,"x int;", "FOR x IN SELECT 1,2 WHERE false LOOP NULL; END LOOP;", None),
            (True,"x int;", "SELECT 1,2 INTO STRICT x WHERE false;", "P0002"),
            (True,"x int;", "SELECT 1,2 INTO x WHERE false;", None),
            (True,"x int;", "SELECT 1,2 INTO x;", "42804"),
        ]:
            ddl=function("","int","DECLARE "+decl+" BEGIN "+stmt+" RETURN x; END")
            path.write_text(json.dumps(dict(base,plpgsqlStrictMultiAssignment=enabled)))
            setup="SET LOCAL plpgsql.extra_errors='strict_multi_assignment';" if enabled else ""
            for spelling in (ddl,canonical(ddl)):
                doc=report(path,spelling,"invalid" if state else "valid","postgresql."+state if state else None)
                if stmt=="SELECT 1,2 INTO x;":
                    # The unconditional singleton failure is proven directly
                    # by the block checker, even without invocation metadata.
                    assert "assignmentEntry" not in doc,doc
                else:
                    assert doc["assignmentEntry"]["rule"]==("strict-width" if enabled else "select-into"),doc
                actual=native(psql,"BEGIN;"+setup+spelling+";SELECT f();ROLLBACK",state)
                if not state:
                    assert actual=="",actual
        # Give the analyzer the exact same committed ordinary relation as
        # the fresh transaction. NULL, zero rows and duplicate keys differ.
        actor=native(psql,"SELECT current_user")
        identity={"schema":"public","name":"samples"}
        columns=[dict(c,collation=None) for c in base["tables"][0]["columns"]]
        store={"id":identity,"owner":actor,"readers":[],"columns":columns,"rows":[],
               "definition":None,"aliases":[],"populated":True,"indexes":[]}
        inventory={"actor":actor,"superuser":True,"ownedRoles":[],"schemas":["public","pg_catalog"],
            "usableSchemas":["public","pg_catalog"],"createSchemas":["public"],"creationSchema":"public",
            "searchPath":["pg_catalog","public"],"closedNames":["samples"],"otherRelations":[],
            "types":[identity],"stores":[store]}
        shape=controls[-1][0]
        for strict,entries,value,state in [
            (True,[(2,None)],None,"22004"), (True,[(2,20)],"20",None),
            (True,[],None,"P0002"), (True,[(2,None),(2,25)],None,"P0003"),
            (False,[(2,None),(2,None)],None,"22004"), (False,[(2,5),(2,5)],"5",None),
            (False,[],None,"22004"), (False,[(2,-2)],"-2",None),
        ]:
            setup="DELETE FROM samples WHERE id=2;"
            if entries:
                setup+="INSERT INTO samples VALUES "+",".join(
                    f"({i},{'NULL' if val is None else val})" for i,val in entries)+";"
            native(psql,setup)
            store["rows"]=json.loads(native(psql,"SELECT json_agg(json_build_array(id::text,reading::text)) FROM samples"))
            path.write_text(json.dumps(dict(base,materializationState=inventory)))
            ddl=shape if strict else shape.replace("INTO STRICT x","INTO x")
            for spelling in (ddl,canonical(ddl)):
                doc=report(path,spelling,"invalid" if state else "valid","postgresql."+state if state else None)
                assert doc["assignmentEntry"]=={"rule":"select-into","matches":len(entries),"strict":strict},doc
                actual=native(psql,"BEGIN;"+spelling+";SELECT f();ROLLBACK",state)
                if not state:
                    assert actual==value,(spelling,actual,value)
        # Width is evaluated only for a row actually moved. The
        # materialized table snapshot discharges the cardinality guard.
        path.write_text(json.dumps(dict(base,materializationState=inventory,plpgsqlStrictMultiAssignment=True)))
        for ddl,width,targets,count,strict,state in [
            (multi,2,1,3,False,"42804"),
            (function("","int","DECLARE x int; y int; BEGIN SELECT id INTO x,y FROM samples WHERE id=1; RETURN y; END"),1,2,1,False,"42804"),
            (function("","int","DECLARE x int; BEGIN SELECT id,reading INTO STRICT x FROM samples; RETURN x; END"),2,1,3,True,"P0003"),
            (function("","int","DECLARE x int; BEGIN SELECT id,reading INTO STRICT x FROM samples WHERE id=0; RETURN x; END"),2,1,0,True,"P0002"),
            (function("","int","DECLARE x int; BEGIN SELECT id,reading INTO x FROM samples WHERE id=0; RETURN x; END"),2,1,0,False,None),
        ]:
            for spelling in (ddl,canonical(ddl)):
                doc=report(path,spelling,"invalid" if state else "valid","postgresql."+state if state else None)
                assert doc["assignmentEntry"]=={"rule":"strict-width","columns":width,"targets":targets,"matches":count,"strict":strict},doc
                result=native(psql,"BEGIN;SET LOCAL plpgsql.extra_errors='strict_multi_assignment';"+
                              spelling+";SELECT f();ROLLBACK;",state)
                if not state:
                    assert result=="",result
        # Neither a conflicting schema nor noncanonical text proves a cell.
        for field,bad in [
            ("columns",[dict(columns[0],nullable=True),columns[1]]),
            ("rows",[["02","0"]]), ("rows",[["2"]]), ("rows",[["2","0","1"]]),
            ("rows",[[None,"1"]]), ("rows",[["2","5"],["1","2147483648"]]),
        ]:
            meta=dict(inventory,stores=[dict(store,**{field:bad})])
            path.write_text(json.dumps(dict(base,materializationState=meta)))
            for src in (shape,canonical(shape)):
                report(path,src,"unsupported","plpgsql_query_null")
            path.write_text(json.dumps(dict(base,materializationState=meta,plpgsqlStrictMultiAssignment=True)))
            for src in (multi,canonical(multi)):
                report(path,src,"unsupported","plpgsql_query_width")
        # With no ORDER BY, two possible first rows give different
        # outcomes. Keep the obligation until an order is supplied.
        meta=dict(inventory,stores=[dict(store,rows=[["2",None],["2","2"]])])
        path.write_text(json.dumps(dict(base,materializationState=meta)))
        unordered=shape.replace("INTO STRICT x","INTO x")
        for src in (unordered,canonical(unordered)):
            report(path,src,"unsupported","plpgsql_query_null")
        native(psql,"UPDATE samples SET reading=NULL WHERE id=2")
        path.write_text(json.dumps(base))
        joined = function("",sets,"BEGIN RETURN QUERY SELECT a.id FROM samples a JOIN samples b ON a.id=b.id ORDER BY a.id; END")
        for ddl in (joined, canonical(joined)):
            report(path,ddl)
            assert native(psql,"BEGIN;"+ddl+";SELECT array_agg(i) FROM f() i;ROLLBACK;") == "{1,2,3}"
        bound_join = function("threshold int",sets,"BEGIN RETURN QUERY SELECT a.id FROM samples a "
            "JOIN samples b ON a.id=b.id AND a.id>threshold ORDER BY a.id; END")
        for ddl in (bound_join, canonical(bound_join)):
            report(path,ddl)
            assert native(psql,"BEGIN;"+ddl+";SELECT array_agg(i) FROM f(1) i;ROLLBACK;") == "{2,3}"
        for do in (
            "DO $$DECLARE x int; BEGIN SELECT id INTO STRICT x FROM samples WHERE id=1; ASSERT x=1; END$$",
            "DO $$DECLARE o oid; BEGIN GET DIAGNOSTICS o = PG_ROUTINE_OID; ASSERT o::text='0'; END$$",
        ):
            for spelling in (do, canonical(do)):
                assert report(path, spelling)["profile"] == "sqlean-pg16-plpgsql-block-v0.1"
                native(psql, spelling)
    print(f"Passed {len(pairs)} original/canonical PL/pgSQL routine call pairs and two DO blocks, "
          f"{len(controls)} native SQLSTATE pairs, STRICT empty/multiple-row outcomes, and exact row movement, width and cardinality controls.")


if __name__ == "__main__":
    main()
