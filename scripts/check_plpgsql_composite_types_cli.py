#!/usr/bin/env python3
"""Check named PL/pgSQL composite descriptors and anonymous row returns against PostgreSQL 16."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_plpgsql_body_corpus import SOURCE, statements
from check_postgresql_cli import connection


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as temp:
        path=Path(temp)/"composites.json"
        native(pg,"CREATE TYPE public.compostype AS (x integer,y varchar);"
                  "CREATE TYPE public.shortpair AS (x integer,y varchar(3))")
        columns = """SELECT json_agg(json_build_object('name',attname,'type',format_type(atttypid,atttypmod))
                     ORDER BY attnum) FROM pg_attribute WHERE attrelid='%s'::regclass AND attnum>0 AND NOT attisdropped"""
        types=[{"schema":"public","name":n,"exposeUnqualified":True,"columns":json.loads(native(pg,columns%n))}
               for n in ("compostype","shortpair")]
        path.write_text(json.dumps({"tables":[],"plpgsqlCompositeTypes":types}))
        originals={i:s for i,_,s in statements(SOURCE.read_text())}
        cases=[(originals[i], "SELECT * FROM compos()",status,expected) for i,status,expected in [
            (600,"valid","1|hello"),(602,"valid","1|hello"),(604,"valid","1|hello"),(606,"invalid","42804"),
            (608,"valid","1|hello"),(616,"valid","1|hello\n1|hello\n1|hello\n|\n2|goodbye")]]
        for name,body,status,expected in [
            ("shortpair","return row(10, 'abc'::varchar(3));","valid","10|abc"),
            ("shortpair","return row(10, 'abcd'::varchar(4));","invalid","42804"),
            ("compostype","return row(10, 'abcd'::varchar(4));","valid","10|abcd"),
            ("compostype","return row('7'::text,'x'::varchar);","invalid","42804"),
            ("compostype","return row(1);","invalid","42804"),
            ("compostype","return null::public.compostype;","valid","|"),
        ]:
            cases.append((f"CREATE FUNCTION f() RETURNS public.{name} LANGUAGE plpgsql AS $$BEGIN {body} END$$",
                          "SELECT * FROM f()",status,expected))
        rowarg="ROW(2,'two')::public.compostype"
        for args,ret,body,call,expected in [
            ("p public.compostype","public.compostype","RETURN p",rowarg,"2|two"),
            ("public.compostype","public.compostype","RETURN $1",rowarg,"2|two"),
            ("p public.compostype, d int","integer","RETURN p.x + $2",rowarg+",3","5"),
            ("p public.compostype","public.compostype","p.y := 'new'; RETURN $1",rowarg,"2|new"),
            ("found public.compostype","public.compostype","RETURN $1",rowarg,"2|two"),
            ("found public.compostype","boolean","RETURN found",rowarg,"f"),
        ]:
            cmd=f"CREATE FUNCTION f({args}) RETURNS {ret} LANGUAGE plpgsql AS $$BEGIN {body}; END$$"
            cases.append((cmd,f"SELECT * FROM f({call})","valid",expected))
        cases.append(("CREATE FUNCTION f() RETURNS integer LANGUAGE plpgsql AS $$DECLARE v record; "
                      "BEGIN v := ROW(17, NULL::varchar); RETURN v.f1; END$$",
                      "SELECT f()","valid","17"))
        cases_with_context = [(sql,call,status,out,None) for sql,call,status,out in cases]
        fields=[{"name":"x","type":"int"},{"name":"y","type":"text"}]
        for i in (611,613):
            cases_with_context.extend([
                (originals[i],"SELECT composrec()","valid","(1,hello)",None),
                (originals[i],"SELECT * FROM composrec() AS r(x int,y text)","invalid","42804",fields),
            ])
        for typ,status,out in [("varchar(3)","valid","1|abc"),("varchar","valid","1|abc"),
                               ("varchar(4)","invalid","42804"),("text","invalid","42804")]:
            fields=[{"name":"x","type":"integer"},{"name":"y","type":typ}]
            sql="CREATE FUNCTION f() RETURNS record LANGUAGE plpgsql AS $$BEGIN RETURN (1,'abc'::varchar(3)); END$$"
            cases_with_context.append((sql,f"SELECT * FROM f() AS r(x int,y {typ})",status,out,fields))
        for sql,call,status,expected,fields in cases_with_context:
            catalog={"tables":[],"plpgsqlCompositeTypes":types}
            if fields is not None:
                catalog["plpgsqlExpectedRecord"]=fields
            path.write_text(json.dumps(catalog))
            for text in (sql,canonical(sql)):
                p=invoke(["--assurance","contract","--schema",str(path)],stdin=text)
                out=json.loads(p.stdout)
                assert (p.returncode,out["status"])==(EXIT_CODES[status],status),(sql,out)
                pre="BEGIN;"+text.rstrip().rstrip(";")+";"
                if status=="valid":
                    assert native(pg,pre+call+";ROLLBACK")==expected,(sql,expected)
                else:
                    assert out["diagnostic"]["code"]=="postgresql."+expected,(sql,out)
                    # The language validator accepts the definition. The emitted tuple is checked on invocation.
                    native(pg,pre+"ROLLBACK")
                    native(pg,pre+call,expected)
        standalone="SELECT * FROM public.compostype"
        result=invoke(["--assurance","contract","--schema",str(path)],stdin=standalone)
        assert json.loads(result.stdout)["status"]!="valid",standalone
        native(pg,standalone,"42809")
    print(f"Checked {len(cases_with_context)*2} source/canonical PL/pgSQL named-composite calls and SQLSTATEs, "
          "including eight complete upstream routine definitions and a type-only relation lookup.")


if __name__=="__main__":
    main()
