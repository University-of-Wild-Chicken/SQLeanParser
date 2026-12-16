#!/usr/bin/env python3
"""Replay XMLTABLE row-source certificates, lateral bindings, and XPath execution on PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_pg_expression_forms_cli import cli
from check_postgresql_cli import ROOT, connection, run, sql_literal


# Query outputs use the native type display and an independent execution oracle.
def relation(body, suffix=""):
    return "SELECT * FROM XMLTABLE(" + body + ")" + suffix


def fields(*cols):
    return [dict(name=n, type=t, nullable=null, collation=c) for n, t, null, c in cols]


INT = lambda n, null=True: (n, "integer", null, None)
TEXT = lambda n, null=True: (n, "text", null, "default")
DOC = "'/r' PASSING '<r/>' COLUMNS "
VALID = [
    (relation(DOC + "n FOR ORDINALITY"), fields(INT("n",False)), "00000", [{"n":1}]),
    (relation("'/r' PASSING NULL COLUMNS a int"), fields(INT("a")), "00000", []),
    (relation("1 PASSING '<r/>' COLUMNS a text"), fields(TEXT("a")), "00000", []),
    (relation(DOC + "a text PATH 1"), fields(TEXT("a")), "00000", [{"a":"1"}]),
    (relation(DOC + "a integer DEFAULT '13', b text DEFAULT 'xyz' NOT NULL"),
     fields(INT("a"),TEXT("b",False)), "00000", [{"a":13,"b":"xyz"}]),
    (relation(DOC + "a int NOT NULL"), fields(INT("a",False)), "22004", None),
    (relation("'/r' PASSING BY REF '<r/>' BY VALUE COLUMNS a text"), fields(TEXT("a")), "00000", [{"a":None}]),
    (relation("XMLNAMESPACES(DEFAULT 'urn:x'), '/n:r' PASSING '<r/>' COLUMNS a int"), fields(INT("a")), "0A000", None),
    (relation(DOC + "a pg_catalog.xml, b name, c varchar(4), d numeric(7,2), e int[]"),
     fields(("a","xml",True,None), ("b","name",True,"C"), ("c","character varying(4)",True,"default"),
            ("d","numeric(7,2)",True,None), ("e","integer[]",True,None)), "00000",
     [dict(a=None,b=None,c=None,d=None,e=None)]),
    (relation(DOC + "a int, b text", " AS x(z)"), fields(INT("z"),TEXT("b")), "00000", [{"z":None,"b":None}]),
    (relation("'/bad[' PASSING '<r/>' COLUMNS a int"), fields(INT("a")), "42601", None),
    (relation("'/r' PASSING '<r><a>x</a></r>' COLUMNS a int"), fields(INT("a")), "22P02", None),
    (relation("'/r' PASSING '<r><a>1</a><a>2</a></r>' COLUMNS a int"), fields(INT("a")), "21000", None),
    ("SELECT x.* FROM xmldata AS d, XMLTABLE('/ROWS/ROW' PASSING d.data COLUMNS seq FOR ORDINALITY) AS x",
     fields(INT("seq",False)), "00000", [{"seq":1},{"seq":2}]),
    ("SELECT x.* FROM xmldata AS d CROSS JOIN LATERAL XMLTABLE('/ROWS/ROW' PASSING d.data COLUMNS seq FOR ORDINALITY) AS x",
     fields(INT("seq",False)), "00000", [{"seq":1},{"seq":2}]),
]
INVALID = [
    (relation("'/r' PASSING 1 COLUMNS a text"), "42804"),
    (relation("'/r' PASSING ('<r/>'::text) COLUMNS a text"), "42804"),
    (relation(DOC + "a int DEFAULT TRUE"), "42804"),
    (relation(DOC + "a int DEFAULT '12'::text"), "42804"),
    (relation(DOC + "n FOR ORDINALITY, m FOR ORDINALITY"), "42601"),
    (relation(DOC + "a int, a text"), "42601"),
    (relation("XMLNAMESPACES('x' AS n, 'y' AS n), " + DOC + "a text"), "42601"),
    (relation(DOC + "a int", " AS x(a,b)"), "42P10"),
]
SYNTAX = [
    relation(DOC + "a int PATH 'a' PATH 'b'"),
    relation(DOC + "a int NOT NULL NULL"),
    relation(DOC + "a int DEFAULT 1 DEFAULT 2"),
    relation("'/r' PASSING '<r/>'::text COLUMNS a text"),
    relation("'/r' PASSING -1 COLUMNS a text"),
]
SCHEMA = {"tables":[{"name":"xmldata","columns":[{"name":"data","type":"pg_catalog.xml","nullable":False}]}]}
SETUP = """
CREATE TABLE xmldata(data xml NOT NULL);
INSERT INTO xmldata VALUES
('<ROWS><ROW id="5"><COUNTRY_NAME>Peru</COUNTRY_NAME><COUNTRY_ID>PE</COUNTRY_ID><REGION_ID>2</REGION_ID>
<SIZE unit="km">99</SIZE></ROW><ROW id="9"><COUNTRY_NAME>Japan</COUNTRY_NAME><PREMIER_NAME>J</PREMIER_NAME></ROW></ROWS>');
"""
INSPECT = """
CREATE FUNCTION pg_temp.inspect_sql(q text) RETURNS text LANGUAGE plpgsql AS $x$
DECLARE cols json; rows json; state text:='00000';
BEGIN
  EXECUTE 'CREATE TEMP VIEW observed AS ' || q;
  SELECT json_agg(json_build_object('name',attname,'type',format_type(atttypid,atttypmod),
    'nullable',NOT attnotnull,'collation',(SELECT collname FROM pg_collation WHERE oid=attcollation)) ORDER BY attnum)
    INTO STRICT cols FROM pg_attribute WHERE attrelid='pg_temp.observed'::regclass AND attnum>0;
  BEGIN EXECUTE 'SELECT coalesce(json_agg(row_to_json(t)),''[]''::json) FROM observed AS t' INTO rows;
  EXCEPTION WHEN OTHERS THEN state:=SQLSTATE; END;
  DROP VIEW observed;
  RETURN json_build_array('00000',cols,state,rows)::text;
EXCEPTION WHEN OTHERS THEN RETURN json_build_array(SQLSTATE)::text;
END $x$;
"""


def native_type(t):
    if t.endswith("[]"):
        return native_type(t[:-2]) + "[]"
    return {"int32":"integer", "int64":"bigint"}.get(t,t).replace("varchar(", "character varying(").replace(", ", ",")


def report_columns(report):
    return [dict(c, type=native_type(c["type"]), collation=k) for c,k in zip(report["outputColumns"],report["outputCollations"],strict=True)]


def native(pg, queries, xmloption="content"):
    statements = ["BEGIN;", "SET xmloption TO " + xmloption + ";", SETUP, INSPECT]
    statements.extend("SELECT pg_temp.inspect_sql(" + sql_literal(q) + ");" for q in queries)
    statements.append("ROLLBACK;")
    lines = run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input="\n".join(statements)).stdout.splitlines()
    assert len(lines) == len(queries), (len(queries),len(lines))
    return list(map(json.loads,lines))


def pinned_views(binary, pg, schema):
    with (ROOT / "fixtures/statement_families/concrete.jsonl").open() as file:
        source = {int(r["id"].rsplit("-",1)[1]):r["sql"] for r in map(json.loads,file)
                  if "/xml.sql:statement-" in r["id"] and r["id"].rsplit("-",1)[1] in {"217","224"}}
    assert set(source) == {217,224}
    expected = {
        217:[dict(id=5,_id=1,country_name="Peru",country_id="PE",region_id=2,size=99,unit="km",premier_name="not specified"),
             dict(id=9,_id=2,country_name="Japan",country_id=None,region_id=None,size=None,unit=None,premier_name="J")],
        224:[{"a":10}]}
    for i, original in source.items():
        rendered = subprocess.run([str(binary),"--postgres"],input=original,capture_output=True,text=True,check=True).stdout
        for sql in (original, rendered):
            report = cli(binary, ["--assurance","contract","--schema",str(schema)],sql,0)
            assert report["status"] == "valid" and report["evidence"] == "declarative-derivation", (i,sql,report)
            # Execute the entire CREATE VIEW statement as supplied before inspecting its catalog entry.
            name = f"xmltableview{1 if i==217 else 2}"
            assert report["outputViews"] == [dict(schema="public",name=name)], report
            command = "BEGIN; " + SETUP + sql.strip().rstrip(";") + "; " + """
SELECT json_agg(json_build_object('name',attname,'type',format_type(atttypid,atttypmod),
 'nullable',NOT attnotnull,'collation',(SELECT collname FROM pg_collation WHERE oid=attcollation)) ORDER BY attnum)
FROM pg_attribute WHERE attnum>0 AND attrelid='""" + name + """'::regclass;
SELECT json_agg(row_to_json(t)) FROM """ + name + " t; ROLLBACK;"
            rows = run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input=command).stdout.splitlines()
            assert list(map(json.loads,rows)) == [
                [dict(c,type=native_type(c["type"])) for c in report["viewColumns"]],expected[i]], (i,report,rows)


def scoped():
    projection = "SELECT z.n"
    for depth in (2, 3, 5):
        names = list("defgh"[:depth])
        for lateral in ("", "LATERAL "):
            for doc in [n + ".data" for n in names] + ["data"]:
                xml = lateral + "XMLTABLE('/ROWS/ROW' PASSING " + doc + " COLUMNS n FOR ORDINALITY) z"
                source = xml
                for n in reversed(names):
                    source = "xmldata " + n + " CROSS JOIN " + (source if n == names[-1] else "(" + source + ")")
                yield (projection + " FROM " + source, "42702" if doc == "data" else "00000")



def scope_controls(binary, pg, schema):
    observations = []
    for query, state in scoped():
        rendered = cli(binary, ["--render-assurance", "postgres"], query, 0)["sql"]
        for sql in (query, rendered):
            for tier in ("contract", "checked"):
                args = ["--assurance",tier,"--schema",str(schema)]
                report = cli(binary, args, sql, int(state != "00000"))
                if state == "00000":
                    assert report["status"] == ("valid" if tier == "contract" else "checked"), (sql,report)
                    if tier == "contract":
                        assert report["typePrecision"] == "exact", (sql,report)
                        assert report_columns(report) == fields(INT("n",False)), (sql,report)
                    else:
                        assert report["typePrecision"] == "family", (sql,report)
                        assert report["outputColumns"] == [{"name":"n","nullable":False,"type":"int"}], (sql,report)
                else:
                    assert report["status"] == ("invalid" if tier == "contract" else "rejected"), report
                    assert report["diagnostic"]["code"] == "postgresql."+state, (sql,report)
            answer = [state,fields(INT("n")),"00000",[{"n":1},{"n":2}]] if state == "00000" else [state]
            observations.append((sql,answer))
    for (sql,expected),result in zip(observations,native(pg,[s for s,_ in observations]),strict=True):
        assert expected == result, (sql,expected,result)
    return len(observations)


def parameter_control(binary,pg):
    declarations="text,text,pg_catalog.xml,text,text"
    def query(slots):
        ns,path,doc,col,default=slots
        return f"SELECT * FROM XMLTABLE(XMLNAMESPACES({ns} AS n), {path} PASSING {doc} COLUMNS x text PATH {col} DEFAULT {default})"
    source=query(["?"]*5)
    native_source=query([f"${i}" for i in range(1,6)])
    rendered=cli(binary,["--render-assurance","postgres"],source,0)
    assert [slot["target"] for slot in rendered["parameterMap"]]==[1,2,3,4,5],rendered
    for q in (source,rendered["sql"]):
        report=cli(binary,["--assurance","contract","--param-types",declarations],q,0)
        assert report_columns(report)==fields(TEXT("x")),report
        command=("PREPARE bound("+declarations+") AS "+(native_source if q==source else q).rstrip(";")+"; "
                 "EXECUTE bound('urn:rows','/n:rows/n:row','<rows xmlns=\"urn:rows\"><row/></rows>',"
                 "'n:missing','fallback');")
        assert run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input=command).stdout.splitlines()==["fallback"]



def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path,default=ROOT/".lake/build/bin/sqlean")
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args()
    records=[]
    with tempfile.TemporaryDirectory() as tmp, connection(args) as pg:
        schema=Path(tmp)/"schema.json"
        schema.write_text(json.dumps(SCHEMA))
        for query, cols, state, rows in VALID:
            rendered=cli(args.binary,["--render-assurance","postgres"],query,0)["sql"]
            for source in (query,rendered):
                report=cli(args.binary,["--assurance","contract","--schema",str(schema)],source,0)
                assert report["status"]=="valid" and report["evidence"]=="declarative-derivation", (source,report)
                assert report_columns(report)==cols, (source,report,cols)
                records.append((source,["00000",[dict(c,nullable=True) for c in cols],state,rows]))
        for query,state in INVALID:
            rendered=cli(args.binary,["--render-assurance","postgres"],query,0)["sql"]
            for source in (query,rendered):
                report=cli(args.binary,["--assurance","contract","--schema",str(schema)],source,1)
                assert report["status"]=="invalid" and report["diagnostic"]["code"]=="postgresql."+state, (source,report)
                records.append((source,[state]))
        for source in SYNTAX:
            proc=subprocess.run([str(args.binary),"--postgres"],input=source,capture_output=True,text=True)
            assert proc.returncode != 0, source
            records.append((source,["42601"]))
        for setting in ("content","document"):
            for (source,expected),result in zip(records,native(pg,[q for q,_ in records],setting),strict=True):
                assert result==expected, (setting,source,result,expected)
        pinned_views(args.binary,pg,schema)
        nested = scope_controls(args.binary,pg,schema)
        parameter_control(args.binary,pg)
    print(f"PASS: {len(VALID)} typed XMLTABLE queries, {len(INVALID)} refutations, {len(SYNTAX)} parser boundaries, "
          f"{2*len(records)} native comparisons, {nested} nested scope checks, two stored upstream XMLTABLE view catalogs and ordered results.")


if __name__=="__main__":
    main()
