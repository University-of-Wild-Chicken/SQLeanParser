#!/usr/bin/env python3
"""Compare PostgreSQL 16 window frame analysis, stored types and ordered execution."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_pg_expression_forms_cli import cli
from check_postgresql_cli import ROOT, connection, run, sql_literal


TYPES = {"id":"int", "k":"int", "v":"int", "s":"text", "d":"date"}
SCHEMA = {"tables":[{"name":"frame_data","columns":[{"name":k,"type":t} for k,t in TYPES.items()]},
                    {"name":"tenk1","columns":[{"name":"unique1","type":"int"},{"name":"four","type":"int"}]}]}
SETUP = """
CREATE TABLE frame_data(id integer,k integer,v integer,s text,d date);
INSERT INTO frame_data VALUES (1,1,10,'a','2001-01-01'),(2,1,20,'b','2001-01-01'),
 (3,2,30,'c','2001-01-02'),(4,4,40,'d','2001-01-04');
CREATE TABLE tenk1(unique1 int,four int);
INSERT INTO tenk1 SELECT i,i%4 FROM generate_series(1,5) i;
"""
OBSERVE = """
CREATE FUNCTION pg_temp.frame_observe(q text) RETURNS text LANGUAGE plpgsql AS $$
DECLARE att record; rows json; state text := '00000';
BEGIN
  EXECUTE 'CREATE TEMP VIEW framed AS '||q;
  SELECT attname,format_type(atttypid,atttypmod) AS type,
   (SELECT collname FROM pg_collation WHERE oid=attcollation) AS collation INTO STRICT att
    FROM pg_attribute WHERE attrelid='pg_temp.framed'::regclass AND attnum=2;
  BEGIN EXECUTE 'SELECT json_agg(val ORDER BY id) FROM framed' INTO rows;
  EXCEPTION WHEN OTHERS THEN state:=SQLSTATE; END;
  DROP VIEW framed;
  RETURN json_build_array('00000',att.attname,att.type,att.collation,state,rows)::text;
EXCEPTION WHEN OTHERS THEN RETURN json_build_array(SQLSTATE)::text;
END $$;
"""


def query(expr):
    return "SELECT id, " + expr + " AS val FROM frame_data"


# SQL type, nullable, stored collation, execution SQLSTATE and all rows in id order.
VALID = [
    ("sum(v) OVER (ORDER BY id ROWS BETWEEN 1 PRECEDING AND 1 FOLLOWING)", "bigint",True,None,"00000",[30,60,90,70]),
    ("sum(v) OVER (ORDER BY k GROUPS BETWEEN 1 PRECEDING AND CURRENT ROW)", "bigint",True,None,"00000",[30,30,60,70]),
    ("sum(v) OVER (ORDER BY k RANGE 1 PRECEDING)", "bigint",True,None,"00000",[30,30,60,40]),
    ("sum(v) OVER (ORDER BY d RANGE INTERVAL '1 day' PRECEDING)", "bigint",True,None,"00000",[30,30,60,40]),
    ("sum(v) OVER (ORDER BY k RANGE BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING EXCLUDE TIES)",
     "bigint",True,None,"00000",[80,90,100,100]),
    ("sum(v) OVER (ORDER BY k RANGE BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING EXCLUDE GROUP)",
     "bigint",True,None,"00000",[70,70,70,60]),
    ("sum(v) OVER (ROWS BETWEEN CURRENT ROW AND CURRENT ROW EXCLUDE CURRENT ROW)", "bigint",True,None,"00000",[None]*4),
    ("sum(v) OVER (ORDER BY id ROWS 1.1 PRECEDING EXCLUDE NO OTHERS)", "bigint",True,None,"00000",[10,30,50,70]),
    ("sum(v) OVER (ORDER BY id ROWS BETWEEN 2 PRECEDING AND 3 PRECEDING)", "bigint",True,None,"00000",[None]*4),
    ("count(*) FILTER (WHERE v>20) OVER (ORDER BY id ROWS UNBOUNDED PRECEDING)", "bigint",False,None,"00000",[0,0,1,2]),
    ("min(s) OVER (ORDER BY id ROWS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING)", "text",True,"default","00000",["a","b","c","d"]),
    ("row_number() OVER (ORDER BY id ROWS CURRENT ROW)", "bigint",False,None,"00000",[1,2,3,4]),
    ("rank() OVER (ORDER BY k)", "bigint",False,None,"00000",[1,1,3,4]),
    ("pg_catalog.dense_rank() OVER (ORDER BY k)", "bigint",False,None,"00000",[1,1,2,3]),
    ("percent_rank() OVER (ORDER BY k)", "double precision",False,None,"00000",[0,0,2/3,1]),
    ("cume_dist() OVER (ORDER BY k)", "double precision",False,None,"00000",[0.5,0.5,0.75,1]),
    ("sum(v) OVER (ORDER BY id ROWS NULL PRECEDING)", "bigint",True,None,"22004",None),
    ("sum(v) OVER (ORDER BY id ROWS -1 PRECEDING)", "bigint",True,None,"22013",None),
]
INVALID = [
    ("sum(v) OVER (GROUPS CURRENT ROW)", "42P20"),
    ("sum(v) OVER (RANGE 1 PRECEDING)", "42P20"),
    ("sum(v) OVER (ROWS TRUE PRECEDING)", "42804"),
    ("sum(v) OVER (ORDER BY k GROUPS INTERVAL '1 day' PRECEDING)", "42804"),
    ("sum(v) OVER (ROWS v PRECEDING)", "42P10"),
    ("sum(v) OVER (ORDER BY k RANGE v PRECEDING)", "42P10"),
    ("sum(v) OVER (ORDER BY s RANGE 1 PRECEDING)", "0A000"),
    ("sum(v) OVER (ORDER BY k RANGE 0.1 PRECEDING)", "0A000"),
    ("sum(v) OVER (ORDER BY d RANGE 1 PRECEDING)", "0A000"),
    ("sum(DISTINCT v) OVER (ORDER BY k)", "0A000"),
    ("count(*) FILTER (WHERE v) OVER (ORDER BY id)", "42804"),
]
GRAMMAR = [
    "sum(v) OVER (ROWS UNBOUNDED FOLLOWING)", "sum(v) OVER (ROWS 1 FOLLOWING)",
    "sum(v) OVER (ROWS BETWEEN CURRENT ROW AND 1 PRECEDING)",
    "sum(v) OVER (ROWS BETWEEN 1 FOLLOWING AND CURRENT ROW)",
    "sum(v) OVER (ROWS BETWEEN UNBOUNDED FOLLOWING AND UNBOUNDED FOLLOWING)",
    "sum(v) OVER (ROWS BETWEEN CURRENT ROW AND UNBOUNDED PRECEDING)",
]


def routines(binary, pg, schema):
    with (ROOT/"fixtures/statement_families/concrete.jsonl").open() as file:
        functions={r["id"].rsplit("-",1)[1]:r["sql"] for r in map(json.loads,file)
                   if r["id"] in {f"statement-family:postgres:src/test/regress/sql/window.sql:statement-{k}" for k in (127,131)}}
    assert set(functions)=={"127","131"}
    for key,original in functions.items():
        rendered=subprocess.run([str(binary),"--postgres"],input=original,text=True,capture_output=True,check=True).stdout
        for sql in (original,rendered):
            report=cli(binary,["--assurance","contract","--schema",str(schema)],sql,0)
            assert report["status"]=="valid" and report["evidence"]=="declarative-derivation",report
            name="unbounded_syntax_test"+("1a" if key=="127" else "2a")
            result=run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input="BEGIN; "+SETUP+sql.strip().rstrip(";")+"; "
                f"SELECT pg_get_function_result('{name}(int)'::regprocedure); "
                f"SELECT json_agg(json_build_array(a,b,c) ORDER BY b) FROM {name}(1); ROLLBACK;").stdout.splitlines()
            assert result[0]=="TABLE(a integer, b integer, c integer)",result
            values=[3,6,9,12,9] if key=="127" else [15]*5
            assert json.loads(result[1])==[[v,i,i%4] for i,v in enumerate(values,1)],result
    # A query column shadows a same-named SQL argument and therefore becomes
    # a forbidden Var in a frame offset.
    sql=functions["127"].replace("(x int)","(unique1 int)").replace("x preceding","unique1 preceding").replace("x following","unique1 following")
    report=cli(binary,["--assurance","contract","--schema",str(schema)],sql,1)
    assert report["diagnostic"]["code"]=="postgresql.42P10",report
    proc=run([*pg,"-XqAt","-v","VERBOSITY=sqlstate"],input="BEGIN; "+SETUP+sql+" ROLLBACK;")
    assert "42P10" in proc.stderr,proc.stderr


def offset_matrix(binary, pg):
    keys = ("smallint", "int", "bigint", "real", "double precision", "numeric(7,2)",
            "date", "time", "timetz", "timestamp", "timestamptz", "interval", "text", "bool", "uuid")
    offsets = ("smallint", "int", "bigint", "real", "double precision", "numeric",
               "date", "time", "interval", "text", "bool", "uuid")
    records = []
    aliases = []
    for kind, key in [("range", k) for k in keys] + [("rows", "int"), ("groups", "int")]:
        extra = () if kind == "range" else ("timetz", "timestamp", "timestamptz", "time(1)", "interval year to month")
        for offset in offsets + extra:
            sql = (f"SELECT 1 AS id, sum(1) OVER (ORDER BY k {kind} NULL::{offset} PRECEDING) AS val "
                   f"FROM (SELECT NULL::{key} AS k) d")
            proc = subprocess.run([str(binary),"--assurance","contract"],input=sql,text=True,capture_output=True,timeout=20)
            report = json.loads(proc.stdout)
            assert (report["status"],proc.returncode) in {("valid",0),("invalid",1),("unsupported",3)}, (sql,report)

            records.append((sql,report))
            if kind != "range" and offset in ("date","time","uuid") + extra:
                rendered = cli(binary,["--render-assurance","postgres"],sql,0)["sql"]
                paired = cli(binary,["--assurance","contract"],rendered,1)
                assert paired == report and paired["diagnostic"]["code"] == "postgresql.42804", (sql,paired)
                aliases.append(rendered)
    observations = run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input=OBSERVE+"\n"+"\n".join(
        "SELECT pg_temp.frame_observe("+sql_literal(q)+");" for q,_ in records)).stdout.splitlines()
    paired = run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input=OBSERVE+"\n"+"\n".join(
        "SELECT pg_temp.frame_observe("+sql_literal(q)+");" for q in aliases)).stdout.splitlines()
    assert len(aliases) == 16 and [json.loads(line) for line in paired] == [["42804"]]*16, paired
    counts={k:0 for k in ("valid","invalid","unsupported")}
    for (sql,report),line in zip(records,observations,strict=True):
        native=json.loads(line)
        status=report["status"]
        counts[status]+=1
        if status=="valid":
            assert native[:4]==["00000","val","bigint",None] and report["outputColumns"][1]==dict(
                name="val",type="bigint",nullable=True),(sql,report,native)
        elif status=="invalid":
            assert native==[report["diagnostic"]["code"].removeprefix("postgresql.")],(sql,report,native)
    assert counts == {"valid":49, "invalid":165, "unsupported":0}, counts
    return counts


def parameters(binary,pg,schema):
    def bound(slots):
        val,guard,left,right=slots
        return query(f"sum({val}) FILTER (WHERE {guard}) OVER (ORDER BY id ROWS BETWEEN {left} PRECEDING AND {right} FOLLOWING)")
    source=bound(["?"]*4)
    native_src=bound([f"${i}" for i in range(1,5)])
    rendered=cli(binary,["--render-assurance","postgres"],source,0)
    assert [s["target"] for s in rendered["parameterMap"]]==[1,2,3,4],rendered
    for sql,pg_sql in ((source,native_src),(rendered["sql"],rendered["sql"])):
        report=cli(binary,["--assurance","contract","--schema",str(schema),"--param-types","int,bool,int,int"],sql,0)
        assert report["outputColumns"][1]==dict(name="val",type="bigint",nullable=True),report
        observed=run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input="BEGIN; "+SETUP+
            "PREPARE frameparams(int,bool,int,int) AS SELECT json_agg(val ORDER BY id) FROM ("+
            pg_sql.strip().rstrip(";")+") q; EXECUTE frameparams(7,true,1,0); ROLLBACK;").stdout.strip()
        assert json.loads(observed)==[7,14,14,14],observed


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path,default=ROOT/".lake/build/bin/sqlean")
    parser.add_argument("--local-bin", required=True)
    args=parser.parse_args()
    records=[]
    with tempfile.TemporaryDirectory() as directory, connection(args) as pg:
        schema=Path(directory)/"catalog.json"
        schema.write_text(json.dumps(SCHEMA))
        for expr,typ,nullable,collation,state,values in VALID:
            src=query(expr)
            rendered=cli(args.binary,["--render-assurance","postgres"],src,0)["sql"]
            for sql in (src,rendered):
                report=cli(args.binary,["--assurance","contract","--schema",str(schema)],sql,0)
                assert report["evidence"]=="declarative-derivation" and report["outputColumns"][1]==dict(name="val",type=typ,nullable=nullable), (sql,report)
                assert report["outputCollations"]==[None,collation],(sql,report)
                records.append((sql,["00000","val",typ,collation,state,values]))
        for expr,state in INVALID:
            src=query(expr)
            rendered=cli(args.binary,["--render-assurance","postgres"],src,0)["sql"]
            for sql in (src,rendered):
                report=cli(args.binary,["--assurance","contract","--schema",str(schema)],sql,1)
                assert report["diagnostic"]["code"]=="postgresql."+state,(sql,report)
                records.append((sql,[state]))
        for expr in GRAMMAR+["sum(v) OVER (ORDER BY k GROUPS INTERVAL '1 day' FOLLOWING)"]:
            sql=query(expr)
            rejected=subprocess.run([str(args.binary),"--postgres"],input=sql,text=True,capture_output=True)
            assert rejected.returncode==1,(sql,rejected.stdout)
            records.append((sql,["42P20"]))
        out=run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input="BEGIN; "+SETUP+OBSERVE+"\n"+
                "\n".join("SELECT pg_temp.frame_observe("+sql_literal(q)+");" for q,_ in records)+"\nROLLBACK;").stdout.splitlines()
        for (sql,expected),actual in zip(records,out,strict=True):
            assert json.loads(actual)==expected,(sql,expected,actual)
        routines(args.binary,pg,schema)
        parameters(args.binary,pg,schema)
        matrix=offset_matrix(args.binary,pg)
    print(f"PASS: {len(records)} source/canonical PostgreSQL window-frame comparisons, both stored upstream routines, "
          "their declared row descriptors and all ordered results, routine shadowing, four bound parameters, "
          f"and {sum(matrix.values())} key/offset combinations ({matrix}).")


if __name__=="__main__":
    main()
