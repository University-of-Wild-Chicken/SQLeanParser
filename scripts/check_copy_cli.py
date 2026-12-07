#!/usr/bin/env python3
"""Compare COPY transfer columns, formatted bytes, mutations and errors with PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import native, canonical
from check_postgresql_cli import ROOT, connection

PROFILE = "sqlean-pg16-copy-v0.1"
CATALOG = """WITH cols AS (
 SELECT c.oid,c.relname,a.attname,a.attnum,a.attgenerated,a.attnotnull,
   format_type(a.atttypid,a.atttypmod) AS type
 FROM pg_class c JOIN pg_attribute a ON a.attrelid=c.oid AND a.attnum>0 AND NOT a.attisdropped
 WHERE c.relnamespace='public'::regnamespace AND c.relkind='r'
), rels AS (
 SELECT oid,relname,json_agg(json_build_object('name',attname,'type',type,'nullable',NOT attnotnull)
   ORDER BY attnum) AS cols, json_agg(attname ORDER BY attnum) FILTER (WHERE attgenerated<>'') AS generated,
   json_agg(attname ORDER BY attnum) FILTER (WHERE has_column_privilege(oid,attnum,'SELECT')) AS selectable,
   json_agg(attname ORDER BY attnum) FILTER (WHERE has_column_privilege(oid,attnum,'INSERT')) AS insertable,
   json_agg(attname ORDER BY attnum) FILTER (WHERE has_column_privilege(oid,attnum,'UPDATE')) AS updatable
 FROM cols GROUP BY oid,relname
)
SELECT json_build_object('tables',(SELECT json_agg(json_build_object('schema','public','name',relname,'exposeUnqualified',pg_table_is_visible(oid),'columns',cols)
 ORDER BY relname) FROM rels),'copyState', json_build_object('database',current_database(),
 'readFiles',pg_has_role('pg_read_server_files','USAGE'),'writeFiles',pg_has_role('pg_write_server_files','USAGE'),
 'runPrograms',pg_has_role('pg_execute_server_program','USAGE'),
 'relations',(SELECT json_agg(json_build_object('schema','public','name',relname,
 'selectable',coalesce(selectable,'[]'),'insertable',coalesce(insertable,'[]'),'generated',coalesce(generated,'[]'),
 'updatable',coalesce(updatable,'[]'),'deletable',has_table_privilege(oid,'DELETE'),
 'rowSecurity',row_security_active(oid),'freezeEligible',false) ORDER BY relname) FROM rels)))"""
# The wire bytes are observable independently of the parser's rendering.
OUT = [
    ("COPY public.items TO stdout",["id","label"],b"1\tblue\n2\tred\n"),
    ("COPY items(label,id) TO STDIN CSV HEADER",["label","id"],b"label,id\nblue,1\nred,2\n"),
    ("COPY items TO STDOUT WITH CSV FORCE QUOTE label DELIMITER '|'",["id","label"],b'1|"blue"\n2|"red"\n'),
    ("COPY items(id) TO STDOUT USING DELIMITERS ';'",["id"],b"1\n2\n"),
    ("COPY (SELECT label AS color,id FROM items ORDER BY id DESC) TO STDOUT (FORMAT csv, HEADER)",
      ["color","id"],b"color,id\nred,2\nblue,1\n"),
    ("COPY generated TO STDOUT (FORMAT csv, HEADER)",["id"],b"id\n1\n"),
    ("COPY (DELETE FROM items WHERE id=1 RETURNING label) TO STDOUT",["label"],b"blue\n"),
    ("COPY (UPDATE items SET id=3 WHERE id=1 RETURNING id,label) TO STDOUT",["id","label"],b"3\tblue\n"),
    ("COPY (INSERT INTO items(id) VALUES(7) RETURNING id) TO STDOUT",["id"],b"7\n"),
]
IN = [
    ("COPY items FROM stdin (FORMAT csv, HEADER match, DEFAULT 'default')",
     b"id,label\n5,default\n6,white\n", ["id","label"], "1:blue,2:red,5:auto,6:white"),
    ("COPY items(label,id) FROM stdout DELIMITER '|'",b"green|9\n",["label","id"],"1:blue,2:red,9:green"),
    ("COPY items FROM stdin WHERE id>5",b"4\texclude\n7\tyes\n",["id","label"],"1:blue,2:red,7:yes"),
    ("COPY items FROM stdin WITH (FORMAT csv,FORCE_NOT_NULL(label))",b"9,\n",["id","label"],"1:blue,2:red,9:"),
    ("COPY generated(id) FROM stdin",b"4\n",["id"],"1:3,4:6"),
]
INVALID = [
    ("COPY items(nope) TO stdout","42703"),("COPY items(id,id) FROM stdin","42701"),
    ("COPY generated(calculated) TO stdout","42P10"),("COPY items TO stdout (format 'CSV')","22023"),
    ("COPY items TO stdout (FORMAT csv,FORMAT csv)","42601"),("COPY items TO stdout (header match)","0A000"),
    ("COPY items TO stdout (format binary,delimiter ',')","42601"),("COPY items TO stdout (format binary,header)","0A000"),
    ("COPY items TO stdout (delimiter 'é')","0A000"),("COPY items TO stdout (delimiter 'a')","22023"),
    ("COPY items TO stdout (format csv,quote ',')","22023"),("COPY items TO stdout (escape '!')","0A000"),
    ("COPY items TO stdout (format csv,force_null(id))","0A000"),("COPY items FROM stdin (format csv,force_quote *)","0A000"),
    ("COPY items TO stdout (format csv,force_quote true)","22023"),("COPY items(id) TO stdout (format csv, force_quote(label))","42P10"),
    ("COPY items TO stdout (format csv,force_quote(absent))","42703"),("COPY items TO stdout (format csv,force_quote(id,id))","42701"),
    ("COPY items TO stdout (default 'X')","0A000"),("COPY items FROM stdin (null 'X',default 'X')","0A000"),
    ("COPY items TO 'relative-file'","42602"),("COPY (UPDATE items SET id=0) TO stdout","0A000"),
    ("COPY (SELECT 1 INTO TEMP ignored) TO STDOUT","0A000"),
    ("COPY (SELECT 1 INTO ignored UNION SELECT 2) TO stdout","0A000"),
    ("COPY (MERGE INTO items USING generated s ON items.id=s.id WHEN MATCHED THEN DELETE) TO stdout","0A000"),
]
ROLE = [
    ("COPY items(id) TO STDOUT",None),("COPY items TO STDOUT","42501"),
    ("COPY items(id) FROM STDIN",None),("COPY items(label) FROM STDIN","42501"),
    ("COPY items TO '/dev/null'","42501"),("COPY items FROM PROGRAM 'true'","42501"),
    ("COPY restricted FROM STDIN","0A000"),
]
RESET = """TRUNCATE items,generated; INSERT INTO items VALUES (1,'blue'),(2,'red');
INSERT INTO generated(id) VALUES(1)"""
SETUP = """CREATE ROLE reader; CREATE TABLE items(id int,label text DEFAULT 'auto');
CREATE TABLE generated(id int,calculated int GENERATED ALWAYS AS (id+2) STORED);
CREATE TABLE restricted(id int); ALTER TABLE restricted ENABLE ROW LEVEL SECURITY;
GRANT SELECT(id),INSERT(id) ON items TO reader; GRANT SELECT,INSERT ON restricted TO reader"""


def execute(psql, role, sql, data=b"", error=None):
    proc = subprocess.run([*psql, "-XAtq", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose",
                           "-c", "SET ROLE "+role, "-c", sql], input=data, capture_output=True, timeout=10)
    if error:
        assert proc.returncode and ("ERROR:  "+error+":").encode() in proc.stderr,(sql,error,proc.stderr)
    else:
        assert proc.returncode == 0,(sql,proc.stderr)
    return proc.stdout


def certify(sql, path, error=None):
    result=invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
    assert result.stdout,(sql,result.stderr)
    r=json.loads(result.stdout)
    status="invalid" if error else "valid"
    assert (result.returncode,r["profile"],r["status"]) == (EXIT_CODES[status],PROFILE,status),(sql,r)
    if error:
        assert r["diagnostic"]["code"]=="postgresql."+error,(sql,r)
        return []
    assert r["outputColumns"]==[] and r["copyOptions"]["encoding"]=="UTF8",(sql,r)
    return [c["name"] for c in r["copyColumns"]]


def run(psql, render, directory):
    native(psql,SETUP)
    path=Path(directory)/"metadata.json"
    root="sqlean_test"
    path.write_text(native(psql,CATALOG))
    for text,cols,expected in OUT:
        native(psql,RESET)
        sql=render(text)
        assert certify(sql,path)==cols,text
        assert execute(psql,root,sql)==expected,text
    for text,data,cols,expected in IN:
        native(psql,RESET)
        sql=render(text)
        assert certify(sql,path)==cols,text
        execute(psql,root,sql,data)
        rel="generated" if "generated" in text else "items"
        val="calculated" if rel=="generated" else "label"
        actual=native(psql,f"SELECT string_agg(id||':'||{val},',' ORDER BY id) FROM {rel}")
        assert expected==actual,(text,expected,actual)
    transfer=render("COPY BINARY items(id) TO stdout")
    native(psql,RESET)
    assert certify(transfer,path)==["id"]
    raw=execute(psql,root,transfer)
    assert raw[:19]==b"PGCOPY\n\xff\r\n\0"+bytes(8) and raw[19:]==struct.pack(">hiihiih",1,4,1,1,4,2,-1)
    for text,code in INVALID:
        sql=render(text)
        certify(sql,path,code)
        execute(psql,root,sql,error=code)
    path.write_text(native(psql,"SET ROLE reader;"+CATALOG))
    for text,code in ROLE:
        sql=render(text)
        certify(sql,path,code)
        execute(psql,"reader",sql,error=code)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin",required=True)
    args=ap.parse_args()
    reg=ROOT/"fixtures/statement_families/concrete.jsonl"
    sources=[r["sql"] for r in map(json.loads,reg.read_text().splitlines()) if r["grammar_family"]=="CopyStmt"]
    passed=0
    for src in sources:
        res=invoke(["--postgres"],stdin=src)
        if not res.returncode:
            assert canonical(res.stdout)==res.stdout.strip(),src
            passed+=1
    assert len(sources)==50 and passed==50,(len(sources),passed)
    for render in (lambda s:s, canonical):
        with connection(args) as psql, TemporaryDirectory() as directory:
            run(psql,render,directory)
    print(f"PASS: {passed}/{len(sources)} pinned COPY statements round-trip; "
          f"{2*(len(OUT)+len(IN)+len(INVALID)+len(ROLE)+1)} original/canonical native byte, catalog, privilege and SQLSTATE checks")


if __name__=="__main__":
    main()
