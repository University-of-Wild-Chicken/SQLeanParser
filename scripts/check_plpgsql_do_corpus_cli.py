#!/usr/bin/env python3
"""Compare all 50 pinned DoStmt bodies on PostgreSQL and exercise prepared catalog cases."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_assurance_cli import EXE, ROOT, invoke
from check_plpgsql_query_cli import report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native
from check_session_guc_cli import seed

FIXTURES = ROOT / "fixtures/statement_families"


def source_cases():
    rows = [json.loads(s) for s in (FIXTURES/"concrete.jsonl").read_text().splitlines()]
    cases = [r for r in rows if r["grammar_family"]=="DoStmt"]
    assert len({r["id"] for r in cases}) == len(cases) == 50
    for r in cases:
        contents = (FIXTURES/"sources"/r["source"]/r["source_file"]).read_text()
        sql = contents[r["source_start"]:r["source_end"]]
        assert sql == r["raw_sql"] == r["sql"] and hashlib.sha256(sql.encode()).hexdigest() == r["sql_sha256"]
    return cases


def outcome(pg,sql):
    # Each invocation gets a separate backend in this fixture's disposable cluster.
    result = subprocess.run([*pg,"-XAtq","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose"],
        input="BEGIN; SET LOCAL statement_timeout='5s';\n"+sql+";\nROLLBACK;",capture_output=True,text=True,timeout=15)
    if not result.returncode:
        return "00000"
    match = re.search(r"(?m)^ERROR:  ([0-9A-Z]{5}):",result.stderr)
    assert match and match[1] != "57014", (sql,result.stderr)
    return match[1]


def table(name, cols):
    return dict(name=name,schema="public",exposeUnqualified=True,
                columns=[dict(name=n,type=t,nullable=True) for n,t in cols])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin",required=True)
    parser.add_argument("--report-json",type=Path)
    args = parser.parse_args()
    binary_hash = hashlib.sha256(EXE.read_bytes()).hexdigest()
    rows = source_cases()
    with connection(args) as pg,tempfile.TemporaryDirectory() as tmp:
        version = int(native(pg,"SHOW server_version_num"))
        assert version//10000 == 16
        evidence = []
        for r in rows:
            source = r["sql"]
            printed = canonical(source)
            assert canonical(printed) == printed, r["id"]
            first,second = outcome(pg,source),outcome(pg,printed)
            assert first==second,(r["id"],first,second)
            result = invoke(["--assurance","contract"],stdin=source)
            doc = json.loads(result.stdout)
            evidence.append(dict(id=r["id"],source=r["source_url"],sqlSha256=r["sql_sha256"],
                                 printedSha256=hashlib.sha256(printed.encode()).hexdigest(),postgres=first,
                                 emptyCatalog=doc["status"],diagnostic=doc.get("diagnostic",{}).get("code")))
        path = Path(tmp)/"schema.json"
        io_state = seed(pg)
        io_state["phase"]="active"
        names = ["brin_summarize","brin_summarize_bloom","brin_summarize_multi"]
        native(pg,"CREATE TABLE authors(id int); CREATE TABLE target(tid int,balance int); CREATE TABLE source(sid int,delta int);"
                  "INSERT INTO target VALUES(1,30); INSERT INTO source VALUES(1,7);" +
                  "".join("CREATE TABLE "+n+"(value int) WITH (fillfactor=10);" for n in names))
        heaps = json.loads(native(pg,"""SELECT json_agg(json_build_object('oid',c.oid::bigint,'schema',n.nspname,
          'name',c.relname,'kind',c.relkind,'accessMethod',am.amname))
          FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace JOIN pg_am am ON am.oid=c.relam
          WHERE n.nspname='public' AND c.relname LIKE 'brin_summarize%'"""))
        tabs = [table("authors",[("id","int")]),table("target",[("tid","int"),("balance","int")]),
                table("source",[("sid","int"),("delta","int")])] + [table(n,[("value","int")]) for n in names]
        path.write_text(json.dumps(dict(tables=tabs,plpgsqlHeaps=heaps,sessionSettings=io_state)))
        for index,query,want in [
            (2,"SELECT count(*) FROM pg_attribute WHERE attrelid='authors'::regclass AND attname='marked_for_processing'","1"),
            (18,"SHOW effective_io_concurrency","50"),(44,"SELECT balance FROM target WHERE tid=1","23"),
            *((i,"SELECT bool_or(ctid > '(2,0)'::tid) FROM "+n,"t") for i,n in zip([38,41,42],names,strict=True)),
        ]:
            source = rows[index-1]["sql"]
            for spelling in (source,canonical(source)):
                report_doc = report(path,spelling)
                if index == 2:
                    assert not report_doc.get("catalogUnchanged",False)
                assert native(pg,"BEGIN;"+spelling+";"+query+";ROLLBACK")==want,(index,spelling)
        for sql,code in [("DO $$BEGIN SET effective_io_concurrency=1001; END$$","22023"),
                         ("DO $$BEGIN MERGE INTO target t USING source s ON absent=s.sid WHEN MATCHED THEN DELETE; END$$","42703")]:
            report(path,sql,"invalid")
            native(pg,sql,code)
        for value in ("bad","(2 ,0)","(2,0 )","(4294967296,0)","(2,65536)"):
            malformed = rows[37]["sql"].replace("'(2, 0)'",f"'{value}'")
            report(path,malformed,"unsupported","tid_input")
            native(pg,malformed,"22P02")
        # A physical heap is extra metadata. The table descriptor alone
        # determines neither the access method nor a valid relation OID.
        for index, name in zip([38,41,42],names,strict=True):
            source = rows[index-1]["sql"]
            path.write_text(json.dumps(dict(tables=tabs)))
            for form in (source, canonical(source)):
                pending = report(path,form,"unsupported","system_column")["staticContract"]
                assert pending["kind"] == "heap-returning" and pending["stage"] == "insert-returning"
                assert (pending["schema"], pending["table"], pending["column"], pending["type"]) == (
                    "public",name,"ctid","tid")
                assert pending["conditions"] and pending["obligations"]
                replay = invoke(["--assurance","checked","--schema",str(path)],stdin=form)
                assert replay.returncode == 3 and json.loads(replay.stdout)["staticContract"] == pending
            actual, = [heap for heap in heaps if heap["name"] == name]
            path.write_text(json.dumps(dict(tables=tabs,plpgsqlHeaps=[actual])))
            report(path,source)
            for incorrect in [[{**actual,"oid":0}], [{**actual,"kind":"v"}], [{**actual,"name":"elsewhere"}],
                              [{**actual,"accessMethod":"other"}], [actual,actual],
                              [actual,{**actual,"name":"elsewhere"}]]:
                path.write_text(json.dumps(dict(tables=tabs,plpgsqlHeaps=incorrect)))
                report(path,source,"unsupported","system_column")
        if args.report_json:
            args.report_json.write_text(json.dumps(dict(executableSha256=binary_hash,postgresqlVersion=version,
                fixtureSha256=hashlib.sha256((FIXTURES/"concrete.jsonl").read_bytes()).hexdigest(),statements=evidence),indent=2)+"\n")
        assert hashlib.sha256(EXE.read_bytes()).hexdigest() == binary_hash
    print(f"50 unchanged DoStmt sources and canonical SQL matched native outcomes: {dict(sorted(Counter(r['postgres'] for r in evidence).items()))}. "
          "Six prepared-catalog cases matched ALTER attributes, SET, MERGE balance and BRIN physical tuple IDs.")


if __name__ == "__main__":
    main()
