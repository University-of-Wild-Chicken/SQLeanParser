#!/usr/bin/env python3
"""Compare ALTER SYSTEM's ordered postgresql.auto.conf contents and effective privileges."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-alter-system-v0.1"
ADMIN = "sqlean_test"
READER = "config_editor"
CATALOG = """SELECT coalesce(json_agg(json_build_array(name,setting) ORDER BY seqno),'[]')
 FROM pg_file_settings WHERE sourcefile=current_setting('data_directory')||'/postgresql.auto.conf'"""
SETTINGS = """SELECT json_agg(json_build_object('name',lower(name),'mayAlter',
 has_parameter_privilege(%s,name,'ALTER SYSTEM'),'fileAllowed',context <> 'internal' AND name <> 'config_file',
 'domain',CASE vartype WHEN 'bool' THEN '"boolean"'::json WHEN 'integer' THEN
 json_build_object('integer',json_build_object('low',min_val::int,'high',max_val::int))
 WHEN 'enum' THEN json_build_object('enumerated',json_build_object('values',enumvals))
 ELSE '"opaque"'::json END) ORDER BY name)
 FROM pg_settings WHERE name IN ('enable_seqscan','enable_indexscan','work_mem','block_size',
 'config_file','log_min_messages','application_name')"""

CASES = [
    (ADMIN,"ALTER SYSTEM SET enable_seqscan TO 'OfF'",None),
    (ADMIN,'ALTER SYSTEM SET "Enable_SeqScan" = true',None),
    (ADMIN,"ALTER SYSTEM SET enable_indexscan = false",None),
    (ADMIN,"ALTER SYSTEM SET work_mem = 8192",None),
    (ADMIN,"ALTER SYSTEM SET work_mem = 0x100",None),
    (ADMIN,"ALTER SYSTEM SET log_min_messages TO debug2",None),
    (ADMIN,"ALTER SYSTEM SET enable_seqscan = no",None),
    (ADMIN,"ALTER SYSTEM SET enable_seqscan = DEFAULT",None),
    (ADMIN,"ALTER SYSTEM RESET work_mem",None),
    (ADMIN,"ALTER SYSTEM RESET application_name",None),
    (ADMIN,"ALTER SYSTEM SET enable_seqscan = 'maybe'","22023"),
    (ADMIN,"ALTER SYSTEM SET enable_seqscan = ON, OFF","22023"),
    (ADMIN,"ALTER SYSTEM SET work_mem TO -1","22023"),
    (ADMIN,"ALTER SYSTEM SET log_min_messages TO absent","22023"),
    (ADMIN,"ALTER SYSTEM RESET block_size","55P02"),
    (ADMIN,"ALTER SYSTEM SET config_file TO '/unused'","55P02"),
    (READER,"ALTER SYSTEM SET enable_seqscan TO off",None),
    (READER,"ALTER SYSTEM RESET enable_seqscan",None),
    (READER,"ALTER SYSTEM SET enable_indexscan TO on","42501"),
    (READER,"ALTER SYSTEM RESET ALL","42501"),
    (ADMIN,"ALTER SYSTEM RESET ALL",None),
]


def execute(psql, actor, sql, code, in_block=False):
    argv = [*psql,"-XAtq","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose","-c","SET ROLE "+actor]
    if in_block:
        argv += ["-c","BEGIN"]
    p = subprocess.run([*argv,"-c",sql],capture_output=True,text=True,timeout=30)
    if code:
        assert p.returncode and "ERROR:  "+code+":" in p.stderr,(sql,p)
    else:
        assert not p.returncode,(sql,p)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin",required=True)
    args = ap.parse_args()
    registry = ROOT / "fixtures/statement_families/concrete.jsonl"
    sources = [r["sql"] for r in map(json.loads,registry.read_text().splitlines()) if r["grammar_family"] == "AlterSystemStmt"]
    for sql in sources:
        rendered = canonical(sql)
        assert canonical(rendered)==rendered,sql
    for render in (False,True):
        with connection(args) as psql, TemporaryDirectory() as d:
            native(psql,"CREATE ROLE "+READER+"; GRANT ALTER SYSTEM ON PARAMETER enable_seqscan TO "+READER)
            path = Path(d)/"state.json"
            for actor,sql,code in CASES:
                entries = json.loads(native(psql,CATALOG))
                parameters = json.loads(native(psql,SETTINGS % ("'"+actor+"'")))
                setup = {"superuser":actor==ADMIN,"parameters":parameters,"entries":entries}
                path.write_text(json.dumps({"tables":[],"systemConfigState":setup}))
                command = canonical(sql) if render else sql
                p = invoke(["--assurance","contract","--schema",str(path)],stdin=command)
                r = json.loads(p.stdout)
                status = "invalid" if code else "valid"
                assert (p.returncode,r["status"],r["profile"])==(EXIT_CODES[status],status,PROFILE),(sql,r)
                execute(psql,actor,command,code)
                after = json.loads(native(psql,CATALOG))
                if code:
                    assert r["diagnostic"]["code"]=="postgresql."+code and entries==after,(sql,r)
                else:
                    assert r["outputSystemConfigState"]==dict(setup,entries=after),(sql,r,after)
            tx=Path(d)/"tx.json"
            tx.write_text(json.dumps({"phase":"active"}))
            sql="ALTER SYSTEM RESET ALL"
            p=invoke(["--assurance","contract","--schema",str(path),"--transaction-state",str(tx)],stdin=sql)
            r=json.loads(p.stdout)
            assert r["diagnostic"]["code"]=="postgresql.25001",(sql,r)
            execute(psql,ADMIN,sql,"25001",in_block=True)
    print(f"PASS: {len(sources)} upstream ALTER SYSTEM round trips and {2*(len(CASES)+1)} native configuration and SQLSTATE comparisons")


if __name__ == "__main__":
    main()
