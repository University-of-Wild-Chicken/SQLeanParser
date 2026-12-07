#!/usr/bin/env python3
"""Compare persistent PostgreSQL role GUCs with pg_db_role_setting and session placeholders."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import run_batch
from check_role_settings_cli import SNAP, normalized, report


def corpus():
    originals = [r for r in map(json.loads,(ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines())
                 if r["grammar_family"] == "AlterRoleSetStmt"]
    candidates = [r for r in map(json.loads,(ROOT/"fixtures/postgresql_grammar/production_witnesses.jsonl").read_text().splitlines())
                  if r["mode"] == "default" and r["sql"].upper().startswith(("ALTER ROLE","ALTER USER"))]
    generated = [r for r,t in zip(candidates,run_batch(candidates)) if "AlterRoleSetStmt" in t.get("statementFamilies",[])]
    assert (len(originals),len(generated)) == (40,5)
    for row in originals + generated:
        sql=canonical(row["sql"])
        assert canonical(sql)==sql
    return originals, generated


def snapshot(pg, prefix, loaded, edit=""):
    # The same backend that validates the GUC owns the optional placeholder.
    # Prefix reservation is fixed by the explicit LOAD, and SET grants are
    # effective pg_parameter_acl permissions for the role executing the edit.
    catalog = SNAP.replace("OR rolname IN ('new_role','Case Name')","OR rolname = 'regress_ae_role'")
    get = f"""SELECT json_build_object('main',({catalog}), 'custom',json_build_array(
        json_build_object('name','auto_explain.bogus','reservedPrefix',{'true' if loaded else 'false'},
        'current',current_setting('auto_explain.bogus',true),'setGranted',has_parameter_privilege(current_user,'auto_explain.bogus','SET'))))"""
    obj=json.loads(native(pg,'BEGIN;'+prefix+edit+get+'; ROLLBACK;'))
    obj["main"]["roleCatalog"]["settings"]["customParameters"]=obj["custom"]
    return obj["main"]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--local-bin",required=True)
    args=p.parse_args()
    originals,generated=corpus()
    with connection(args) as pg,TemporaryDirectory() as temp:
        path=Path(temp)/"roles.json"
        native(pg,"CREATE ROLE r_empty; CREATE ROLE r_with; ALTER ROLE r_with SET enable_seqscan TO OFF; "
               "CREATE ROLE r_configured; GRANT SET ON PARAMETER auto_explain.bogus TO r_configured; "
               "CREATE ROLE regress_ae_role;")
        # Existing and absent rows differ for RESET: only the former invokes
        # GUCArrayDelete, which may create a placeholder or need SET privilege.
        cases=[
          ("",False,"ALTER ROLE r_empty SET auto_explain.bogus = 1",None),
          ("",False,"ALTER ROLE r_with SET auto_explain.bogus = 'x=y'",None),
          ("",False,"ALTER ROLE r_with RESET auto_explain.bogus",None),
          ("",False,"ALTER ROLE r_empty RESET auto_explain.bogus",None),
          ("",True,"ALTER ROLE r_with RESET auto_explain.bogus",None),
          ("",True,"ALTER ROLE r_with SET auto_explain.bogus = 1","42602"),
          ("",False,"ALTER ROLE r_with SET auto_explain.bogus FROM CURRENT","42704"),
          ("SET auto_explain.bogus='before';",False,"ALTER ROLE r_with SET auto_explain.bogus FROM CURRENT",None),
          ("",False,"ALTER ROLE r_with SET auto_explain.bogus TO 1,2","22023"),
          ("SET LOCAL ROLE r_empty;",False,"ALTER ROLE CURRENT_USER SET auto_explain.bogus = 3","42501"),
          ("SET LOCAL ROLE r_empty;",False,"ALTER ROLE CURRENT_USER RESET auto_explain.bogus",None),
          ("SET LOCAL ROLE r_with;",False,"ALTER ROLE CURRENT_USER RESET auto_explain.bogus","42501"),
          ("SET LOCAL ROLE r_configured;",False,"ALTER ROLE CURRENT_USER SET auto_explain.bogus = 'granted'",None),
          ("",False,"ALTER ROLE r_with SET application_name TO 'other=name'",None),
          ("",False,"ALTER ROLE r_with RESET application_name",None),
          ("",False,"ALTER ROLE r_empty SET TRANSACTION READ ONLY",None),
          ("",False,"ALTER ROLE r_with SET TRANSACTION READ ONLY","42704"),
          ("",False,"ALTER ROLE r_empty SET SESSION CHARACTERISTICS AS TRANSACTION READ WRITE",None),
          ("",False,"ALTER ROLE r_with SET SESSION CHARACTERISTICS AS TRANSACTION READ WRITE","42704"),
          ("",False,"ALTER ROLE r_with SET NAMES DEFAULT",None)]
        for r in generated:
            # witness_1 is used as the database in generated IN DATABASE cases.
            cases.append(("",False,r["sql"],None))
        native(pg,"CREATE DATABASE witness_1")
        counted=0
        for pre,loaded,sql,code in cases:
            pre=("LOAD 'auto_explain';" if loaded else "")+pre
            before=snapshot(pg,pre,loaded)
            path.write_text(json.dumps(before))
            for source in (sql,canonical(sql)):
                result=report(source,path,"invalid" if code else "valid")
                if code:
                    assert result["diagnostic"]["code"] == "postgresql."+code,(source,result["diagnostic"])
                    native(pg,"BEGIN;"+pre+source,code)
                else:
                    after=snapshot(pg,pre,loaded,source.rstrip(";")+";")
                    assert normalized(result["outputCatalog"])==normalized(after),(source,result["outputCatalog"],after)
                counted+=1
        before=snapshot(pg,"",False)
        path.write_text(json.dumps(before))
        accepted=0
        for row in originals:
            src=row["sql"]
            out=subprocess.run([*pg,"-XqAt","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose","-c",
                "BEGIN;"+src+"ROLLBACK;"],capture_output=True,text=True)
            result=report(src,path,"invalid" if out.returncode else "valid")
            if out.returncode:
                code=result["diagnostic"]["code"]
                state=re.search(r"ERROR:  ([0-9A-Z]{5}):",out.stderr).group(1)
                assert state=={"role.missing":"42704","role.reserved":"42704"}.get(code,code.removeprefix("postgresql.")),(src,state,code)
            else:
                after=snapshot(pg,"",False,src.rstrip(";")+";")
                assert normalized(result["outputCatalog"])==normalized(after),src
                accepted+=1
    print(f"PASS: {len(originals)} original and {len(generated)} generated persistent role settings round trips; {counted} native catalog, placeholder and SQLSTATE comparisons; all {len(originals)} upstream outcomes ({accepted} accepted) on the fixture")


if __name__=="__main__":
    main()
