#!/usr/bin/env python3
"""Compare backend-local LOAD checks and initialization of packaged PostgreSQL 16 modules."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from check_assurance_cli import EXIT_CODES,invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical,native

PROFILE="sqlean-pg16-load-v0.1"
MODULES=[{"identity":"plpgsql.so","spellings":["plpgsql","$libdir/plpgsql","$libdir/plpgsql.so"],"loadable":True},
         {"identity":"auto_explain.so","spellings":["auto_explain","$libdir/auto_explain","$libdir/auto_explain.so"],"loadable":True}]
CASES=[
    ("sqlean_test","LOAD 'plpgsql'","valid",None,None,"plpgsql.so","plpgsql.variable_conflict","error"),
    ("sqlean_test","LOAD $$auto_explain$$","valid",None,None,"auto_explain.so","auto_explain.log_min_duration","-1"),
    ("sqlean_test","LOAD '$libdir/plpgsql.so'","valid",None,None,"plpgsql.so","plpgsql.variable_conflict","error"),
    ("load_user","LOAD 'auto_explain'","invalid","postgresql.42501","42501",None,None,None),
    ("load_user","LOAD '$libdir/plugins/subdir/example'","invalid","postgresql.42501","42501",None,None,None),
    ("load_user","LOAD '$libdir/plugins/missing_sqlean'","invalid","postgresql.58P01","58P01",None,None,None),
    ("sqlean_test","LOAD 'missing_sqlean'","invalid","postgresql.58P01","58P01",None,None,None),
    ("sqlean_test","LOAD '$bad/missing'","invalid","postgresql.42602","42602",None,None,None),
]


def report(path,sql,status,code=None,tier="contract"):
    r=invoke(["--assurance",tier,"--schema",str(path)],stdin=sql)
    d=json.loads(r.stdout)
    assert (r.returncode,d["status"],d["profile"])==(EXIT_CODES[status],status,PROFILE),(sql,d)
    if code: assert d["diagnostic"]["code"]==code,(sql,d)
    return d


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--local-bin",required=True)
    with connection(p.parse_args()) as pg, TemporaryDirectory() as tmp:
        native(pg,"CREATE ROLE load_user")
        path=Path(tmp)/"load.json"
        def store(state):
            path.write_text(json.dumps({"tables":[],"libraryLoadState":state}))
        for actor,sql,status,code,pgcode,identity,guc,value in CASES:
            state={"superuser":actor=="sqlean_test","libraries":MODULES,"absent":["missing_sqlean","$libdir/plugins/missing_sqlean"],"loaded":[]}
            store(state)
            text=canonical(sql)
            assert canonical(text)==text
            for spelling in (sql,text):
                doc=report(path,spelling,status,code)
                if pgcode: native(pg,f"SET ROLE {actor}; "+spelling,pgcode)
                else:
                    assert doc["outputLibraryLoadState"]["loaded"]==[identity] and doc["outputColumns"]==[],doc
                    observed=native(pg,f"SELECT current_setting('{guc}',true) IS NULL; BEGIN; "+spelling+
                                      f"; ROLLBACK; SELECT current_setting('{guc}',true)")
                    assert observed.splitlines()==["t",value],(sql,observed)
        state={"superuser":True,"libraries":MODULES,"absent":[],"loaded":[]}
        cmds=["LOAD 'auto_explain'","LOAD '$libdir/auto_explain.so'","LOAD '$libdir/auto_explain'"]
        for sql in cmds:
            store(state)
            state=report(path,sql,"valid")["outputLibraryLoadState"]
            assert state["loaded"]==["auto_explain.so"]
        actual=native(pg,cmds[0]+"; SET auto_explain.log_min_duration=123; "+ ";".join(cmds[1:])+
                         "; SELECT current_setting('auto_explain.log_min_duration')")
        assert actual=="123ms",actual
        store(state)
        report(path,cmds[0],"checked",tier="checked")
        report(path,"LOAD 'unregistered'","unsupported","load.resolution")
        state["libraries"]=[{**MODULES[0],"loadable":False},MODULES[1]]
        store(state)
        report(path,"LOAD 'plpgsql'","unsupported","load.initialization")
        sqlite=invoke(["--render-assurance","sqlite"],stdin=cmds[0])
        assert sqlite.returncode and json.loads(sqlite.stdout)["status"]!="rendered"
    print(f"Passed {len(CASES)} original/canonical LOAD pairs plus same-file aliases and transaction rollback.")


if __name__=="__main__": main()
