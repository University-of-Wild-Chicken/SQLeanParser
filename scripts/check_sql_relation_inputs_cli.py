#!/usr/bin/env python3
"""Check SQL defaults and nextval dependencies without calling an installed routine."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_language_routines_cli import SNAPSHOT_SQL
from check_postgresql_grammar_cli import require
from check_sql_signature_obligations_cli import pinned


DEPENDENCIES = """
SELECT n.nspname,c.relname,c.relkind FROM pg_depend d
 JOIN pg_class c ON c.oid=d.refobjid JOIN pg_namespace n ON n.oid=c.relnamespace
 WHERE d.classid='pg_proc'::regclass AND d.objid=%s::oid
 AND d.refclassid='pg_class'::regclass AND d.deptype='n'"""
OBJECTS = "CREATE SEQUENCE alt.functest1; CREATE TABLE public.functest1(id int)"
SHADOW = "CREATE FUNCTION alt.nextval(text) RETURNS int LANGUAGE SQL RETURN 1"
PUBLIC_SHADOW = "CREATE FUNCTION public.nextval(text) RETURNS int LANGUAGE SQL RETURN 1"


def install(db,sql,name):
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            oid = db.execute("SELECT oid FROM pg_proc WHERE proname=%s",(name,)).fetchone()[0]
            return "00000",db.execute(DEPENDENCIES,(oid,)).fetchall()
    except psycopg.Error as error:
        return error.sqlstate,[]


def check(binary,path,forms,schema,status,code=None,selected=None):
    a,b = typed(binary,path,forms,schema)
    report = a["static"]
    require(a["ast"]==b["ast"] and report==b["static"] and a["canonical"]==b["canonical"] and
            report["status"]==status and report.get("boundRelationSchema")==selected,
            (forms[0],status,selected,report))
    if code:
        require(report["diagnostic"]["code"]=="postgresql."+code,report)
    if status!="unsupported":
        require(report["stage"]=="sql-body" and report.get("boundInput") and report["externalConditions"],report)
    else:
        require("boundInput" not in report,report)
    for sql in forms:
        checked_report(binary,path,sql,report)


def nextval(db,binary,path,k,forms):
    name = "functest_is_5" if k==104 else "functest_is_6"
    for search,setup,wanted in [
        ("alt,public","",None),
        ("public,alt","",None),
        ("alt,public",OBJECTS,"alt"),
        ("public,alt",OBJECTS,"public"),
        ("alt","CREATE TABLE public.functest1(id int)",None),
        ("public",OBJECTS,"public"),
        ("alt,public",SHADOW,"shadow"),
        ("public",PUBLIC_SHADOW,"shadow"),
        ("public",SHADOW,None),
    ]:
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL search_path="+search)
            if setup:
                db.execute(setup)
            state = db.execute(SNAPSHOT_SQL.format(existing="p.proname='nextval'")).fetchone()[0]
            state.update(closedRoutines=["nextval"],closedLanguages=["sql"],registerSql=False,
                         absentInternal=[],absentLibraries=[],libraries=state["libraries"] or [])
            deps = [(wanted,"functest1","S" if wanted=="alt" else "r")] if wanted in ("alt","public") else []
            code = "00000" if wanted else "42P01"
            for sql in forms:
                require(install(db,sql,name)==(code,deps),(search,setup,k,sql))
            schema = dict(tables=[],languageRoutineState=state)
            if wanted=="shadow":
                check(binary,path,forms,schema,"unsupported")
            elif wanted is None:
                check(binary,path,forms,schema,"invalid",code)
            else:
                check(binary,path,forms,schema,"valid",selected=wanted)
            if search=="alt,public" and setup==OBJECTS:
                for change in [dict(closedRoutines=[]),dict(visibleRelations=None),dict(existing=[]),
                               dict(checkFunctionBodies=False),dict(visibleRelations=state["visibleRelations"]*2)]:
                    missing = dict(tables=[],languageRoutineState={**state,**change})
                    check(binary,path,forms,missing,"unsupported")


def composite(db,binary,path,k,forms):
    name = "priv_testfunc7a" if k==293 else "priv_testfunc7b"
    for fields in [["b"],["b","c"],["b","c","d"]]:
        with db.transaction(force_rollback=True):
            db.execute("CREATE TABLE priv_testtype1("+",".join(n+" int" for n in fields)+")")
            schema = dict(tables=[dict(name="priv_testtype1",schema="public",exposeUnqualified=True,
                                       columns=[dict(name=n,type="int",nullable=True) for n in fields])])
            code = "42703" if len(fields)==2 else "22P02"
            for sql in forms:
                require(install(db,sql,name)==(code,[]),(k,fields,sql))
            # With a matching row arity, field notation can also denote a function.
            if len(fields)==2:
                check(binary,path,forms,schema,"unsupported")
            else:
                check(binary,path,forms,schema,"invalid",code)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary",type=Path,default=EXE)
    parser.add_argument("--local-bin",type=Path,required=True)
    args = parser.parse_args()
    keys,raw = pinned()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        db.execute("CREATE SCHEMA alt")
        path = Path(tmp)/"schema.json"
        for k in (104,105,293,297):
            sql = raw[keys.index(k)]
            doc, = typed(args.binary,path,[sql],dict(tables=[]))
            fn = nextval if k in (104,105) else composite
            fn(db,args.binary,path,k,[sql,doc["canonical"]])
    print("Passed 24 SQL relation and default cases in both spellings with ten incomplete or inconsistent inputs.")


if __name__=="__main__":
    main()
