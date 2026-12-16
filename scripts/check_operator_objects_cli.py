#!/usr/bin/env python3
"""Compare PostgreSQL 16 operator/procedure rows and reciprocal operator links after operator and aggregate DDL."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-operator-aggregate-ddl-v0.1"
ADMIN, OWNER, READER = "sqlean_test","op_owner","op_reader"
PATH = "SET search_path=pg_catalog,app;"
OPS = ["===","!==","%++%","%~%"]
FUNCS = ["eqsel","eqjoinsel","missing_est","total","plain","zero_sample","sorted_sample","missing_aggr"]
TYPES = ["int4","int8","bool","text","internal","oid","int2","float8"]
ALTER = "ALTER OPERATOR app.=== (integer,integer) SET "
CASES = [
    (ALTER+"(RESTRICT = eqsel, JOIN = pg_catalog.eqjoinsel)","valid",None,OWNER),
    (ALTER+"(RESTRICT = missing_est, RESTRICT = eqsel, JOIN = NONE)","valid",None,OWNER),
    (ALTER+"(RESTRICT = missing_est)","invalid","42883",OWNER),
    (ALTER+"(RESTRICT = NONE)","invalid","42501",READER),
    (ALTER+"(HASHES = NONE)","invalid","42601",OWNER),
    (ALTER+"(RESTRICT = NONE)","valid",None,OWNER),
    ("ALTER OPERATOR app.%++% (integer,integer) SET (RESTRICT = eqsel)","invalid","42P13"),
    ("ALTER OPERATOR app.%~% (NONE,integer) SET (JOIN = eqjoinsel)","invalid","42P13"),
    ("ALTER OPERATOR app.=== (integer,bigint) SET (RESTRICT = NONE)","invalid","42883"),
    ("DROP OPERATOR a.b.~ (NONE,integer)","invalid","0A000"),
    ("DROP OPERATOR a.b.c.~ (NONE,integer)","invalid","42601"),
    ("ALTER OPERATOR a.b.~ (NONE,integer) SET (JOIN = NONE)","invalid","0A000"),
    ("DROP OPERATOR app.=== (integer, integer)","invalid","42501",READER),
    ("DROP OPERATOR app.=== (integer,integer)","invalid","2BP01",ADMIN,"CREATE VIEW app.dep_op AS SELECT 1 OPERATOR(app.===) 2 AS flag"),
    ("DROP OPERATOR app.=== (integer,integer) CASCADE","unsupported",None),
    ("DROP OPERATOR app.=== (integer,integer)","valid",None,OWNER,"DROP VIEW app.dep_op"),
    ("DROP OPERATOR IF EXISTS app.=== (integer,integer), app.%~% (NONE,integer)","valid",None),
    ("DROP OPERATOR app.!== (integer,integer), app.%++% (integer,integer) RESTRICT","valid",None),
    ("DROP OPERATOR app.%~% (NONE,SETOF int)","valid",None,ADMIN,
     "CREATE OPERATOR app.%~% (RIGHTARG=int,FUNCTION=int4um)"),
    ("DROP OPERATOR app.!== (SETOF int,int), app.%++% (int,SETOF int)","valid",None,ADMIN,
     "CREATE OPERATOR app.!== (LEFTARG=int,RIGHTARG=int,FUNCTION=int4ne);"
     "CREATE OPERATOR app.%++% (LEFTARG=int,RIGHTARG=int,FUNCTION=int4pl)"),
    ("DROP AGGREGATE app.total(integer)","invalid","42501",READER),
    ("DROP AGGREGATE app.plain(integer)","invalid","42809"),
    ("DROP AGGREGATE IF EXISTS app.missing_aggr(integer)","valid",None),
    ("DROP AGGREGATE app.missing_aggr(integer)","invalid","42883"),
    ("DROP AGGREGATE app.total(integer)","invalid","2BP01",OWNER,"CREATE VIEW app.dep_agg AS SELECT app.total(1) AS n"),
    ("DROP AGGREGATE app.total(integer) CASCADE","unsupported",None),
    ("DROP AGGREGATE app.total(bigint), app.total(integer)","valid",None,OWNER,"DROP VIEW app.dep_agg"),
    ("DROP AGGREGATE app.zero_sample(*), app.sorted_sample(ORDER BY integer)","valid",None,OWNER),
]

def bootstrap(db):
    native(db,"""CREATE ROLE op_owner; CREATE ROLE op_reader; CREATE SCHEMA app AUTHORIZATION op_owner; GRANT USAGE ON SCHEMA app TO PUBLIC;
        SET ROLE op_owner; SET search_path=pg_catalog,app;
        CREATE OPERATOR app.=== (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,COMMUTATOR=OPERATOR(app.===),NEGATOR=OPERATOR(app.!==));
        CREATE OPERATOR app.!== (LEFTARG=int,RIGHTARG=int,FUNCTION=int4ne,COMMUTATOR=OPERATOR(app.!==),NEGATOR=OPERATOR(app.===));
        CREATE OPERATOR app.%++% (LEFTARG=int,RIGHTARG=int,FUNCTION=int4pl);
        CREATE OPERATOR app.%~% (RIGHTARG=int,FUNCTION=int4um);
        CREATE AGGREGATE app.total(int) (SFUNC=int4pl,STYPE=int,INITCOND='0');
        CREATE AGGREGATE app.total(bigint) (SFUNC=int8pl,STYPE=bigint,INITCOND='0');
        CREATE FUNCTION app.plain(int) RETURNS int LANGUAGE sql IMMUTABLE RETURN $1;
        CREATE AGGREGATE app.zero_sample(*) (SFUNC=int8inc,STYPE=bigint,INITCOND='0');
        CREATE AGGREGATE app.sorted_sample(ORDER BY integer) (SFUNC=int4pl,STYPE=int,INITCOND='0')""")

def names(values):
    return "("+",".join("'"+v+"'" for v in values)+")"

def snapshot(db,actor,*,routine_names=FUNCS,type_names=TYPES,with_database=False):
    def q(sql):
        return json.loads(native(db,PATH+f"SET ROLE {actor};"+sql))
    s=q("""SELECT json_build_object('superuser',rolsuper,'searchPath',current_schemas(true),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY 1))
        FROM pg_roles WHERE rolname=current_user""")
    if with_database:
        s["identityScope"] = {"database":native(db,"SELECT current_database()"),"anchors":[]}
    s.update(closedTypes=type_names, closedFunctions=routine_names, casts=[], transforms=[], languages=[])
    s["types"]=q(f"""SELECT json_agg(json_build_object('oid',t.oid::bigint,'schema',nspname,'name',typname,'kind',typtype,
        'owned',pg_has_role(typowner,'USAGE'),'usage',has_type_privilege(t.oid,'USAGE'),'defined',typisdefined,'pinned',t.oid<12000,
        'arrayOid',nullif(typarray,0)::bigint,'isArray',typsubscript='array_subscript_handler'::regproc AND typelem<>0,
        'length',typlen,'byValue',typbyval,'alignment',typalign) ORDER BY t.oid) FROM pg_type t JOIN pg_namespace n ON n.oid=typnamespace
        WHERE typname IN {names(type_names)} AND nspname IN ('pg_catalog','app')""")
    s["functions"]=q(f"""SELECT json_agg(json_build_object('oid',p.oid::bigint,'schema',nspname,'name',proname,
        'args',ARRAY(SELECT a::bigint FROM unnest(proargtypes) a),'result',prorettype::bigint,'kind',prokind,'setResult',proretset,
        'volatility',provolatile,'owned',pg_has_role(proowner,'USAGE'),'executable',has_function_privilege(p.oid,'EXECUTE'),'pinned',p.oid<12000)
        ORDER BY p.oid) FROM pg_proc p JOIN pg_namespace n ON n.oid=pronamespace WHERE proname IN {names(routine_names)}""")
    def dependence(catalog,oid):
        return f"""'dependents',EXISTS(SELECT FROM pg_depend d WHERE d.refclassid='{catalog}'::regclass AND d.refobjid={oid}),
             'protectedObject',({oid}<12000 OR EXISTS(SELECT FROM pg_depend d WHERE d.classid='{catalog}'::regclass AND d.objid={oid} AND d.deptype='e'))"""
    operators=q(f"""SELECT coalesce(json_agg(json_build_object('oid',o.oid::bigint,'schema',nspname,'name',oprname,
        'left',oprleft::bigint,'right',oprright::bigint,'result',oprresult::bigint,'implementation',oprcode::oid::bigint,
        'commutator',oprcom::bigint,'negator',oprnegate::bigint,'restriction',oprrest::oid::bigint,'joinEstimator',oprjoin::oid::bigint,
        'canHash',oprcanhash,'canMerge',oprcanmerge,'owned',pg_has_role(oprowner,'USAGE'),{dependence('pg_operator','o.oid')}) ORDER BY o.oid),'[]')
        FROM pg_operator o JOIN pg_namespace n ON n.oid=oprnamespace WHERE oprname IN {names(OPS)}""")
    aggs=q(f"""SELECT coalesce(json_agg(json_build_object('oid',p.oid::bigint,'kind',a.aggkind,'directCount',a.aggnumdirectargs,
       {dependence('pg_proc','p.oid')}) ORDER BY p.oid),'[]') FROM pg_aggregate a JOIN pg_proc p ON p.oid=a.aggfnoid WHERE proname IN {names(routine_names)}""")
    owned=q("SELECT coalesce(json_agg(nspname ORDER BY nspname),'[]') FROM pg_namespace WHERE pg_has_role(nspowner,'USAGE')")
    return dict(catalog=s,closedOperators=OPS,ownedSchemas=owned,operators=operators,aggregates=aggs)

def main():
    p=argparse.ArgumentParser();p.add_argument("--local-bin",required=True);args=p.parse_args()
    count=0
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"objects.json"
        for render in (False,True):
            with connection(args) as db:
                version=int(native(db,"SHOW server_version_num"))
                assert 160000<=version<170000
                bootstrap(db)
                for case in CASES:
                    source,status,code=case[:3];actor=case[3] if len(case)>3 else ADMIN
                    if len(case)>4: native(db,case[4])
                    before=snapshot(db,actor,with_database=True)
                    path.write_text(json.dumps({"tables":[],"operatorObjectState":before}))
                    sql=canonical(source) if render else source
                    proc=invoke(["--assurance","contract","--schema",str(path)],stdin=sql)
                    assert proc.stdout,(sql,proc.stderr)
                    report=json.loads(proc.stdout)
                    assert (report["status"],report.get("profile"),proc.returncode)==(status,PROFILE,EXIT_CODES[status]),(sql,report)
                    native(db,PATH+f"SET ROLE {actor};"+("BEGIN;" if status=="unsupported" else "")+sql+(";ROLLBACK" if status=="unsupported" else ""),code)
                    after=snapshot(db,actor,with_database=True)
                    expected=report["outputOperatorObjectState"] if status=="valid" else before
                    for k,v in after.items(): assert expected[k]==v,(sql,k,expected[k],v)
                    count+=1
    print(f"PASS: {len(CASES)} operator/aggregate DDL cases, {count} original/canonical catalog, link and SQLSTATE comparisons on PostgreSQL {version}")

if __name__=="__main__":
    main()
