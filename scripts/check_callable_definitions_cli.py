#!/usr/bin/env python3
"""Differential PostgreSQL 16.15 verification of aggregate and operator definitions."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXIT_CODES
from check_create_schema_cli import native
from check_postgresql_cli import connection

PROFILE="sqlean-pg16-aggregate-operator-creation-v0.1"
TYPES={"int2","int4","int8","numeric","text","bool","float8","_int4","internal","oid","any","anyarray","anyelement","path","point","myint","int8alias1","aggtype","_aggtype"}
FUNCS={"absent","act","total","balk","balkifnull","myavg","aggfns","aggfns_trans","newton","add","stfp","myaggp03b",
       "alt_agg2","int4mi","numeric_add","int4pl","int4um","int4eq","int4ne","int8pl","int8inc","eqsel","eqjoinsel",
       "myinteq","int8alias1lt","factorial","path_inter","strictadd","denied","finish","least_agg","least_accum","my_rank",
       "rank_final","ordered_set_transition_multi","badtrans","textout","int4","int8"}
OPS={"##","<","=","<>","~#~","!#","@#","@+#","!!#","%~%","!#?","~?#","#*#","@?#"}
FRESH="CREATE AGGREGATE app.total(integer) (SFUNC=int4pl, STYPE=int, INITCOND='0')"
PAIR="CREATE OPERATOR app.~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,COMMUTATOR=OPERATOR(app.~#~),NEGATOR=OPERATOR(app.!#));"
SETUP="""CREATE ROLE guest; CREATE SCHEMA app; CREATE SCHEMA schema_two; CREATE SCHEMA schema_op1; CREATE SCHEMA blocked;
 GRANT USAGE,CREATE ON SCHEMA app TO guest; GRANT USAGE ON SCHEMA schema_two TO guest;
 CREATE DOMAIN app.myint AS int; CREATE DOMAIN app.int8alias1 AS bigint;
 CREATE TYPE app.aggtype AS (n int);
 CREATE FUNCTION app.myinteq(app.myint,app.myint) RETURNS boolean LANGUAGE SQL IMMUTABLE RETURN $1=$2;
 CREATE FUNCTION app.int8alias1lt(app.int8alias1,app.int8alias1) RETURNS boolean LANGUAGE SQL IMMUTABLE RETURN $1<$2;
 CREATE FUNCTION app.aggfns_trans(app.aggtype[],int,int,text) RETURNS app.aggtype[] LANGUAGE SQL IMMUTABLE RETURN $1;
 CREATE FUNCTION app.balkifnull(bigint,int) RETURNS bigint LANGUAGE SQL IMMUTABLE RETURN coalesce($1,0)+$2;
 CREATE FUNCTION app.stfp(integer[]) RETURNS integer[] LANGUAGE SQL IMMUTABLE RETURN $1;
 CREATE FUNCTION schema_two.add(integer,integer) RETURNS integer LANGUAGE SQL IMMUTABLE RETURN $1+$2;
 CREATE FUNCTION app.strictadd(integer,integer) RETURNS integer LANGUAGE SQL IMMUTABLE STRICT RETURN $1+$2;
 CREATE FUNCTION app.least_accum(anyelement,VARIADIC anyarray) RETURNS anyelement LANGUAGE SQL AS
   'SELECT least($1,min($2[i])) FROM generate_subscripts($2,1) g(i)';
 CREATE FUNCTION app.badtrans(integer,integer) RETURNS text LANGUAGE SQL IMMUTABLE RETURN $1::text;
 CREATE FUNCTION app.denied(integer,integer) RETURNS integer LANGUAGE SQL IMMUTABLE RETURN $1+$2;
 REVOKE EXECUTE ON FUNCTION app.denied(integer,integer) FROM PUBLIC;
 CREATE FUNCTION app.finish(integer) RETURNS bigint LANGUAGE SQL IMMUTABLE RETURN $1::bigint;
"""
def literals(items):
    return ",".join("'"+item.replace("'","''")+"'" for item in sorted(items))

def snap():
    return f"""WITH RECURSIVE
    typ AS (SELECT t.*,n.nspname FROM pg_type t JOIN pg_namespace n ON n.oid=typnamespace WHERE typname IN ({literals(TYPES)})),
    fn AS (SELECT p.*,n.nspname FROM pg_proc p JOIN pg_namespace n ON n.oid=pronamespace WHERE proname IN ({literals(FUNCS)})),
    os(oid) AS (SELECT oid FROM pg_operator WHERE oprname IN ({literals(OPS)}) UNION
       SELECT next_id FROM os JOIN pg_operator o ON o.oid=os.oid CROSS JOIN LATERAL unnest(ARRAY[o.oprcom,o.oprnegate]) v(next_id) WHERE next_id<>0),
    op AS (SELECT o.*,n.nspname FROM pg_operator o JOIN pg_namespace n ON n.oid=oprnamespace JOIN os ON os.oid=o.oid),
    ag AS (SELECT a.*,p.proargnames,p.pronargs,p.proparallel,p.provariadic FROM pg_aggregate a JOIN fn p ON p.oid=aggfnoid)
    SELECT json_build_object('database',current_database(),'schemas',ARRAY(SELECT nspname FROM pg_namespace ORDER BY oid),
      'createSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'CREATE') ORDER BY oid),
      'creationSchema',current_schema,'strictFunctions',ARRAY(SELECT oid::bigint FROM fn WHERE proisstrict ORDER BY oid),
      'variadicFunctions',ARRAY(SELECT ARRAY[oid::bigint,provariadic::bigint] FROM fn WHERE provariadic<>0 ORDER BY oid),
      'binaryCoercions',ARRAY(SELECT ARRAY[castsource::bigint,casttarget::bigint] FROM pg_cast WHERE castmethod='b' AND castcontext='i'),
      'freshOids',ARRAY[]::int[],'stockRoutineAcl',NOT EXISTS(SELECT FROM pg_default_acl WHERE defaclobjtype='f' AND defaclrole=current_user::regrole),
      'aggregateRows',COALESCE((SELECT json_agg(json_build_object('oid',aggfnoid::oid::bigint,'stateType',aggtranstype::bigint,
        'trans',aggtransfn::oid::bigint,'finalFn',aggfinalfn::oid::bigint,'combine',aggcombinefn::oid::bigint,
        'space',aggtransspace,'initial',agginitval,'variadic',provariadic::bigint,'finalExtra',aggfinalextra,'finalModify',aggfinalmodify,'parallel',proparallel,
        'argumentNames',ARRAY(SELECT nullif(proargnames[i],'') FROM generate_series(1,pronargs) i)) ORDER BY aggfnoid::oid) FROM ag),'[]'),
      'objects',json_build_object('ownedSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE pg_has_role(nspowner,'USAGE') ORDER BY oid),
      'closedOperators',ARRAY[{literals(OPS)}],'operators',COALESCE((SELECT json_agg(json_build_object(
        'oid',oid::bigint,'schema',nspname,'name',oprname,'left',oprleft::bigint,'right',oprright::bigint,'result',oprresult::bigint,
        'implementation',oprcode::oid::bigint,'restriction',oprrest::oid::bigint,'joinEstimator',oprjoin::oid::bigint,
        'commutator',oprcom::bigint,'negator',oprnegate::bigint,'canHash',oprcanhash,'canMerge',oprcanmerge,
        'owned',pg_has_role(oprowner,'USAGE'),'protectedObject',oid<12000,'dependents',EXISTS(SELECT FROM pg_depend d
          WHERE d.refclassid='pg_operator'::regclass AND d.refobjid=op.oid)) ORDER BY oid) FROM op),'[]'),
      'aggregates',COALESCE((SELECT json_agg(json_build_object('oid',aggfnoid::oid::bigint,'kind',aggkind,'directCount',aggnumdirectargs,
        'protectedObject',aggfnoid::oid<12000,'dependents',EXISTS(SELECT FROM pg_depend d WHERE d.refclassid='pg_proc'::regclass AND d.refobjid=ag.aggfnoid)) ORDER BY aggfnoid::oid) FROM ag),'[]'),
      'catalog',json_build_object('superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),'searchPath',current_schemas(true),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY oid),
        'closedTypes',ARRAY[{literals(TYPES)}],'closedFunctions',ARRAY[{literals(FUNCS)}],
        'casts',json_build_array(),'transforms',json_build_array(),'languages',json_build_array(),
        'types',(SELECT json_agg(json_build_object('oid',oid::bigint,'schema',nspname,'name',typname,'kind',typtype,
          'owned',pg_has_role(typowner,'USAGE'),'usage',has_type_privilege(oid,'USAGE'),'defined',typisdefined,'pinned',oid<12000,
          'arrayOid',nullif(typarray,0)::bigint,'isArray',typsubscript='array_subscript_handler'::regproc AND typelem<>0,
          'length',typlen,'byValue',typbyval,'alignment',typalign) ORDER BY oid) FROM typ),
        'functions',(SELECT json_agg(json_build_object('oid',oid::bigint,'schema',nspname,'name',proname,
          'args',ARRAY(SELECT a::bigint FROM unnest(proargtypes) a),'result',prorettype::bigint,'kind',prokind,'setResult',proretset,
          'volatility',provolatile,'owned',pg_has_role(proowner,'USAGE'),'executable',has_function_privilege(oid,'EXECUTE'),'pinned',oid<12000) ORDER BY oid) FROM fn))))"""

DEPS = """SELECT COALESCE(json_agg(json_build_object('catalog',classid::regclass::text,'oid',objid::bigint,
  'referencedClass',refclassid::regclass::text,'referencedOid',refobjid::bigint)),'[]') FROM pg_depend
  WHERE classid IN ('pg_operator'::regclass,'pg_proc'::regclass) AND deptype='n' AND
  refclassid IN ('pg_type'::regclass,'pg_proc'::regclass) AND objid>=16384"""

def result_query(sql):
    low=sql.lower()
    if "create aggregate my_rank(" in low:
        return "SELECT my_rank(3) WITHIN GROUP (ORDER BY x) FROM (VALUES (1),(4)) v(x)",2
    if "create aggregate least_agg(" in low:
        return "SELECT least_agg(VARIADIC xs) FROM (VALUES (ARRAY[4,7]),(ARRAY[1,3])) v(xs)",1
    if sql==FRESH:
        return "SELECT total(x) FROM (VALUES (3),(4)) v(x)",7
    if "FUNCTION=int4um)" in sql and "RIGHTARG=int" in sql:
        return "SELECT OPERATOR(app.%~%) 3",-3
    return "SELECT NULL",None

def invoke(exe,options,sql):
    return subprocess.run([exe,*options],input=sql,text=True,capture_output=True,timeout=30)

def canonical(exe,sql):
    p=invoke(exe,["--postgres"],sql)
    assert p.returncode==0,(sql,p.stderr)
    return p.stdout.strip().rstrip(";")

def cohorts(pg,exe):
    real=[json.loads(l) for l in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    synthetic=json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text())
    def selected(rs):
        return [r["sql"].rstrip(";") for r in rs if r["grammar_family"]=="DefineStmt" and re.search(r"^CREATE\s+(?:OR\s+REPLACE\s+)?(?:OPERATOR|AGGREGATE)\s",r["sql"],re.I)]
    real,synthetic=selected(real),selected(synthetic)
    rejects=0
    for sql in real+synthetic:
        if re.search(r"\s\.\s\*\s*\(",sql):
            raw=invoke(exe,["--postgres"],sql)
            assert raw.returncode==1,(sql,raw.stdout)
            native(pg,sql,"42601");rejects+=1
        else:
            rendered=canonical(exe,sql)
            assert canonical(exe,rendered)==rendered,(sql,rendered,canonical(exe,rendered))
    print(f"PASS: {len(real)} upstream and {len(synthetic)-rejects} accepted synthetic definitions; {rejects} native grammar-action errors",flush=True)
    return real

CASES=[
 (FRESH,None),(FRESH,"42723",FRESH+";"),
 ("CREATE OR REPLACE AGGREGATE app.total(int) (SFUNC=int4pl,STYPE=int,COMBINEFUNC=int4pl,INITCOND='2',PARALLEL=SAFE)",None,FRESH+";"),
 ("CREATE OR REPLACE AGGREGATE app.total(ORDER BY int) (SFUNC=int4pl,STYPE=int,INITCOND='0')","42809",FRESH+";"),
 ("CREATE OR REPLACE AGGREGATE app.total(int) (SFUNC=int4pl,STYPE=int,FINALFUNC=finish,INITCOND='0')","42P13",FRESH+";"),
 ("CREATE AGGREGATE total(i integer) (STYPE=int,SFUNC=strictadd,FINALFUNC=finish,SSPACE=16,INITCOND='1')",None),
 ("CREATE AGGREGATE total(integer,integer) (STYPE=int,SFUNC=absent,INITCOND='0')","42883"),
 ("CREATE AGGREGATE total(integer) (STYPE=int,SFUNC=badtrans,INITCOND='0')","42804"),
 ("CREATE AGGREGATE total(integer) (HYPOTHETICAL=bad)","42601"),
 ("CREATE AGGREGATE total(integer) (HYPOTHETICAL=FALSE)","42P13"),
 ("CREATE AGGREGATE blocked.total(integer) (HYPOTHETICAL=bad)","42501","","guest"),
 ("CREATE AGGREGATE total(integer) (STYPE=int,SFUNC=strictadd)",None),
 ("CREATE AGGREGATE total(*) (STYPE=bigint,SFUNC=int8inc)","42P13"),
 ("CREATE AGGREGATE total(*) (STYPE=bigint,SFUNC=int8inc,INITCOND='0')",None),
 ("CREATE AGGREGATE total(BASETYPE='ANY',STYPE=bigint,SFUNC=int8inc,INITCOND='1')",None),
 ("CREATE AGGREGATE total(int) (STYPE=int,SFUNC=int4pl,INITCOND='no')","22P02"),
 ("CREATE AGGREGATE total(int) (STYPE=int,SFUNC=int4pl,INITCOND='2147483648')","22003"),
 ("CREATE AGGREGATE total(int) (STYPE=int,SFUNC=int4pl,PARALLEL='SAFE')","42601"),
 ("CREATE AGGREGATE total(int) (STYPE=int)", "42P13"),
 ("CREATE AGGREGATE total(int) (STYPE=int,SFUNC=int4pl,HYPOTHETICAL)", "42P13"),
 ("CREATE AGGREGATE total(ORDER BY VARIADIC int[]) (STYPE=int,SFUNC=int4pl)", "0A000"),
 ("CREATE AGGREGATE total(int) (BASETYPE=int,SFUNC=int4pl,STYPE=int)", "42P13"),
 ("CREATE AGGREGATE blocked.total(int) (SFUNC=int4pl,STYPE=int)", "42501","","guest"),
 ("CREATE AGGREGATE app.total(int) (SFUNC=denied,STYPE=int,INITCOND='0')", "42501","","guest"),
 ("CREATE OPERATOR %~% (RIGHTARG=int,FUNCTION=int4um)",None),
 ("CREATE OPERATOR ~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,COMMUTATOR=OPERATOR(app.~#~),HASHES,MERGES)",None),
 ("CREATE OPERATOR ~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,NEGATOR=OPERATOR(app.!#))",None),
 ("CREATE OPERATOR app.!# (LEFTARG=int,RIGHTARG=int,FUNCTION=int4ne,NEGATOR=OPERATOR(app.~#~))",None,PAIR),
 ("CREATE OPERATOR ~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,RESTRICT=eqsel,JOIN=eqjoinsel)",None),
 ("CREATE OPERATOR ~#~ (RIGHTARG=int,FUNCTION=int4um,MERGES)", "42P13"),
 ("CREATE OPERATOR app.~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4pl,HASHES)","42P13"),
 ("CREATE OPERATOR ~#~ (FUNCTION=int4pl)","42P13"),
 ("CREATE OPERATOR ~#~ (LEFTARG=int,FUNCTION=int4um)","42P13"),
 ("CREATE OPERATOR ~#~ (LEFTARG=SETOF int,FUNCTION=int4um)","42P13"),
 ("CREATE OPERATOR ~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=absent)","42883"),
 ("CREATE OPERATOR ~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=denied)","42501","","guest"),
 ("CREATE OPERATOR blocked.~#~(FUNCTION=absent)","42501","","guest"),
 ("CREATE OPERATOR ~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,NEGATOR=OPERATOR(app.~#~))","42P13"),
 ("CREATE OPERATOR app.~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq)","42723",PAIR),
]

def extract_ids(s):
    objs=s["objects"]
    return {row["oid"] for row in objs["catalog"]["functions"]+objs["operators"]}

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--sqlean",type=Path,default=ROOT/".lake/build/bin/sqlean")
    ap.add_argument("--local-bin",required=True);args=ap.parse_args();exe=args.sqlean.resolve(); total=0
    with connection(args) as pg,TemporaryDirectory() as temp:
        assert native(pg,"SHOW server_version_num")=="160015"
        real=cohorts(pg,exe);native(pg,SETUP)
        db = native(pg,"SELECT quote_ident(current_database())")
        cases = CASES + [
            ("CREATE OPERATOR a.b.~ (y)", "0A000"),
            ("CREATE OPERATOR a.b.c.~ (y)", "42601"),
            (f"CREATE OPERATOR {db}.missing_schema.~ (y)", "3F000"),
            (f"CREATE OPERATOR {db}.app.~ (y)", "42P13"),
            (f"CREATE OPERATOR {db}.app.%~% (RIGHTARG=int,FUNCTION=int4um)", None),
            (f"CREATE OPERATOR {db}.app.~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,"
             f"COMMUTATOR=OPERATOR({db}.app.~#~),HASHES,MERGES)", None),
            ("CREATE OPERATOR app.~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,NEGATOR=OPERATOR(a.b.!#))", "0A000"),
            ("CREATE OPERATOR app.~#~ (LEFTARG=int,RIGHTARG=int,FUNCTION=int4eq,NEGATOR=OPERATOR(a.b.c.!#))", "42601"),
        ]
        for sql in real:
            cases.append((sql,"42P13" if "setof int8" in sql.lower() else None))
        q=snap();file=Path(temp)/"state.json"
        for sql,expected,*context in cases:
            setup=(context+[""])[0]; actor=(context+["","sqlean_test"])[1] if len(context)>1 else "sqlean_test"
            head="BEGIN;SET LOCAL search_path=app;"+setup+"SET LOCAL ROLE "+actor+";"
            for cmd in (sql,canonical(exe,sql)):
                execution,expected_value=result_query(sql)
                out=subprocess.run(pg+["-XAtq","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose"],
                    input=head+q+";"+cmd+";"+q+";"+DEPS+";SELECT json_build_array(v) FROM ("+execution+") result(v);ROLLBACK;",text=True,capture_output=True)
                error=re.search(r"ERROR:\s+([A-Z0-9]{5}):",out.stderr);code=error.group(1) if error else None
                assert (code,bool(out.returncode))==(expected,bool(expected)),(sql,cmd,expected,out.stderr)
                payload=list(map(json.loads,out.stdout.splitlines()));before=payload[0]
                if not expected:
                    after,dep_rows,value=payload[1:];assert value==[expected_value],(sql,value,expected_value)
                    before["freshOids"]=sorted(extract_ids(after)-extract_ids(before))
                file.write_text(json.dumps({"tables":[],"callableDefinitionState":before}))
                for tier in ("contract","checked"):
                    p=invoke(exe,["--assurance",tier,"--schema",str(file)],cmd)
                    result=json.loads(p.stdout);want=("invalid" if expected else "valid") if tier=="contract" else ("rejected" if expected else "checked")
                    assert (result["status"],result["profile"],p.returncode)==(want,PROFILE,EXIT_CODES[want]),(sql,result.get("status"),result.get("diagnostic"),p.stderr)
                    if code:
                        assert result["diagnostic"]["code"]=="postgresql."+code,(sql,result["diagnostic"])
                    else:
                        got=result["outputCallableDefinitionState"]
                        assert sorted(got["variadicFunctions"])==sorted(after["variadicFunctions"]),sql
                        changed_op={("pg_operator",r["oid"]) for r in got["objects"]["operators"] if r not in before["objects"]["operators"]}
                        changed_ag={("pg_proc",r["oid"]) for r in got["aggregateRows"] if r not in before["aggregateRows"]}
                        edge=lambda d:(d["catalog"],d["oid"],d["referencedClass"],d["referencedOid"])
                        expected_deps={edge(d) for d in dep_rows if (d["catalog"],d["oid"]) in (changed_op | changed_ag)}
                        assert {edge(d) for d in result["changedCallableDependencies"]}==expected_deps,(sql,result["changedCallableDependencies"],expected_deps)
                        for rows,wanted in [(got["objects"]["operators"],after["objects"]["operators"]),
                                (got["objects"]["catalog"]["functions"],after["objects"]["catalog"]["functions"]),
                                (got["objects"]["aggregates"],after["objects"]["aggregates"]),(got["aggregateRows"],after["aggregateRows"])]:
                            norm=lambda rs:sorted(rs,key=lambda r:r["oid"])
                            if norm(rows)!=norm(wanted): raise AssertionError((sql,[r for r in rows if r not in wanted],[r for r in wanted if r not in rows]))
                total+=1
    print(f"PASS: {total} stock PostgreSQL 16.15 source/canonical catalog transitions and SQLSTATE comparisons, both assurance tiers")

if __name__=="__main__":
    main()
