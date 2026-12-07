#!/usr/bin/env python3
"""Check base type catalog OIDs, support signatures and domain/array propagation on PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXIT_CODES
from check_create_schema_cli import native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-base-types-v0.1"
TYPE_NAMES = {"int4","text","myint","myvarchar","int42","widget","int_custom","guest_type","test",
              "shadow","arr","dom","childdom","fixture_enum","absent","fixed","dup","test_1"}
SUPPORT = {"myintin","myintout","myvarcharin","myvarcharout","myvarcharsend","myvarcharrecv","int42_in",
           "int42_out","widget_in","widget_out","int_custom_typanalyze_false","varchartypmodin","varchartypmodout",
           "ts_typanalyze","raw_array_subscript_handler","numerictypmodin","numerictypmodout","missing","wrong",
           "int4in","int4out","ambig_in","fin","fout","frecv","fsend","fnmod","shadowin"}

def sql_names(values):
    return ",".join("'" + value.replace("'","''") + "'" for value in sorted(values))

TYPE_NAMES |= {"_" + name for name in TYPE_NAMES} | {"_test_1"}

def invoke(exe,args,sql):
    return subprocess.run([exe,*args],text=True,input=sql,capture_output=True,timeout=25)

def canonical(exe,sql):
    p=invoke(exe,["--postgres"],sql)
    assert p.returncode == 0,(sql,p.stderr)
    return p.stdout.strip().rstrip(";")

def fixture_cases(exe):
    rows = [json.loads(line) for line in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    synth = json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text())
    def covered(row):
        return (row["grammar_family"] == "AlterTypeStmt" or
                (row["grammar_family"] == "DefineStmt" and re.match(r"^create\s+type\s",row["sql"],re.I)
                 and not re.search(r"\bas\s*(?:\(|range\b|enum\b)",row["sql"],re.I)))
    real,generated=[[row["sql"].rstrip(";") for row in group if covered(row)] for group in (rows,synth)]
    for sql in real+generated:
        canonical_sql=canonical(exe,sql)
        assert canonical(exe,canonical_sql)==canonical_sql,sql
    assert len(generated)>=50 and len(real)>=18
    print(f"PASS: {len(real)} upstream and {len(generated)} generated shell/base/ALTER TYPE round trips",flush=True)
    return real

def snapshot_query(names, builtin_types=("int4","text"), routine_names=SUPPORT):
    types=f"""SELECT t.*,n.nspname FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
        WHERE n.nspname IN ('app','later') OR n.nspname='pg_catalog' AND t.typname IN ({sql_names(builtin_types)})"""
    funcs=f"""SELECT p.*,n.nspname FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
        WHERE n.nspname IN ('app','later','pg_catalog') AND p.proname IN ({sql_names(routine_names)})"""
    return f"""WITH tt AS ({types}), pp AS ({funcs})
    SELECT json_build_object('database',current_database(),'actor',current_user,
      'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),
      'owned',ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE') ORDER BY oid),
      'namespaces',(SELECT json_agg(json_build_object('name',nspname,'oid',oid::bigint,
        'usable',has_schema_privilege(oid,'USAGE'),'pinned',nspname='pg_catalog') ORDER BY oid)
        FROM pg_namespace WHERE nspname IN ('pg_catalog','app','later','blocked','public')),
      'creationSchema',current_schema,'searchPath',current_schemas(true),
      'closedTypes',ARRAY[{sql_names(names)}]::text[],
      'closedRoutines',ARRAY[{sql_names(routine_names)}]::text[],
      'descendants',ARRAY(SELECT oid::bigint FROM tt ORDER BY oid),
      'freshOids',ARRAY[]::int[],
      'types',COALESCE((SELECT json_agg(json_build_object('oid',oid::bigint,'schema',nspname,'name',typname,
        'owner',pg_get_userbyid(typowner),'kind',typtype,'defined',typisdefined,'category',typcategory,
        'preferred',typispreferred,'delimiter',typdelim,'length',typlen,'byValue',typbyval,'alignment',typalign,
        'storage',typstorage,'input',typinput::oid::bigint,'output',typoutput::oid::bigint,'receive',typreceive::oid::bigint,
        'send',typsend::oid::bigint,'modIn',typmodin::oid::bigint,'modOut',typmodout::oid::bigint,
        'analyze',typanalyze::oid::bigint,'subscript',typsubscript::oid::bigint,'element',typelem::bigint,
        'arrayOid',typarray::bigint,'base',typbasetype::bigint,'collation',typcollation::bigint,'defaultValue',typdefault)
        ORDER BY oid) FROM tt),'[]'),
      'routines',COALESCE((SELECT json_agg(json_build_object('oid',oid::bigint,'schema',nspname,'name',proname,
        'args',ARRAY(SELECT a::bigint FROM unnest(proargtypes) a),'result',prorettype::bigint,'kind',prokind) ORDER BY oid) FROM pp),'[]'),
      'pinnedTypes',ARRAY(SELECT oid::bigint FROM pg_type WHERE oid<12000 AND typnamespace='pg_catalog'::regnamespace ORDER BY oid),
      'pinnedRoutines',ARRAY(SELECT DISTINCT oid::bigint FROM pg_proc WHERE oid<12000 AND pronamespace='pg_catalog'::regnamespace
        AND (proname IN ({sql_names(routine_names)}) OR oid IN (2398,2399,750,751,2400,2401,3816,6179,6180)
        OR oid IN (SELECT unnest(ARRAY[typinput,typoutput,typreceive,typsend,typmodin,typmodout,typanalyze,typsubscript]::oid[]) FROM tt)) ORDER BY oid::bigint))"""

DEPS="""SELECT COALESCE(json_agg(json_build_object('dependent',objid::bigint,'referencedClass',refclassid::regclass::text,
 'referenced',refobjid::bigint,'kind',deptype)),'[]') FROM pg_depend WHERE classid='pg_type'::regclass
 AND refclassid IN ('pg_proc'::regclass,'pg_namespace'::regclass,'pg_type'::regclass)
 AND objid IN (SELECT oid FROM pg_type WHERE typnamespace IN ('app'::regnamespace,'later'::regnamespace))"""
def function(name,args,returns,symbol):
    return f"CREATE FUNCTION {name}({args}) RETURNS {returns} LANGUAGE internal IMMUTABLE STRICT AS '{symbol}';"

def shell(name,fin,fout,sin,sout,triple=False):
    return (f"CREATE TYPE {name};"+function(fin,"cstring,oid,integer" if triple else "cstring",name,sin)
            +function(fout,name,"cstring",sout))
VARS=shell("myvarchar","myvarcharin","myvarcharout","varcharin","varcharout",True)
VARCHAR="CREATE TYPE myvarchar(input=myvarcharin,output=myvarcharout,alignment=integer,storage=main);"
SUPP=function("myvarcharsend","myvarchar","bytea","varcharsend")+function("myvarcharrecv","internal,oid,integer","myvarchar","varcharrecv")
DOMAINS="CREATE DOMAIN dom AS myvarchar; CREATE DOMAIN childdom AS dom;"
PLAIN="CREATE TYPE myvarchar(input=myvarcharin,output=myvarcharout);"
FIXED=shell("test","fin","fout","int4in","int4out")
TEST="CREATE TYPE test(input=fin,output=fout,like=int4);"
BASE={"myint":shell("myint","myintin","myintout","int4in","int4out"),"myvarchar":VARS,
      "int42":shell("int42","int42_in","int42_out","int4in","int4out"),
      "widget":shell("widget","widget_in","widget_out","circle_in","circle_out")}
def corpus_setup(sql):
    if sql.lower().startswith("alter type myvarchar"):
        return VARS+VARCHAR+SUPP+DOMAINS
    if sql.lower().startswith("alter type int_custom"):
        return (shell("int_custom","fin","fout","int4in","int4out")+"CREATE TYPE int_custom(input=fin,output=fout,like=int4);"
                +function("int_custom_typanalyze_false","internal","boolean","ts_typanalyze"))
    if "(" in sql: return BASE[sql.split()[2].lower()]
    return ""

CASES=[
 ("CREATE TYPE test","",None),("CREATE TYPE test","CREATE TYPE test;","42710"),
 ("CREATE TYPE test",FIXED+TEST,"42710"),("CREATE TYPE absent(input=fin,output=fout)","","42710"),
 ("CREATE TYPE absent.no_such_type","","3F000"),("CREATE TYPE otherdb.app.test","","0A000"),
 ("CREATE TYPE test(input=fin,output=fout,like=int4)",FIXED,None),
 ("CREATE TYPE test(input=fin,output=fout,like=int4)","SET LOCAL ROLE alternate_admin;"+FIXED+"RESET ROLE;","42501"),
 ("CREATE TYPE test(input=fin,output=fout,like=int4,category='A123',delimiter=';',preferred=TRUE,collatable=on)",FIXED,None),
 ("CREATE TYPE test(input=fin,output=fout,like=int4,default=42,unknown_setting)",FIXED,None),
 ("CREATE TYPE test(input=fin,output=fout,like=int4)",FIXED+"CREATE TYPE _test;",None),
 ("CREATE TYPE test(input=fin,input=fin,output=fout)",FIXED,"42601"),
 ("CREATE TYPE test(output=fout)",FIXED,"42P17"),("CREATE TYPE test(input=missing,output=fout)",FIXED,"42883"),
 ("CREATE TYPE test(input=int4in,output=fout)",FIXED,"42P17"),
 ("CREATE TYPE test(input=fin,output=fout,typmod_out=numerictypmodout)",FIXED,"42P17"),
 ("CREATE TYPE test(input=ambig_in,output=fout)",FIXED+function("ambig_in","cstring","test","int4in")+function("ambig_in","cstring,oid,integer","test","int4in"),"42725"),
 ("CREATE TYPE test(input=fin,output=fout,internallength=4,alignment=int2,passedbyvalue)",FIXED,"42P17"),
 ("CREATE TYPE test(input=fin,output=fout,like=int4,storage=external)",FIXED,"42P17"),
 ("CREATE TYPE test(input=fin,output=fout,like=int4,preferred='1')",FIXED,"42601"),
 ("ALTER TYPE absent SET (x=NONE)","","42704"),("ALTER TYPE test SET (send=NONE)",FIXED,"42704"),
 ("ALTER TYPE test SET (bogus=NONE)",FIXED+TEST,"42601"),
 ("ALTER TYPE test SET (send=NONE,receive=NONE)",FIXED+TEST,None),
 ("ALTER TYPE test SET (storage=extended)",FIXED+TEST,"42P17"),
 ("ALTER TYPE myvarchar SET (storage=plain)",VARS+VARCHAR,"42P17"),
 ("ALTER TYPE myvarchar SET (storage=extended,storage=external)",VARS+VARCHAR+DOMAINS,None),
 ("ALTER TYPE myvarchar SET (send=myvarcharsend,typmod_in=varchartypmodin,typmod_out=varchartypmodout)",VARS+VARCHAR+SUPP+DOMAINS,None),
 ("ALTER TYPE myvarchar SET (receive=NONE,send=NONE,analyze=NONE,typmod_in=NONE,typmod_out=NONE,subscript=NONE)",
  VARS+VARCHAR+SUPP+"ALTER TYPE myvarchar SET (send=myvarcharsend,receive=myvarcharrecv,typmod_in=varchartypmodin,typmod_out=varchartypmodout);"+DOMAINS,None),
 ("ALTER TYPE dom SET (send=NONE)",VARS+VARCHAR+DOMAINS,"42809"),
 ("ALTER TYPE _myvarchar SET (send=NONE)",VARS+VARCHAR,"42809"),
 ("ALTER TYPE myvarchar SET (storage=NONE)",VARS+VARCHAR,"42601"),
 ("ALTER TYPE myvarchar SET (send=missing)",VARS+VARCHAR,"42883"),
 ("ALTER TYPE myvarchar SET (send=myvarcharsend)",VARS+VARCHAR+function("myvarcharsend","myvarchar","text","varcharout"),"42P17"),
 ("CREATE TYPE test","","42501","guest"),
 ("CREATE TYPE missing_schema.test","","42501","guest"),
 ("ALTER TYPE myvarchar SET (storage=external)",VARS+VARCHAR+"ALTER TYPE myvarchar OWNER TO guest;",None,"guest"),
 ("ALTER TYPE myvarchar SET (storage=extended)",VARS+PLAIN+"ALTER TYPE myvarchar OWNER TO guest;","42501","guest"),
 ("ALTER TYPE myvarchar SET (send=NONE)",VARS+PLAIN+"ALTER TYPE myvarchar OWNER TO guest;","42501","guest"),
 ("ALTER TYPE myvarchar SET (storage=main)",VARS+VARCHAR,"42501","guest"),
 ("ALTER TYPE blocked.absent SET (bogus=NONE)","","42501","guest"),
]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sqlean",type=Path,default=ROOT/".lake/build/bin/sqlean")
    parser.add_argument("--local-bin",required=True)
    args=parser.parse_args(); exe=args.sqlean.resolve()
    real=fixture_cases(exe)
    names=TYPE_NAMES | {n for sql in real for n in re.findall(r"\b[A-Za-z][A-Za-z0-9_]*\b",sql.lower())}
    names |= {"_"+n for n in names if len(n)<63}
    q=snapshot_query(names)
    count=0; cases=CASES+[(sql,corpus_setup(sql),"42P17" if "storage = plain" in sql.lower() else None) for sql in real]
    with connection(args) as pg, TemporaryDirectory() as tmp:
        assert native(pg,"SHOW server_version_num")=="160015"
        native(pg,"CREATE ROLE guest; CREATE ROLE alternate_admin SUPERUSER; CREATE SCHEMA app; CREATE SCHEMA later; CREATE SCHEMA blocked; GRANT USAGE,CREATE ON SCHEMA app,later TO guest")
        schema=Path(tmp)/"state.json"
        for sql,setup,expected,*given_role in cases:
            role=(given_role or ["sqlean_test"])[0]
            head="BEGIN; SET LOCAL search_path=app,later,pg_catalog;"+setup+"SET LOCAL ROLE "+role+";"
            for cmd in (sql,canonical(exe,sql)):
                # Snapshot the exact transaction whose DDL is compared, including
                # its OID allocator choices. The checker derives all other fields.
                raw=subprocess.run(pg+["-XAtq","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose"],
                    input=head+q+";"+cmd+";"+q+";"+DEPS+";ROLLBACK;",capture_output=True,text=True)
                native_error=re.search(r"ERROR:\s+([A-Z0-9]{5}):",raw.stderr)
                code=native_error.group(1) if native_error else None
                assert code==expected and (raw.returncode!=0)==bool(code),(sql,cmd,expected,raw.stderr)
                parsed=list(map(json.loads,raw.stdout.splitlines()))
                state=parsed[0]
                if not code:
                    observed_after,dep_rows=parsed[1:]
                    old={r["oid"] for r in state["types"]}
                    state["freshOids"]=[r["oid"] for r in observed_after["types"] if r["oid"] not in old]
                schema.write_text(json.dumps({"schemas":[],"tables":[],"baseTypeState":state}))
                for tier in ("contract","checked"):
                    p=invoke(exe,["--assurance",tier,"--schema",str(schema)],cmd)
                    doc=json.loads(p.stdout); want=("invalid" if code else "valid") if tier=="contract" else ("rejected" if code else "checked")
                    assert (doc["profile"],doc["status"],p.returncode)==(PROFILE,want,EXIT_CODES[want]),(sql,cmd,doc,p.stderr)
                    if code:
                        assert doc["diagnostic"]["code"]=="postgresql."+code,(sql,doc)
                    else:
                        after=doc["outputBaseTypeState"]
                        assert sorted(after["types"],key=lambda r:r["oid"])==observed_after["types"],(sql,after["types"],observed_after["types"])
                        assert after["routines"]==state["routines"] and not after["freshOids"],sql
                        changed={r["oid"] for r in after["types"] if r not in state["types"]}
                        edge=lambda d:(d["dependent"],d["referencedClass"],d["referenced"],d["kind"])
                        assert sorted(map(edge,doc["changedTypeDependencies"]))==sorted(edge(d) for d in dep_rows if d["dependent"] in changed),(sql,doc["changedTypeDependencies"],dep_rows)
                count+=1
    print(f"PASS: {count} source/canonical PostgreSQL 16.15 catalog and SQLSTATE comparisons across both assurance tiers")

if __name__=="__main__":
    main()
