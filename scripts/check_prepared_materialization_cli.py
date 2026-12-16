#!/usr/bin/env python3
"""Compare CREATE TABLE AS EXECUTE, including EXPLAIN, with native PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXIT_CODES
from check_create_schema_cli import native
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import run_batch

PROFILE="sqlean-pg16-prepared-materialization-v0.1"
EXPLAIN="sqlean-pg16-explain-v0.1"
PREPARES=[
    "PREPARE data_sel AS SELECT id,note FROM app.seed",
    "PREPARE select1 AS SELECT 1 AS val",
    "PREPARE q5(int,text) AS SELECT $1 AS nr,$2 AS payload",
    "PREPARE selectsource(int) AS SELECT $1 AS val",
    "PREPARE fromsource(int) AS SELECT $1 AS param,id FROM app.seed",
    "PREPARE narrow(smallint) AS SELECT $1 AS val",
]
SETUP="""
CREATE SCHEMA app; CREATE SCHEMA testschema; CREATE SCHEMA selinto_schema; CREATE SCHEMA denied;
CREATE ROLE stopped;
GRANT USAGE ON SCHEMA app, testschema, selinto_schema TO stopped;
CREATE TABLE app.seed(id integer NOT NULL,note text);
INSERT INTO app.seed VALUES (3,'a'),(8,NULL);
GRANT SELECT ON app.seed TO stopped;
CREATE TABLE app.as_select1(existing integer);
"""
CASES=[
    ("CREATE TABLE dst AS EXECUTE q5(7,'a')",None),
    ("CREATE TABLE dst AS EXECUTE q5(-7,NULL)",None),
    ("CREATE TABLE dst(a,b) AS EXECUTE q5(2,'a') WITH NO DATA",None),
    ("CREATE TEMP TABLE dst ON COMMIT DELETE ROWS AS EXECUTE data_sel",None),
    ("CREATE GLOBAL TEMP TABLE dst ON COMMIT DROP AS EXECUTE data_sel",None),
    ("CREATE UNLOGGED TABLE dst USING heap WITH (fillfactor=76) AS EXECUTE fromsource(-2)",None),
    ("CREATE TABLE pg_temp.dst AS EXECUTE select1",None),
    ("CREATE TABLE dst TABLESPACE pg_default AS EXECUTE select1",None),
    ("CREATE TABLE dst TABLESPACE regress_tblspace AS EXECUTE select1",None),
    ("CREATE TABLE dst(a) AS EXECUTE data_sel",None),
    ("CREATE TABLE dst WITH (fillfactor='71') AS EXECUTE select1",None),
    ("CREATE TABLE U&\"\\0064st\" AS EXECUTE selectsource(0xA)",None),
    ("CREATE TABLE IF NOT EXISTS app.as_select1 AS EXECUTE absent",None),
    ("CREATE TABLE app.as_select1 AS EXECUTE absent","42P07"),
    ("CREATE TABLE dst AS EXECUTE absent","26000"),("CREATE TABLE dst AS EXECUTE q5(1)","42601"),
    ("CREATE TABLE dst AS EXECUTE narrow(40000) WITH NO DATA","22003"),
    ("CREATE TABLE dst(a,b) AS EXECUTE select1","42601"),
    ("CREATE TABLE dst(a,a) AS EXECUTE q5(1,'v')","42701"),
    ("CREATE TEMP TABLE app.dst AS EXECUTE select1","42P16"),
    ("CREATE TABLE dst ON COMMIT DROP AS EXECUTE select1","42P16"),
    ("CREATE TABLE dst TABLESPACE unknown_space AS EXECUTE select1","42704"),
    ("CREATE TABLE dst TABLESPACE pg_global AS EXECUTE select1","22023"),
    ("CREATE TABLE dst USING btree AS EXECUTE select1","55000"),
    ("CREATE TABLE dst USING missing_method AS EXECUTE select1","42704"),
    ("CREATE TABLE pg_temp.dst ON COMMIT PRESERVE ROWS AS EXECUTE select1","42P16"),
    ("CREATE TABLE absent_schema.dst AS EXECUTE select1","3F000"),
]
PLANS=[
    ("CREATE TABLE dst(a,a,too_many) TABLESPACE unknown_space AS EXECUTE q5(7,'a')",None),
    ("CREATE TEMP TABLE app.dst AS EXECUTE select1",None),
    ("CREATE TABLE IF NOT EXISTS as_select1 AS EXECUTE absent",None),
    ("CREATE TABLE as_select1 AS EXECUTE absent","42P07"),
    ("CREATE TABLE dst AS EXECUTE absent","26000"),
    ("CREATE TABLE dst AS EXECUTE q5","42601"),
]
ANALYSE=[
    ("CREATE TEMP TABLE dst AS EXECUTE q5(7,'a')",None),
    ("CREATE TABLE dst AS EXECUTE fromsource(9) WITH NO DATA",None),
    ("CREATE TABLE dst(a,b) AS EXECUTE select1","42601"),
    ("CREATE TABLE IF NOT EXISTS as_select1 AS EXECUTE absent",None),
]
GUEST=[
    ("CREATE TABLE dst AS EXECUTE select1","42501"),("EXPLAIN CREATE TABLE dst AS EXECUTE select1",None),
    ("CREATE TABLE denied.dst AS EXECUTE select1","42501"),
    ("CREATE TEMP TABLE dst TABLESPACE regress_tblspace AS EXECUTE select1","42501"),
    ("EXPLAIN CREATE TABLE denied.dst AS EXECUTE select1",None),
    ("CREATE TEMP TABLE dst AS EXECUTE select1",None),
    ("CREATE TABLE dst ON COMMIT DROP AS EXECUTE select1","42P16"),
    ("CREATE TABLE dst(a,b) AS EXECUTE select1","42601"),
]
SCHEMAS="('app','denied','testschema','selinto_schema','pg_catalog','public')"
HEAD="BEGIN; SET LOCAL search_path=app,pg_catalog; CREATE TEMP TABLE initialize_session(id integer);"

def invoke(exe,args,sql):
    return subprocess.run([exe,*args],input=sql,capture_output=True,text=True,timeout=30)

def canon(exe,sql):
    p=invoke(exe,["--postgres"],sql)
    assert p.returncode==0,(sql,p.stderr)
    return p.stdout.strip().rstrip(";")

def cohorts(exe):
    rows=[r for r in map(json.loads,(ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines())
          if r["grammar_family"]=="ExecuteStmt"]
    generated=[r for r in map(json.loads,(ROOT/"fixtures/postgresql_grammar/production_witnesses.jsonl").read_text().splitlines())
               if r["mode"]=="default" and "EXECUTE" in r["sql"].upper() and r["sql"].upper().startswith(("CREATE ","EXECUTE "))]
    generated=[r for r,tree in zip(generated,run_batch(generated)) if "ExecuteStmt" in tree.get("statementFamilies",[])]
    synthetic=[r for r in json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text()) if r["grammar_family"]=="ExecuteStmt"]
    rejected=[r["sql"] for r in synthetic if ". * AS EXECUTE" in r["sql"]]
    assert len(synthetic)==50 and len(rejected)==2
    for sql in rejected:
        p=invoke(exe,["--postgres"],sql)
        assert p.returncode==1,(sql,p.stdout)
    for r in rows+generated+[r for r in synthetic if r["sql"] not in rejected]:
        s=canon(exe,r["sql"]);assert canon(exe,s)==s,r["sql"]
    ctas=[r["sql"].rstrip(";") for r in rows if r["sql"].upper().startswith("CREATE")]
    assert len(ctas)==4
    print(f"PASS: {len(rows)} original and {len(generated)} generated ExecuteStmt round trips",flush=True)
    return ctas,rejected

def dynamic(pg,setup,q):
    payload=native(pg,setup+"SELECT '__SQLEAN_VALUE__' || to_jsonb(v)::text FROM ("+q+") result(v);ROLLBACK")
    return json.loads(payload.split("__SQLEAN_VALUE__")[-1])

def metadata(pg,actor):
    head=HEAD+";".join(PREPARES)+"; PREPARE other AS INSERT INTO app.as_select1 VALUES(1) RETURNING existing; SET LOCAL ROLE "+actor+";"
    state=dynamic(pg,head,f"""SELECT json_build_object(
      'actor',current_user,'superuser',(SELECT rolsuper FROM pg_roles WHERE rolname=current_user),
      'ownedRoles',ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE')),
      'schemas',ARRAY(SELECT nspname FROM pg_namespace WHERE nspname IN {SCHEMAS} OR oid=pg_my_temp_schema()),
      'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE (nspname IN {SCHEMAS} OR oid=pg_my_temp_schema()) AND has_schema_privilege(oid,'USAGE')),
      'createSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE (nspname IN {SCHEMAS} OR oid=pg_my_temp_schema()) AND has_schema_privilege(oid,'CREATE')),
      'creationSchema',current_schema,'searchPath',current_schemas(true))""")
    state.update(closedNames=["seed","dst","as_select1","tbl_withdata3","q5_prep_nodata","asexecute"],
                 otherRelations=[{"schema":"app","name":"as_select1"}],types=[{"schema":"app","name":t} for t in ["seed","_seed","as_select1","_as_select1"]])
    cols=dynamic(pg,head,"""SELECT json_agg(json_build_object('name',attname,'type',upper(format_type(atttypid,atttypmod)),
      'nullable',NOT attnotnull,'collation',CASE WHEN attcollation<>0 THEN (SELECT collname FROM pg_collation WHERE oid=attcollation) END)
      ORDER BY attnum) FROM pg_attribute WHERE attrelid='app.seed'::regclass AND attnum>0""")
    state["stores"]=[dict(id={"schema":"app","name":"seed"},owner="sqlean_test",readers=["stopped"],columns=cols,
             rows=dynamic(pg,head,"SELECT json_agg(ARRAY[id::text,note] ORDER BY id) FROM app.seed"),
             definition=None,aliases=[],populated=True,indexes=[])]
    site=dynamic(pg,head,"""SELECT json_build_object('database',current_database(),
      'temporarySchema',(SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()),
      'temporaryPrivilege',has_database_privilege(current_user,current_database(),'TEMP'),
      'databaseSpace',dattablespace::bigint,'permanentSpace',dattablespace::bigint,'temporarySpace',dattablespace::bigint,
      'accessMethods',(SELECT json_agg(json_build_array(amname,amtype='t')) FROM pg_am),
      'defaultMethod',current_setting('default_table_access_method'),
      'tablespaces',(SELECT json_agg(json_build_object('name',spcname,'oid',oid::bigint,
        'create',has_tablespace_privilege(current_user,oid,'CREATE'))) FROM pg_tablespace),
      'otherPrepared',ARRAY(SELECT name FROM pg_prepared_statements WHERE name='other'))
      FROM pg_database WHERE datname=current_database()""")
    tables=[{"schema":"app","name":"seed","exposeUnqualified":True,"columns":cols}]
    return head,{"tables":tables,"materializationState":state,"executeIntoState":site}

def registry(exe,path,schema):
    path.write_text('{"statements":[]}')
    for sql in PREPARES:
        proc=invoke(exe,["--schema",str(schema),"--prepared-state",str(path),"--assurance","contract"],sql)
        out=json.loads(proc.stdout)
        assert out["status"]=="valid",(sql,out)
        path.write_text(json.dumps(out["outputPreparedState"]))

def post(pg,head,sql,doc,expected_oncommit):
    place=doc.get("outputTablePlacement")
    if place is None:
        assert doc.get("catalogUnchanged") is True,(sql,doc)
        lines=native(pg,head+sql+";SELECT count(*) FROM pg_class WHERE relname='dst';ROLLBACK")
        assert lines.splitlines()[-1]=="0",(sql,lines)
        return
    ns,name=place["schema"],place["name"]
    id={'schema':ns,'name':name}
    out=doc["outputMaterializationState"]
    [store]=[r for r in out["stores"] if r["id"]==id]
    fields=store["columns"]
    qname='"'+ns+'"."'+name+'"'
    payload=",".join('"'+c["name"]+'"::text' for c in fields)
    stored_rows = (f"(SELECT coalesce(json_agg(ARRAY[{payload}]::text[]),'[]') FROM {qname})"
                   if store["populated"] else "'[]'::json")
    query=f"""SELECT json_build_object('owner',pg_get_userbyid(relowner),'persistence',relpersistence,
      'kind',relkind,'populated',relispopulated,
      'method',(SELECT amname FROM pg_am WHERE oid=relam),'tablespace',reltablespace::bigint,
      'options',coalesce(reloptions,ARRAY[]::text[]),'columns',(SELECT json_agg(json_build_object(
        'name',attname,'type',upper(format_type(atttypid,atttypmod)),'nullable',NOT attnotnull,
        'collation',CASE WHEN attcollation<>0 THEN (SELECT collname FROM pg_collation WHERE oid=attcollation) END)
        ORDER BY attnum) FROM pg_attribute WHERE attrelid=c.oid AND attnum>0),
      'types',(SELECT array_agg(t.typname ORDER BY t.typname) FROM pg_type t WHERE t.oid=c.reltype OR t.typelem=c.reltype),
      'rows',{stored_rows}) FROM pg_class c
       JOIN pg_namespace n ON n.oid=c.relnamespace WHERE n.nspname='{ns}' AND c.relname='{name}'"""
    actual=dynamic(pg,head+sql+";",query)
    assert (actual["kind"],actual["populated"]) == ("m" if store["definition"] is not None else "r",store["populated"]), (sql,actual,store)
    assert actual["owner"]==store["owner"] and (actual["columns"] or [])==fields,(sql,actual,fields)
    assert sorted(actual["rows"],key=str)==sorted(store["rows"],key=str),(sql,actual["rows"],store["rows"])
    assert set(actual["types"])=={name,"_"+name} and all({"schema":ns,"name":n} in out["types"] for n in actual["types"])
    assert (actual["persistence"],actual["method"],actual["tablespace"],actual["options"])==(
        place["persistence"],place["accessMethod"],place["tablespace"],place["options"]),(sql,actual,place)
    assert place["onCommit"]==expected_oncommit,(sql,place)
    if expected_oncommit=="drop":
        assert native(pg,head+sql+f";COMMIT;SELECT to_regclass('{qname}') IS NULL;").splitlines()[-1]=="t"
    elif expected_oncommit=="delete":
        assert native(pg,head+sql+f";COMMIT;SELECT count(*) FROM {qname};").splitlines()[-1]=="0"

MATH = [
    ("selectsource(1/0) WITH NO DATA","22012"),
    ("selectsource(3%0)","22012"), ("selectsource(-7/3)",None), ("selectsource(-7%3)",None),
    ("selectsource(7 / -3)",None), ("selectsource(-2147483648 / -1)","22003"),
    ("selectsource(-2147483648 % -1)",None), ("selectsource(2147483647+1)","22003"),
    ("selectsource(2147483648-1)",None), ("selectsource(65536*65536)","22003"),
    ("selectsource(9223372036854775807+1)","22003"), ("selectsource(1/0,2)","42601"),
    ("selectsource(3+2*4)",None), ("q5(7-10,'word')",None), ("narrow(32768-1)",None),
    ("narrow(32767+1)","22003"), ("narrow(1/0)","22012"),
    ("select1(1/0)",None), ("select1(unknown_column)",None), ("select1((SELECT 1))",None),
]

WRITERS = [
    "PREPARE ins AS INSERT INTO app.seed(id,note) VALUES (9,'extra') RETURNING id",
    "PREPARE param_ins(integer) AS INSERT INTO app.seed(id,note) VALUES ($1,'arg') RETURNING note AS marker,id",
    "PREPARE write_only AS INSERT INTO app.seed(id,note) VALUES (10,'skip')",
]


def extended_cases():
    for prefix in ["", "EXPLAIN ", "EXPLAIN ANALYZE "]:
        stmt = prefix + "CREATE TABLE dst AS EXECUTE "
        for tail, error in MATH:
            yield stmt + tail, error
        for name in ["ins", "ins(1/0)", "param_ins(7)", "param_ins(-3+5)", "write_only"]:
            for suffix in ["", " WITH NO DATA"]:
                yield stmt + name + suffix, None if prefix else "42809"
        yield stmt + "param_ins(1/0)", "22012"
        yield stmt + "param_ins", "42601"


def extended(pg, exe, head, path, plans):
    for command in WRITERS:
        step = invoke(exe, ["--schema", str(path), "--prepared-state", str(plans), "--assurance", "contract"], command)
        answer = json.loads(step.stdout)
        assert answer["status"] == "valid", (command, answer)
        plans.write_text(json.dumps(answer["outputPreparedState"]))
    setup = head + ";".join(WRITERS) + ";"
    n = 0
    for sql, error in extended_cases():
        for text in [sql, canon(exe, sql)]:
            for tier in ["contract", "checked"]:
                result = invoke(exe, ["--schema", str(path), "--prepared-state", str(plans), "--assurance", tier], text)
                model = json.loads(result.stdout)
                want = ("invalid" if error else "valid") if tier == "contract" else ("rejected" if error else "checked")
                assert (result.returncode, model["status"]) == (EXIT_CODES[want], want), (text, tier, model)
                assert model["profile"] == (EXPLAIN if sql.startswith("EXPLAIN") else PROFILE)
                if error:
                    assert model["diagnostic"]["code"] == "postgresql." + error, (text, tier, model)
                    assert "outputMaterializationState" not in model
            if error:
                native(pg, setup + text, error)
            else:
                if "write_only" not in sql:
                    post(pg, setup, text, model, None)
                else:
                    assert "outputTablePlacement" not in model
                    actual = dynamic(pg, setup + text + ";", "SELECT to_regclass('dst') IS NULL")
                    assert actual, (text, model)
                if sql.startswith("EXPLAIN ANALYZE"):
                    state = model["outputMaterializationState"]
                    seed, = [r for r in state["stores"] if r["id"] == {"name": "seed", "schema":"app"}]
                    actual = dynamic(pg, setup + text + ";",
                                     "SELECT json_agg(ARRAY[id::text,note] ORDER BY id,note) FROM app.seed")
                    assert sorted(actual, key=str) == sorted(seed["rows"], key=str), (text, actual, seed)
                elif sql.startswith("EXPLAIN "):
                    assert model.get("catalogUnchanged") and "outputMaterializationState" not in model
            n += 1
    assert n == 192
    return n


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--sqlean",type=Path,default=ROOT/".lake/build/bin/sqlean")
    ap.add_argument("--local-bin",required=True);args=ap.parse_args();exe=args.sqlean.resolve()
    source_cases,rejected=cohorts(exe)
    with connection(args) as pg,TemporaryDirectory() as td:
        base=Path(td)
        ts=base/"ts";ts.mkdir()
        for sql in rejected: native(pg,sql,"42601")
        native(pg,SETUP)
        native(pg,f"CREATE TABLESPACE regress_tblspace LOCATION '{ts}'")
        count=0
        for actor,tests in [("sqlean_test",CASES+[("EXPLAIN "+q,e) for q,e in PLANS]+
                                     [("EXPLAIN (ANALYZE,COSTS OFF) "+q,e) for q,e in ANALYSE]+[(q,None) for q in source_cases]),
                            ("stopped",GUEST)]:
            head,environment=metadata(pg,actor)
            path=base/"schema.json";path.write_text(json.dumps(environment))
            plans=base/"plans.json";registry(exe,plans,path)
            for sql,error in tests:
                for stmt in (sql,canon(exe,sql)):
                    for tier in ["contract","checked"]:
                        proc=invoke(exe,["--schema",str(path),"--prepared-state",str(plans),"--assurance",tier],stmt)
                        doc=json.loads(proc.stdout);want=(("invalid" if error else "valid") if tier=="contract" else ("rejected" if error else "checked"))
                        assert (doc["profile"],doc["status"],proc.returncode)==(EXPLAIN if stmt.upper().startswith("EXPLAIN") else PROFILE,want,EXIT_CODES[want]),(stmt,doc,proc.stderr)
                        if error: assert doc["diagnostic"]["code"]=="postgresql."+error,(stmt,doc)
                    if error: native(pg,head+stmt,error)
                    else:
                        action="drop" if "ON COMMIT DROP" in sql else ("delete" if "ON COMMIT DELETE" in sql else None)
                        post(pg,head,stmt,doc,action)
                    count+=1
            for sql in ["CREATE TABLE dst AS EXECUTE other","EXPLAIN ANALYZE CREATE TABLE dst AS EXECUTE other"]:
                doc=json.loads(invoke(exe,["--schema",str(path),"--prepared-state",str(plans),"--assurance","contract"],sql).stdout)
                assert doc["status"]=="unsupported",(sql,doc)
            native(pg,head+"CREATE TABLE dst AS EXECUTE other","42809")
            native(pg,head+"CREATE TABLE dst AS EXECUTE selectsource(1/0) WITH NO DATA","22012")
            if actor == "sqlean_test":
                count += extended(pg,exe,head,path,plans)
            else:
                for tier in ["contract","checked"]:
                    result=invoke(exe,["--schema",str(path),"--prepared-state",str(plans),"--assurance",tier],
                                  "CREATE TABLE dst AS EXECUTE selectsource(1/0) WITH NO DATA")
                    assert json.loads(result.stdout)["diagnostic"]["code"]=="postgresql.22012"

    print(f"PASS: 48 accepted synthetic witnesses and two native grammar-action rejections; {count} source/canonical prepared table and EXPLAIN comparisons, real relation rows, tuple descriptors, persistence, tablespaces and transaction-end actions")

if __name__=="__main__":main()
