#!/usr/bin/env python3
"""Compare typed cast/column modifiers with PostgreSQL raw trees, typmodin and stored descriptors."""
from argparse import ArgumentParser, Namespace
from pathlib import Path
import json
import subprocess
from tempfile import TemporaryDirectory

from check_postgresql_cli import connection, sql_literal
from check_postgresql_raw_actions_cli import compile_oracle
from check_vendored_postgresql_cli import compare_trees

PROFILE = "sqlean-pg16-type-modifiers-v0.1"
CASES = [
    ("SELECT null::numeric(5,'2')", "00000", "numeric", "numeric(5,2)", "numeric(5,2)"),
    ("SELECT null::time(10)", "00000", "time", "time(6)", "time(6) without time zone"),
    ("SELECT null::numeric(-1,-2)", "22023", None, None, None),
    ("SELECT null::numeric(0)", "22023", None, None, None),
    ("SELECT null::numeric(1001,0)", "22023", None, None, None),
    ("SELECT null::varchar(0)", "22023", None, None, None),
    ("SELECT CAST(NULL AS numeric(5,'-2') ARRAY[3])", "00000", "numeric", "numeric(5,-2)[]", "numeric(5,-2)[]"),
    ("CREATE TABLE modifier_t(a numeric(5,1+1))", "42601", None, None, None),
    ("CREATE TABLE modifier_t(a custom_typmod('label'))", "42704", None, None, None),
    ("CREATE TABLE modifier_t(a mod_enum('label'))", "42601", None, None, None),
    ("CREATE TABLE modifier_t(a numeric('5',2))", "00000", "a", "NUMERIC(5, 2)", "numeric(5,2)"),
    ("CREATE TABLE modifier_t(a numeric(5,round(1.1)))", "42601", None, None, None),
    ("SELECT null::numeric(1,2,3)", "22023", None, None, None),
    ("SELECT null::numeric(5,NULL)", "42601", None, None, None),
    ("SELECT null::numeric(2.0)", "22P02", None, None, None),
    ("SELECT null::numeric(5,(SELECT 1))", "42601", None, None, None),
    ("CREATE TABLE IF NOT EXISTS existing(a numeric(5,1+1))", "00000", None, None, None),
    ("SELECT NULL::SETOF int", "00000", "int4", "int32", "integer"),
    ("SELECT CAST(NULL AS SETOF int ARRAY[3])", "00000", "int4", "integer[]", "integer[]"),
    ("SELECT CAST(NULL AS SETOF numeric(5,'2'))", "00000", "numeric", "numeric(5,2)", "numeric(5,2)"),
    ("SELECT 1::SETOF numeric(5,1+1)", "42601", None, None, None),
    ("SELECT JSON_OBJECT(RETURNING SETOF int)", "0A000", None, None, None),
    ("SELECT JSON_ARRAY(1 RETURNING SETOF numeric(5,1+1))", "42601", None, None, None),
    ("CREATE TABLE modifier_t(a SETOF int)", "42P16", None, None, None),
    ("CREATE TABLE modifier_t(a SETOF numeric(5,1+1))", "42601", None, None, None),
    ("SELECT * FROM XMLTABLE('/r' PASSING XMLPARSE(DOCUMENT '<r/>') COLUMNS c SETOF int)", "42P16", None, None, None),
]

def report(binary, opts, sql):
    p = subprocess.run([binary,*opts],input=sql,text=True,capture_output=True,check=False)
    assert not p.stderr and p.returncode in {0,1,3}, (sql,p)
    return json.loads(p.stdout)

def verify(binary, bins):
    with TemporaryDirectory() as directory:
        root = Path(directory)
        library = compile_oracle(bins,root)
        state = root/"catalog.json"
        state.write_text(json.dumps({"tables":[{"name":"existing","columns":[{"name":"a","type":"int"}]}],
            "typeCatalog":{"searchPath":["pg_catalog","public"],"closedNamespaces":["pg_catalog","public"],
                           "enums":[{"name":"mod_enum","schema":"public","labels":["label"]}],"relations":[]}}))
        pairs,expectations,commands = [],[],[
            "CREATE TYPE mod_enum AS ENUM ('label'); CREATE TABLE existing(a int);",
            "CREATE FUNCTION pg_temp.test(q text) RETURNS text LANGUAGE plpgsql AS $$BEGIN EXECUTE q; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END$$;"]
        descriptors = 0
        for sql,code,label,decl,native_type in CASES:
            item = report(binary,["--postgres-typed","--schema",str(state)],sql)["statements"][0]
            canonical = item["canonical"]
            assert isinstance(item["ast"],dict) and item["static"]["profile"] == PROFILE,(sql,item)
            pairs.append((sql,canonical))
            for form in (sql,canonical):
                for tier in ("contract","checked"):
                    r = report(binary,["--assurance",tier,"--schema",str(state)],form)
                    expected = (("valid" if tier=="contract" else "checked") if code == "00000" else
                                ("invalid" if tier=="contract" else "rejected"))
                    assert r["profile"] == PROFILE and r["status"] == expected, (form,r)
                    if code != "00000":
                        assert r["diagnostic"]["code"] == "postgresql."+code, (form,r)
                    elif label and sql.startswith("SELECT"):
                        assert r["outputColumns"] == [{"name":label,"type":decl,"nullable":True}], (form,r)
                    elif label:
                        [tab] = [t for t in r["outputCatalog"]["tables"] if t["name"]=="modifier_t"]
                        [col] = tab["columns"]
                        assert (col["name"],col["type"]) == (label,decl), (form,r)
                    else:
                        assert r["catalogUnchanged"], (form,r)
                commands += ["BEGIN;", "SELECT pg_temp.test("+sql_literal(form)+");"]
                expectations.append(code)
                if label:
                    relation = "modifier_t"
                    if sql.startswith("SELECT"):
                        relation = "observed"
                        commands += ["CREATE TEMP VIEW observed AS " + form.rstrip().removesuffix(";") + ";"]
                    commands += ["SELECT a.attname,format_type(a.atttypid,a.atttypmod) FROM pg_attribute a "
                                 "WHERE a.attrelid="+sql_literal(relation)+"::regclass AND a.attnum=1;"]
                    expectations.append(label+"|"+native_type)
                    descriptors += 1
                commands += ["ROLLBACK;"]
        # Stock absence applies only with no additional catalog facts.
        from check_initial_standalone_ddl_cli import previous as before_ddl
        empty, partial = root / "empty.json", root / "partial.json"
        empty.write_text('{"tables":[]}')
        partial.write_text('{"tables":[{"name":"u","columns":[{"name":"v","type":"int"}]}]}')
        # Both types are absent before the explicit CREATE TYPE fixture.
        for query, *_ in CASES[8:10]:
            fresh = report(binary,["--assurance","contract"],query)
            assert fresh["status"] == "invalid" and fresh["diagnostic"]["code"] == "postgresql.42704", fresh
            scoped = report(binary,["--assurance","contract","--schema",str(empty)],query)
            missing = report(binary,["--assurance","contract","--schema",str(partial)],query)
            assert scoped["standaloneDDL"] == {"rule":"type-modifier","sqlstate":"42704"}
            assert before_ddl(scoped, fresh, query) == missing
            assert missing["status"] == "unsupported" and missing["diagnostic"]["code"] == "type_modifier_catalog"
        for literal,code in (("SELECT 'bad'::numeric(5,'2')","22P02"), ("SELECT 'bad'::time(10)","22007")):
            fresh = report(binary,["--assurance","contract"],literal)
            assert fresh["status"] == "invalid" and fresh["diagnostic"]["code"] == "postgresql."+code, fresh
            scoped = report(binary,["--assurance","contract","--schema",str(empty)],literal)
            assert scoped["status"] == "invalid" and scoped["diagnostic"]["code"] == "postgresql."+code
            assert scoped["externalConditions"] and scoped["standaloneCalls"]["priorDiagnostic"]["code"] == "type_modifier_catalog"
            missing = report(binary,["--assurance","contract","--schema",str(partial)],literal)
            assert missing["status"] == "unsupported" and missing["diagnostic"]["code"] == "type_modifier_catalog"
        type_modes = [("SETOF numeric(5,'2')","valid",None), ("time(10)","valid",None),
                      ("numeric(5,1+1)","invalid","42601"), ("numeric(-1,-2)","invalid","22023"),
                      ("custom_typmod('label')","invalid","42704"), ("mod_enum('label')","invalid","42601")]
        for fragment,status,code in type_modes:
            mode = report(binary,["--postgres-typed","--mode","type-name","--schema",str(state)],fragment)
            assert mode["status"] == "typed" and mode["static"]["status"] == status,(fragment,mode)
            if code:
                assert mode["static"]["code"] == "postgresql."+code,(fragment,mode)
        with connection(Namespace(local_bin=str(bins))) as pg:
            assert all(compare_trees(pg,library,pairs).values()), pairs
            commands.insert(0,"SHOW server_version_num;")
            actual = subprocess.run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input="\n".join(commands),
                                    text=True,capture_output=True,check=True).stdout.splitlines()
            assert actual[0]=="160015", actual[0]
            assert actual[1:]==expectations, [(i,a,b) for i,(a,b) in enumerate(zip(actual[1:],expectations)) if a!=b]
    print(f"PASS: {len(pairs)} equal native raw trees, {len(pairs)*2} native SQLSTATEs, {descriptors} native descriptors, "
          f"{len(pairs)*4} checked and declarative modifier results, {len(type_modes)} type-mode judgments, 1 missing-catalog control")

def verify_contexts(binary, bins):
    """Check stored parameter OIDs, expression typmods and invalid modifier inputs."""
    cases = [
        ("PREPARE q(numeric(5,'2')) AS SELECT $1", "00000", "numeric"),
        ("PREPARE q(numeric(5,1+1)) AS SELECT $1", "42601", None),
        ("PREPARE q(numeric(0,'1')) AS SELECT $1", "22023", None),
        ("SELECT JSON_ARRAY(1 RETURNING numeric(5,'2'))", "42846", None),
        ("SELECT JSON_ARRAY(1 RETURNING numeric(5,1+1))", "42601", None),
        ("SELECT JSON_ARRAY(1 RETURNING pg_catalog.varchar('9'))", "00000", "character varying(9)"),
        ("SELECT JSON_OBJECT('k':1 RETURNING pg_catalog.varchar('15'))", "00000", "character varying(15)"),
        ("SELECT * FROM XMLTABLE('/r' PASSING x COLUMNS c numeric(5,'2'))", "42703", None),
        ("SELECT * FROM XMLTABLE('/r' PASSING x COLUMNS c numeric(5,1+1))", "42703", None),
        ("SELECT * FROM XMLTABLE('/r' PASSING XMLPARSE(DOCUMENT '<r/>') COLUMNS c numeric(5,'2'))", "00000", "numeric(5,2)"),
        ("SELECT * FROM XMLTABLE('/r' PASSING XMLPARSE(DOCUMENT '<r/>') COLUMNS c numeric(5,1+1))", "42601", None),
        ("SELECT * FROM XMLTABLE('/r' PASSING XMLPARSE(DOCUMENT '<r/>') COLUMNS c numeric(0,'1'))", "22023", None),
        ("SELECT TREAT(1 AS numeric(5,'2'))", "00000", "numeric"),
        ("SELECT TREAT(1 AS numeric(5,1+1))", "00000", "numeric"),
        ("SELECT TREAT(1 AS numeric(0,'2')[])", "00000", "numeric"),
        ("SELECT TREAT(1 AS numeric(5,missing_name))", "00000", "numeric"),
        ("SELECT XMLSERIALIZE(CONTENT XMLPARSE(DOCUMENT '<r/>') AS pg_catalog.varchar('20'))",
         "00000", "character varying(20)"),
        ("SELECT XMLSERIALIZE(DOCUMENT XMLPARSE(DOCUMENT '<r/>') AS pg_catalog.varchar('15') NO INDENT)",
         "00000", "character varying(15)"),
        ("SELECT XMLSERIALIZE(CONTENT XMLPARSE(DOCUMENT '<r/>') AS numeric(5,'2'))", "42846", None),
        ("SELECT XMLSERIALIZE(CONTENT XMLPARSE(DOCUMENT '<r/>') AS numeric(5,1+1))", "42601", None),
        ("SELECT * FROM json_to_record('{}') AS r(v numeric(5,'2'))", "00000", "numeric(5,2)"),
        ("SELECT * FROM json_to_record('{}') AS (v numeric(5,'2')[])", "00000", "numeric(5,2)[]"),
        ("SELECT * FROM json_to_record('{}') AS r(v numeric(5,1+1))", "42601", None),
        ("SELECT * FROM json_to_record('{}') AS r(v numeric(0,'1'))", "22023", None),
        ("SELECT * FROM json_to_record('{}') AS r(v SETOF numeric(5,'2'))", "42P16", None),
        ("SELECT * FROM ROWS FROM (jsonb_to_recordset('[]') AS (v numeric(5,'2')), "
         "json_to_record('{}') AS (w numeric(6,'3'))) WITH ORDINALITY AS r", "00000", "numeric(5,2)"),
        ("SELECT * FROM ROWS FROM (json_to_record('{}')) AS r(v numeric(5,'2'))", "00000", "numeric(5,2)"),
        ("SELECT * FROM pg_catalog.jsonb_to_record('{}'::jsonb) AS r(v numeric(5,'2'), w numeric(6,'3'))",
         "00000", "numeric(5,2)"),
    ]
    syntax = [
        "CREATE TYPE t AS (v numeric(5,'2'))",
        "SELECT JSON_ARRAY(SELECT 1 RETURNING numeric(5,'2'))",
        "SELECT JSON_ARRAYAGG(n ORDER BY n ASC RETURNING numeric(5,'2')) FROM t",
        "SELECT JSON_OBJECTAGG('k':n RETURNING numeric(5,'2')) FROM t",
        "PREPARE m(numeric(5,'2')) AS DELETE FROM t WHERE n=$1 RETURNING n",
        "SELECT * FROM XMLTABLE('/r' PASSING x COLUMNS c numeric(5,'2') PATH 'a', d numeric(6,'3') DEFAULT 1)",
        "SELECT * FROM ROWS FROM (f(1) AS (v numeric(5,'2'), u int), g('x') AS (v numeric(6,'3'))) AS r",
        "SELECT * FROM f(1) AS r(t pg_catalog.varchar('10') COLLATE \"C\", k numeric(5,1+1))",
        "SELECT TREAT(1 AS custom(missing_name))",
        "SELECT DEFAULT BETWEEN 1.25::SETOF int ARRAY[1] AND DEFAULT",
        "SELECT CAST(DEFAULT AS SETOF int)",
        "SELECT FROM XMLTABLE(1.25 PASSING 1.25 COLUMNS c SETOF int ARRAY NULL)",
        "ALTER TABLE t ADD v SETOF int ARRAY[1]",
        "CREATE FUNCTION f() TRANSFORM FOR TYPE int, FOR TYPE SETOF int ARRAY",
        "DROP OPERATOR ~ (NONE, SETOF int), ~ (SETOF int ARRAY[1], int)",
    ]
    pairs = [(s,report(binary,["--postgres-typed"],s)["statements"][0]["canonical"]) for s in
             [c[0] for c in cases] + syntax]
    with TemporaryDirectory() as directory, connection(Namespace(local_bin=str(bins))) as pg:
        library = compile_oracle(bins,Path(directory))
        equal = compare_trees(pg,library,pairs)
        assert all(equal.values()), {k:v for k,v in equal.items() if not v}
        for (source,canonical),(_,state,descriptor) in zip(pairs[:len(cases)],cases,strict=True):
            for text in (source,canonical):
                for tier in ("contract","checked"):
                    r = report(binary,["--assurance",tier],text)
                    expected = ("valid" if tier=="contract" else "checked") if state=="00000" else (
                        "invalid" if tier=="contract" else "rejected")
                    assert r["status"] == expected, (text,r)
                    if state!="00000":
                        assert r["diagnostic"]["code"]=="postgresql."+state, (text,r)
                    elif source.startswith("PREPARE"):
                        assert r["outputPreparedState"]["statements"][0]["parameterTypes"]==["NUMERIC"],r
                        assert r["outputPreparedState"]["statements"][0]["outputColumns"][0]["type"]=="numeric",r
                    else:
                        assert r["outputColumns"][0]["type"]==descriptor.replace("character varying","varchar"),(text,r)
                descriptor_sql = ""
                if descriptor is not None:
                    if source.startswith("PREPARE"):
                        descriptor_sql = "SELECT parameter_types[1]::text FROM pg_prepared_statements WHERE name='q';"
                    else:
                        descriptor_sql = ("CREATE TEMP VIEW observation AS "+text.rstrip().removesuffix(";")+
                                          "; SELECT format_type(atttypid,atttypmod) FROM pg_attribute "
                                          "WHERE attrelid='observation'::regclass AND attnum=1;")
                process = subprocess.run([*pg,"-XqAt"],text=True,capture_output=True,check=True,
                    input=text.rstrip().removesuffix(";")+";\n\\echo RESULT :SQLSTATE\n"+descriptor_sql)
                lines = process.stdout.splitlines()
                assert "RESULT "+state in lines, (text,lines,process.stderr)
                if descriptor is not None:
                    assert lines[-1] == descriptor, (text,lines)
        from check_create_population_cli import INITIAL, observe, pg as psql
        psql(pg,"CREATE SCHEMA ddl;")
        sql="CREATE TABLE keys (id int4) PARTITION BY RANGE(id)"
        for shadow in (False,True):
            before,state,rows,_=observe(pg,sql, INITIAL+("CREATE TYPE ddl.int4 AS ENUM ('x');" if shadow else ""))
            assert state=="00000" and rows[0]["partition"]["classes"]==["enum_ops" if shadow else "int4_ops"]
            schema=Path(directory)/"tables.json"
            schema.write_text(json.dumps(before))
            for tier in ("contract","checked"):
                r=report(binary,["--assurance",tier,"--schema",schema],sql)
                assert r["status"] == ("unsupported" if shadow else ("valid" if tier=="contract" else "checked")),r
                if not shadow:
                    partition=r["outputCatalog"]["tableStorage"]["stored"][0]["properties"]["partition"]
                    assert partition[1][0]["operatorClass"]=="int4_ops",partition
    descriptors = 2 * sum(descriptor is not None for _, _, descriptor in cases)
    print(f"PASS: {len(pairs)} additional native raw trees, {2*len(cases)} source/canonical SQLSTATEs, "
          f"{descriptors} native parameter/output descriptor comparisons and two partition-key namespace snapshots")


if __name__ == "__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--binary",type=Path,required=True)
    p.add_argument("--local-bin",type=Path,required=True)
    a=p.parse_args()
    verify(a.binary.resolve(),a.local_bin.resolve())
    verify_contexts(a.binary.resolve(),a.local_bin.resolve())
