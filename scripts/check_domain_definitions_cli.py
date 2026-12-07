#!/usr/bin/env python3
"""Replay the pinned PostgreSQL domain grammar through typed parsing, catalog checking and native DDL."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_create_schema_cli import native
from check_foreign_definitions_cli import render
from check_postgresql_cli import ROOT, connection, run, sql_literal
from check_type_definitions_cli import predicate

FAMILIES = {"CreateDomainStmt", "AlterDomainStmt"}
PROFILE = "sqlean-pg16-domain-definitions-v0.1"
CONTROLS = [
    ("CREATE DOMAIN box int[2][3]", "00000"),
    ("CREATE DOMAIN box setof int array[5]", "00000"),
    ("CREATE DOMAIN box numeric(4,2)[1]", "00000"),
    ("CREATE DOMAIN box int CHECK (value > 0) CHECK (value < 20)", "00000"),
    ("CREATE DOMAIN box int CONSTRAINT a CHECK (value > 0) CONSTRAINT a CHECK (value < 20)", "42710"),
    ("CREATE DOMAIN box int NULL NULL", "00000"),
    ("CREATE DOMAIN box int NOT NULL NULL", "42601"),
    ("CREATE DOMAIN box int DEFAULT NULL DEFAULT 1", "42601"),
    ("CREATE DOMAIN box text COLLATE \"C\"", "00000"),
    ("CREATE DOMAIN box int COLLATE \"C\"", "42804"),
    ("CREATE DOMAIN box int GENERATED ALWAYS AS (3) STORED", "XX000"),
    ("CREATE DOMAIN box int PRIMARY KEY", "42601"),
    ("CREATE DOMAIN box int UNIQUE", "42601"),
    ("CREATE DOMAIN box int CHECK(value>0) NO INHERIT", "42P17"),
    ("ALTER DOMAIN dom ADD UNIQUE USING INDEX ix", "42601"),
    ("ALTER DOMAIN dom ADD FOREIGN KEY (n) REFERENCES tab", "42601"),
    ("ALTER DOMAIN dom ADD EXCLUDE (n WITH ~)", "42601"),
    ("ALTER DOMAIN dom ADD PRIMARY KEY(n)", "42601"),
    ("ALTER DOMAIN dom ADD CHECK (DEFAULT + DEFAULT)", "42601"),
    ("ALTER DOMAIN dom ADD CHECK (1.25)", "42804"),
    ("ALTER DOMAIN dom SET DEFAULT DEFAULT", "42601"),
    ("ALTER DOMAIN dom SET DEFAULT TRUE", "42804"),
    ("ALTER DOMAIN dom SET DEFAULT '4'", "00000"),
    ("ALTER DOMAIN dom ADD CHECK(value > 10)", "23514"),
    ("ALTER DOMAIN dom ADD CHECK(value > 10) NOT VALID", "00000"),
    ("ALTER DOMAIN dom ADD CHECK(value > 0) NO INHERIT", "00000"),
    ("ALTER DOMAIN dom SET NOT NULL", "23502"),
    ("ALTER DOMAIN dom DROP CONSTRAINT IF EXISTS no_constraint", "00000"),
    ("ALTER DOMAIN dom VALIDATE CONSTRAINT no_constraint", "42704"),
    ("ALTER DOMAIN pg_catalog.int4 DROP NOT NULL", "42809"),
]

# The projection deliberately omits OIDs allocated by CREATE DOMAIN, preserving
# stable schema-qualified identities for the base, array, collation and checks.
DOMAIN_ROWS = """SELECT coalesce(jsonb_agg(jsonb_build_object('id',jsonb_build_object('schema',n.nspname,'name',t.typname),
  'owner',pg_get_userbyid(t.typowner),'base',jsonb_build_object('schema',bn.nspname,'name',b.typname),
  'array',jsonb_build_object('schema',an.nspname,'name',a.typname),'modifier',t.typtypmod,'dimensions',t.typndims,
  'collation',CASE WHEN c.oid IS NOT NULL THEN jsonb_build_object('schema',cn.nspname,'name',c.collname) END,
  'defaultValue',t.typdefault,'notNull',t.typnotnull,'checks',coalesce((SELECT jsonb_agg(jsonb_build_array(conname,convalidated,
  pg_get_expr(conbin,0)) ORDER BY conname COLLATE "C") FROM pg_constraint WHERE contypid=t.oid),'[]'::jsonb))
  ORDER BY n.nspname COLLATE "C",t.typname COLLATE "C"),'[]'::jsonb)
 FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace JOIN pg_type b ON b.oid=t.typbasetype
 JOIN pg_namespace bn ON bn.oid=b.typnamespace JOIN pg_type a ON a.oid=t.typarray JOIN pg_namespace an ON an.oid=a.typnamespace
 LEFT JOIN pg_collation c ON c.oid=t.typcollation LEFT JOIN pg_namespace cn ON cn.oid=c.collnamespace
 WHERE t.typtype='d' AND (n.nspname='public' OR n.oid=pg_my_temp_schema())"""

OBSERVE = """CREATE FUNCTION public.observe_domain(q text) RETURNS jsonb LANGUAGE plpgsql AS $body$
DECLARE result jsonb;
BEGIN EXECUTE q;
  result := (""" + DOMAIN_ROWS + """);
  RAISE EXCEPTION USING ERRCODE='ZX001';
EXCEPTION WHEN SQLSTATE 'ZX001' THEN RETURN jsonb_build_array('00000',result);
WHEN OTHERS THEN RETURN jsonb_build_array(SQLSTATE,NULL); END $body$;"""

def source_cases():
    generated = [x["sql"] for x in json.loads((ROOT / "fixtures/postgresql_grammar/synthetic.json").read_text())
                 if x["grammar_family"] in FAMILIES]
    upstream = [x["sql"] for x in map(json.loads, (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines())
                if x["grammar_family"] in FAMILIES]
    assert (len(generated), len(upstream)) == (100, 82)
    return [(x, "generated", None) for x in generated] + [(x, "upstream", None) for x in upstream] + [
        (x, "control", state) for x, state in CONTROLS]

def snapshot(pg, names):
    names |= {"int2","int4","int8","bpchar","bool","float4","float8","timestamptz","timetz","varbit","C"}
    names |= {"_" + name for name in names}
    literals = ",".join(map(sql_literal, sorted(names)))
    types = json.loads(native(pg, f"""SELECT json_agg(json_build_object('id',json_build_object('schema',n.nspname,'name',t.typname),
      'kind',t.typtype,'array',CASE WHEN a.oid IS NOT NULL THEN json_build_object('schema',an.nspname,'name',a.typname) END,
      'collation',CASE WHEN c.oid IS NOT NULL THEN json_build_object('schema',cn.nspname,'name',c.collname) END,
      'usable',has_type_privilege(t.oid,'USAGE')) ORDER BY t.oid) FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
      LEFT JOIN pg_type a ON a.oid=t.typarray LEFT JOIN pg_namespace an ON an.oid=a.typnamespace LEFT JOIN pg_collation c
      ON c.oid=t.typcollation LEFT JOIN pg_namespace cn ON cn.oid=c.collnamespace
      WHERE n.nspname IN ('public','pg_catalog') AND t.typname IN ({literals})"""))
    state = json.loads(native(pg, """CREATE TEMP TABLE domain_probe_temp(i int); SELECT json_build_object(
      'temporarySchema',(SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()),'database', current_database(),'actor',current_user,'superuser',rolsuper,
      'ownedRoles',ARRAY(SELECT rolname FROM pg_roles WHERE pg_has_role(oid,'USAGE')),
      'schemas', ARRAY(SELECT nspname FROM pg_namespace),
      'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
      'createSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'CREATE')),
      'creationSchema',current_schema,'searchPath',current_schemas(true))
      FROM pg_roles WHERE rolname=current_user"""))
    cols = json.loads(native(pg, """SELECT json_agg(json_build_object('schema',nspname,'name',collname) ORDER BY 1::text)
      FROM pg_collation JOIN pg_namespace n ON n.oid=collnamespace WHERE collencoding IN (-1,pg_char_to_encoding(current_setting('server_encoding')))"""))
    rows = json.loads(native(pg, DOMAIN_ROWS))
    values = json.loads(native(pg, "SELECT json_agg(v) FROM public.cells"))
    routines = json.loads(native(pg, f"""SELECT coalesce(jsonb_agg(DISTINCT jsonb_build_object('schema',nspname,'name',proname)),'[]'::jsonb)
      FROM pg_proc JOIN pg_namespace ON pronamespace=pg_namespace.oid WHERE proname IN ({literals}) AND nspname IN ('pg_catalog','public')"""))
    stock = native(pg, """SELECT NOT EXISTS(SELECT FROM pg_operator JOIN pg_namespace ON oprnamespace=pg_namespace.oid
      WHERE nspname IN ('public') AND oprname IN ('=','<>','<','>','<=','>=','+','-','*','/')) AND
      NOT EXISTS(SELECT FROM pg_cast c LEFT JOIN pg_depend d ON d.classid='pg_cast'::regclass AND d.objid=c.oid
        WHERE c.oid >= 16384)""") == "t"
    state.update(types=types, closedNames=sorted(names), collations=cols, domains=[], closedRoutines=sorted(names),
                 routines=routines, stockScalars=stock)
    for row in rows:
        assert row["id"]["name"] == "dom" and row.pop("checks") == []
        del row["array"]
        state["domains"].append({**row, "constraints": [], "expressionChecks": [], "values": values})
    return state

def projection(state):
    result = []
    for d in state["domains"]:
        current = {k:v for k,v in d.items() if k not in {"values","constraints","expressionChecks"}}
        current["array"] = next(t["array"] for t in state["types"] if t["id"] == d["id"])
        current["checks"] = sorted([(c["name"],c["validated"],c["predicate"]) for c in d["constraints"]])
        current["checks"] += [(c["name"],c["validated"],c["expression"]) for c in d["expressionChecks"]]
        current["checks"].sort()
        result.append(current)
    return sorted(result, key=lambda r: (r["id"]["schema"],r["id"]["name"]))

def refutations(lean_root, path, cases):
    observations = path.with_name("refutations.json")
    observations.write_text(json.dumps(cases))
    code = """import Tests.WrittenDomains
#eval show IO Nat from do
  let some schema ← IO.getEnv "SQLEAN_DOMAIN_SCHEMA" | throw (IO.userError "missing catalog")
  let some cases ← IO.getEnv "SQLEAN_DOMAIN_CASES" | throw (IO.userError "missing observations")
  SQLean.Tests.checkWrittenDomainRefutations schema cases
"""
    env = {**os.environ, "SQLEAN_DOMAIN_SCHEMA": str(path), "SQLEAN_DOMAIN_CASES": str(observations)}
    replay = subprocess.run(["lake","env","lean","--stdin"],input=code,text=True,capture_output=True,
                            cwd=lean_root,env=env,timeout=120)
    assert replay.returncode == 0 and replay.stdout.strip() == str(len(cases)), (replay.stdout,replay.stderr)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--lean-root",type=Path,default=ROOT)
    args = parser.parse_args()
    cases = source_cases()
    counts = Counter()
    with connection(args) as pg, TemporaryDirectory() as tmp:
        native(pg, "CREATE DOMAIN dom integer; CREATE TABLE cells(v dom); INSERT INTO cells VALUES (3),(NULL)")
        native(pg, OBSERVE)
        names = {w.lower() for sql,_,_ in cases for w in re.findall(r"[a-zA-Z_][a-zA-Z0-9_]*",sql)}
        path = Path(tmp) / "schema.json"
        path.write_text(json.dumps({"tables":[],"domainState":snapshot(pg,names)}))
        forms = []
        for sql,group,expected in cases:
            canonical = render(args.binary, sql)
            assert render(args.binary, canonical) == canonical, sql
            forms.extend((text,group,expected) for text in (sql,canonical))
        all_sql = "\n".join("SELECT public.observe_domain(" + sql_literal(sql) + ");" for sql,_,_ in forms)
        observations = list(map(json.loads,run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"], input="CREATE TEMP TABLE domain_probe_temp(i int);\n" + all_sql).stdout.splitlines()))
        rejected = []
        for i, ((sql,group,expected),(code,domains)) in enumerate(zip(forms, observations, strict=True)):
            if i % 2: assert observations[i] == observations[i-1], sql
            if expected: assert expected == code, (sql,expected,code)
            proc = subprocess.run([args.binary,"--assurance","contract","--schema",path],input=sql,text=True,capture_output=True,timeout=25)
            answer = json.loads(proc.stdout)
            assert answer.get("profile") == PROFILE, (sql,answer,proc.stderr)
            status = answer["status"]
            counts[group,status] += 1
            assert status == ("valid" if code == "00000" else "invalid"), (sql,code,answer)
            if status == "invalid":
                rejected.append((sql,code))
                assert answer["diagnostic"]["code"] == "postgresql." + code, (sql,code,answer)
            else:
                transitions = projection(answer["outputDomainState"])
                expected_rows = []
                for row in domains:
                    d = next(x for x in answer["outputDomainState"]["domains"] if x["id"] == row["id"])
                    integer_checks = {c["name"] for c in d["constraints"]}
                    expected_rows.append({**row,"checks":[(n,v,predicate(p) if n in integer_checks else p) for n,v,p in row["checks"]]})
                assert transitions == expected_rows, (sql,transitions,expected_rows)
        refutations(args.lean_root, path, rejected)
    print(f"PASS: {len(forms)} domain source/canonical observations, {len(rejected)} Lean no-successor proofs, {dict(sorted(counts.items()))}")

if __name__ == "__main__":
    main()
