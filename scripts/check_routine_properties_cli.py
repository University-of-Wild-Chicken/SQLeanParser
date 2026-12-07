#!/usr/bin/env python3
"""Read pg_proc attributes, proconfig and support dependencies after ALTER FUNCTION/PROCEDURE/ROUTINE."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection
from check_procedure_call_cli import canonical, native

PROFILE = "sqlean-pg16-routine-properties-v0.1"
SETUP = """
CREATE ROLE owner_r; CREATE ROLE visitor; CREATE SCHEMA attrs AUTHORIZATION owner_r;
GRANT USAGE ON SCHEMA attrs TO visitor;
CREATE FUNCTION attrs.f(x integer) RETURNS integer LANGUAGE SQL AS 'SELECT $1';
CREATE FUNCTION attrs.f(x text) RETURNS text LANGUAGE SQL AS 'SELECT $1';
CREATE FUNCTION attrs.s() RETURNS SETOF integer LANGUAGE SQL AS 'VALUES(1),(2)';
CREATE PROCEDURE attrs.p() LANGUAGE plpgsql AS 'BEGIN END';
CREATE FUNCTION attrs.authorization() RETURNS integer RETURN 1;
ALTER FUNCTION attrs.f(integer) OWNER TO owner_r; ALTER PROCEDURE attrs.p() OWNER TO owner_r;
CREATE FUNCTION attrs.sup(internal) RETURNS internal LANGUAGE internal AS 'text_starts_with_support';
CREATE FUNCTION attrs.bad(internal) RETURNS integer LANGUAGE internal AS 'int4um';
"""
SUPPORTS = """
SELECT coalesce(json_agg(json_build_object('oid',p.oid::int,'schema',n.nspname,'name',proname,
 'returnsInternal',prorettype='internal'::regtype,'pinned',p.oid<16384)),'[]')
FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
WHERE (n.nspname='attrs' AND proname IN ('sup','bad')) OR (n.nspname='pg_catalog' AND proname='text_starts_with_support')
"""
ATTRS = """
SELECT json_agg(json_build_object('oid',p.oid::int,'returnsSet',proretset,
 'volatility',CASE provolatile WHEN 'i' THEN 'immutable' WHEN 's' THEN 'stable' ELSE 'volatile' END,
 'strict',proisstrict,'securityDefiner',prosecdef,'leakproof',proleakproof,
 'parallelSafety',CASE proparallel WHEN 's' THEN 'safe' WHEN 'r' THEN 'restricted' ELSE 'unsafe' END,
 'cost',procost::int,'rows',prorows::int,'support',nullif(prosupport::oid,0)::int,
 'supportDependency',(SELECT refobjid::int FROM pg_depend WHERE classid='pg_proc'::regclass
      AND objid=p.oid AND refclassid='pg_proc'::regclass AND refobjid=p.prosupport AND deptype='n'),
 'config',(SELECT coalesce(json_agg(json_build_array(split_part(k,'=',1),split_part(k,'=',2)) ORDER BY i),'[]')
   FROM unnest(proconfig) WITH ORDINALITY v(k,i))) ORDER BY p.oid)
FROM pg_proc p WHERE pronamespace='attrs'::regnamespace AND proname IN ('f','p','s','authorization')
"""
OBJECTS = """
SELECT json_agg(json_build_object('kind',CASE WHEN prokind='p' THEN 'procedure' ELSE 'function' END,
 'oid',oid::int,'name',proname,'schema','attrs','owner',pg_get_userbyid(proowner),'parent',NULL,
 'arguments',ARRAY(SELECT format_type(t,NULL) FROM unnest(proargtypes) t)) ORDER BY oid)
FROM pg_proc WHERE pronamespace='attrs'::regnamespace AND proname IN ('f','p','s','authorization')
"""
CASES = [
    ("sqlean_test","ALTER FUNCTION AUTHORIZATION STRICT","valid",None,None),
    ("sqlean_test","ALTER ROUTINE AUTHORIZATION() IMMUTABLE SECURITY DEFINER","valid",None,None),
    ("owner_r","ALTER FUNCTION attrs.f(x integer) IMMUTABLE RETURNS NULL ON NULL INPUT PARALLEL SAFE COST 9","valid",None,None),
    ("owner_r","ALTER ROUTINE attrs.f(int) NOT LEAKPROOF EXTERNAL SECURITY DEFINER RESTRICT","valid",None,None),
    ("sqlean_test","ALTER FUNCTION attrs.f(text) LEAKPROOF CALLED ON NULL INPUT SECURITY INVOKER","valid",None,None),
    ("sqlean_test","ALTER FUNCTION attrs.s ROWS 4 COST +12 PARALLEL RESTRICTED","valid",None,None),
    ("owner_r","ALTER PROCEDURE attrs.p() EXTERNAL SECURITY DEFINER SET enable_seqscan TO off","valid",None,None),
    ("sqlean_test","ALTER ROUTINE attrs.s() SET enable_seqscan TO DEFAULT SET enable_hashjoin TO 'YES' SET enable_hashjoin TO 'n'","valid",None,None),
    ("sqlean_test","ALTER FUNCTION attrs.s SET enable_indexscan FROM CURRENT RESET enable_seqscan","valid",None,None),
    ("owner_r","ALTER PROCEDURE attrs.p RESET ALL SECURITY INVOKER","valid",None,None),
    ("sqlean_test","ALTER FUNCTION attrs.s SUPPORT attrs.sup","valid",None,None),
    ("sqlean_test","ALTER FUNCTION attrs.s SUPPORT pg_catalog.text_starts_with_support","valid",None,None),
    ("owner_r","ALTER FUNCTION attrs.f(integer) LEAKPROOF","invalid","postgresql.42501","42501"),
    ("visitor","ALTER PROCEDURE attrs.p() SECURITY DEFINER","invalid","postgresql.42501","42501"),
    ("sqlean_test","ALTER PROCEDURE attrs.p STRICT","invalid","postgresql.42P13","42P13"),
    ("sqlean_test","ALTER ROUTINE attrs.p IMMUTABLE","invalid","postgresql.42P13","42P13"),
    ("sqlean_test","ALTER FUNCTION attrs.f(integer) IMMUTABLE VOLATILE","invalid","postgresql.42601","42601"),
    ("sqlean_test","ALTER FUNCTION attrs.f(integer) PARALLEL nope","invalid","postgresql.42601","42601"),
    ("sqlean_test","ALTER FUNCTION attrs.f(integer) ROWS 3","invalid","postgresql.22023","22023"),
    ("sqlean_test","ALTER FUNCTION attrs.s COST -1","invalid","postgresql.22023","22023"),
    ("sqlean_test","ALTER FUNCTION attrs.s ROWS 0","invalid","postgresql.22023","22023"),
    ("sqlean_test","ALTER FUNCTION attrs.s SET enable_seqscan TO 'sometimes'","invalid","postgresql.22023","22023"),
    ("owner_r","ALTER FUNCTION attrs.f(integer) SUPPORT attrs.sup","invalid","postgresql.42501","42501"),
    ("sqlean_test","ALTER FUNCTION attrs.s SUPPORT attrs.bad","invalid","postgresql.42P17","42P17"),
    ("sqlean_test","ALTER FUNCTION attrs.s SUPPORT attrs.absent","invalid","postgresql.42883","42883"),
    ("sqlean_test","ALTER PROCEDURE attrs.f(int) SECURITY DEFINER","invalid","postgresql.42809","42809"),
    ("sqlean_test","ALTER FUNCTION attrs.s COST 2.25","unsupported","routine_property.numeric",None),
    ("sqlean_test","ALTER FUNCTION attrs.s SET work_mem TO '2MB'","unsupported","routine_property.config",None),
]


def sample(pg, actor, sql=""):
    return json.loads(native(pg, "BEGIN; SET ROLE "+actor+"; SET enable_indexscan=off; SET search_path=pg_catalog,attrs; "+sql+"; RESET ROLE; "+ATTRS+"; ROLLBACK"))


def fixture(pg, actor):
    return {"tables": [], "alterObjectState":{"database":"postgres","actor":actor,"ownedRoles":[actor],
      "superuser":actor=="sqlean_test","schemas":["attrs","pg_catalog"],"usable":["attrs","pg_catalog"],
      "writable":["attrs"] if actor!="visitor" else [],"searchPath":["pg_catalog","attrs"],"extensions":[],
      "objects":json.loads(native(pg,OBJECTS)),"dependencies":[]},
      "routinePropertyState":{"attributes":sample(pg,actor),"supports":json.loads(native(pg,SUPPORTS)),
                             "current":[["enable_indexscan",False]]}}


def report(path,sql,status,code=None,tier="contract"):
    r=invoke(["--assurance",tier,"--schema",str(path)],stdin=sql)
    d=json.loads(r.stdout)
    assert (r.returncode,d["status"],d["profile"])==(EXIT_CODES[status],status,PROFILE),(sql,d)
    if code: assert d["diagnostic"]["code"]==code,(sql,d)
    return d


def fixed_routine_alterations(pg):
    generated = json.loads((ROOT/"fixtures/postgresql_grammar/synthetic.json").read_text())
    originals = [json.loads(line) for line in (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    families = {"AlterFunctionStmt", "AlterObjectDependsStmt"}
    state_query = """SELECT coalesce(json_agg(to_jsonb(p) ORDER BY p.oid),'[]') FROM pg_proc p;
      SELECT coalesce(json_agg(to_jsonb(d) ORDER BY objid, refobjid),'[]') FROM pg_depend d WHERE deptype='x';"""
    def outcome(statement):
        proc = subprocess.run([*pg,"-XqAt","-v","ON_ERROR_STOP=1","-v","VERBOSITY=verbose"],
                              input="BEGIN; SET search_path=pg_catalog,attrs;" + statement.rstrip(";") +
                                    ";" + state_query + "ROLLBACK;", capture_output=True, text=True)
        if proc.returncode:
            match = re.search(r"ERROR:  ([0-9A-Z]{5}):",proc.stderr)
            assert match, proc.stderr
            return match.group(1), None
        return "00000", proc.stdout
    for source in (generated, originals):
        rows = [r for r in source if r.get("grammar_family") in families]
        misses = 0
        for row in rows:
            sql = row["sql"]
            parsed = invoke(["--postgres"],stdin=sql)
            expected = outcome(sql)
            if parsed.returncode:
                assert source is generated and " . * " in sql and expected[0] == "42601", (row["id"],sql,expected[0])
                misses += 1
                continue
            printed = parsed.stdout.strip().rstrip(";")
            assert canonical(printed) == printed
            assert outcome(printed) == expected, (row["id"],sql,printed,expected[0])
        assert misses == (4 if source is generated else 0)
        print(f"Checked {len(rows)} fixed ALTER inputs against pg_proc, pg_depend and SQLSTATE, "
              f"{len(rows)-misses} typed, {misses} rejected by both parsers.")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin",required=True)
    with connection(ap.parse_args()) as pg, TemporaryDirectory() as tmp:
        assert int(native(pg,"SHOW server_version_num"))//10000==16
        native(pg,SETUP)
        fixed_routine_alterations(pg)
        p=Path(tmp)/"routine.json"
        for actor,sql,status,code,pgcode in CASES:
            p.write_text(json.dumps(fixture(pg,actor)))
            rewritten=canonical(sql)
            assert canonical(rewritten)==rewritten,sql
            for text in [sql,rewritten]:
                d=report(p,text,status,code)
                if pgcode:
                    native(pg,"BEGIN; SET ROLE "+actor+"; "+text+";",pgcode)
                else:
                    actual=sample(pg,actor,text)
                    if status=="valid": assert d["outputRoutinePropertyState"]["attributes"]==actual,(text,d,actual)
        for edit in ["SUPPORT attrs.sup","SUPPORT pg_catalog.text_starts_with_support","SUPPORT attrs.sup",
                     "SET enable_seqscan TO off SET enable_hashjoin TO on","RESET enable_seqscan","RESET ALL"]:
            sql="ALTER FUNCTION attrs.s() "+edit
            p.write_text(json.dumps(fixture(pg,"sqlean_test")))
            d=report(p,sql,"valid")
            native(pg,sql)
            assert d["outputRoutinePropertyState"]["attributes"]==sample(pg,"sqlean_test"),sql
        report(p,"ALTER ROUTINE attrs.s() VOLATILE","checked",tier="checked")
        sql="ALTER PROCEDURE attrs.p() STRICT"
        report(p,sql,"rejected","postgresql.42P13",tier="checked")
        sqlite=invoke(["--render-assurance","sqlite"],stdin=sql)
        assert sqlite.returncode and json.loads(sqlite.stdout)["status"]!="rendered"
    print(f"Passed {len(CASES)} original/canonical routine property pairs and six support/configuration transitions.")


if __name__=="__main__":
    main()
