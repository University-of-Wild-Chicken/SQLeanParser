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

MIXED = """
CREATE FUNCTION attrs.mix() RETURNS integer RETURN 1;
CREATE PROCEDURE attrs.mix(i integer) LANGUAGE plpgsql AS 'BEGIN END';
CREATE FUNCTION public.mix(i integer) RETURNS integer RETURN 2;
CREATE PROCEDURE public.mix() LANGUAGE plpgsql AS 'BEGIN END';
"""
SETUP += MIXED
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
 'cost',procost::float8,'rows',prorows::float8,'support',nullif(prosupport::oid,0)::int,
 'supportDependency',(SELECT refobjid::int FROM pg_depend WHERE classid='pg_proc'::regclass
      AND objid=p.oid AND refclassid='pg_proc'::regclass AND refobjid=p.prosupport AND deptype='n'),
 'config',(SELECT coalesce(json_agg(json_build_array(split_part(k,'=',1),split_part(k,'=',2)) ORDER BY i),'[]')
   FROM unnest(proconfig) WITH ORDINALITY v(k,i))) ORDER BY p.oid)
FROM pg_proc p WHERE pronamespace='attrs'::regnamespace AND proname IN ('f','p','s','authorization')
 OR (pronamespace IN ('attrs'::regnamespace,'public'::regnamespace) AND proname='mix')
"""
OBJECTS = """
SELECT json_agg(json_build_object('kind',CASE WHEN prokind='p' THEN 'procedure' ELSE 'function' END,
 'oid',oid::int,'name',proname,'schema',pronamespace::regnamespace::text,'owner',pg_get_userbyid(proowner),'parent',NULL,
 'arguments',ARRAY(SELECT format_type(t,NULL) FROM unnest(proargtypes) t)) ORDER BY oid)
FROM pg_proc WHERE pronamespace='attrs'::regnamespace AND proname IN ('f','p','s','authorization')
 OR (pronamespace IN ('attrs'::regnamespace,'public'::regnamespace) AND proname='mix')
"""
ORIGINAL_ATTRS = """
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
ORIGINAL_OBJECTS = """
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
    ("sqlean_test","ALTER FUNCTION attrs.s COST 2.25","valid",None,None),
    ("sqlean_test","ALTER FUNCTION attrs.s SET work_mem TO '2MB'","valid",None,None),
]


# Keep the real pg_proc value by promoting float4 to float8 before JSON
# conversion. This also distinguishes a 24-bit rounding tie from truncation.
NUMERICS = (
    "COST 2.25", "COST .5", "COST 1.", "COST 3.125", "COST 1.00", "COST 0.1", "COST 1e-45",
    "COST 1e38", "COST 1e40", "COST 1e+5", "COST 1_000.25", "COST 01_23",
    "COST 2.3_45", "COST 1e1_0", "COST 214748364_7", "COST 214748364_8",
    "COST 0x1_f", "COST 0o1_0", "COST 0b_101", "COST 0x8000_0000",
    "COST 16777216", "COST 16777217", "COST 16777218", "COST 16777219", "COST 33554434",
    "COST 1.000000059604644775390625", "COST 1.000000059604644775390626",
    "COST 1.000000059604645", "COST 1.000000178813934326171875",
    "COST 1.1754943508222875e-38", "COST 3.4028234663852886e38", "COST 3.402824e38",
    "ROWS 4.75", "ROWS 0.1", "ROWS +5e-1", "ROWS 16777219", "ROWS 1e-45", "ROWS 1e40",
    "ROWS 2147483649 COST +1.50", "COST .125 ROWS 2.5e3 PARALLEL SAFE",
)
MEMORY = (
    "SET work_mem TO '2MB'", "SET work_mem TO 200", "SET work_mem TO 1.25e3",
    "SET work_mem TO '1.5MB'", "SET work_mem TO '63.5kB'", "SET work_mem TO '65024B'",
    "SET work_mem TO '2 MB'", "SET work_mem TO '  2MB  '", "SET work_mem TO '0.1MB'",
    "SET work_mem TO '1.234GB'", "SET work_mem TO '1TB'", "SET work_mem TO '1e2'",
    "SET work_mem TO '2147483647kB'", "SET work_mem FROM CURRENT",
    "SET work_mem TO '2MB' RESET work_mem", "SET work_mem TO '1MB' SET work_mem TO DEFAULT",
    "SET sort_mem TO '3MB'", "SET sort_mem FROM CURRENT", "SET work_mem TO '2MB' RESET sort_mem",
    "SET maintenance_work_mem TO '1MB'", "SET maintenance_work_mem TO '1024kB'",
    "SET vacuum_mem TO '1GB'", "SET maintenance_work_mem FROM CURRENT",
    "SET statement_timeout TO 250", "SET statement_timeout TO '1min'", "SET statement_timeout FROM CURRENT",
    "SET statement_timeout TO '1.5min'", "SET statement_timeout TO '1.5s'",
    "SET idle_session_timeout TO '1.5h'", "SET idle_in_transaction_session_timeout TO '.25d'",
    "SET lock_timeout TO '-500us'", "SET lock_timeout TO '-0.500ms'", "SET lock_timeout TO '.1ms'",
    "SET statement_timeout TO '2147483647499us'", "SET statement_timeout TO '2147483647.49ms'",
    "SET work_mem TO 1_000", "SET work_mem TO 0x40", "SET work_mem TO +0125",
    "SET lock_timeout TO '2s'", "SET lock_timeout FROM CURRENT",
    "SET idle_in_transaction_session_timeout TO '1h'", "SET idle_session_timeout TO '2d'",
    "SET work_mem TO '2MB' SET enable_seqscan TO off SET work_mem TO '100kB'",
    "SET work_mem TO '2MB' RESET work_mem SET work_mem FROM CURRENT",
    "SET work_mem TO '1MB' SET enable_nestloop TO on RESET ALL SET statement_timeout FROM CURRENT",
    "COST 2.25 SET work_mem TO '1GB' ROWS 13.5 SET enable_hashjoin FROM CURRENT",
)
MORE_BOOLEAN = (
    "enable_bitmapscan", "enable_hashagg", "enable_indexonlyscan", "enable_mergejoin", "enable_nestloop",
    "enable_partition_pruning", "enable_sort", "jit",
)
REJECTED = (
    ("COST 0_0.12", "22023"), ("COST 0o40000000000", "22023"),
    ("COST 0.0", "22023"), ("COST -0.25", "22023"), ("COST -1e39", "22023"),
    ("COST 1e-46", "22023"), ("ROWS 1e-100", "22023"), ("ROWS -0.25", "22023"),
    ("ROWS 0.0", "22023"), ("COST 0.5 COST 1", "42601"), ("ROWS 1 ROWS 1", "42601"),
    ("SET work_mem TO -1", "22023"), ("SET work_mem TO '-1MB'", "22023"),
    ("SET work_mem TO 1", "22023"), ("SET work_mem TO '63kB'", "22023"),
    ("SET work_mem TO '65023B'", "22023"), ("SET work_mem TO '2147483648kB'", "22023"),
    ("SET work_mem TO '2TB'", "22023"), ("SET work_mem TO '2mb'", "22023"),
    ("SET work_mem TO 'wrong'", "22023"), ("SET work_mem TO '1M'", "22023"),
    ("SET work_mem TO 1,2", "22023"), ("SET maintenance_work_mem TO '1023kB'", "22023"),
    ("SET lock_timeout TO '+.1ms'", "22023"), ("SET lock_timeout TO '-501us'", "22023"),
    ("SET work_mem TO '+.1MB'", "22023"), ("SET statement_timeout TO '2147483647500us'", "22023"),
    ("SET statement_timeout TO '2147483647.5ms'", "22023"),
    ("SET statement_timeout TO '30d'", "22023"), ("SET statement_timeout TO '1m'", "22023"),
    ("SET lock_timeout TO 'oops'", "22023"), ("SET jit TO 'o'", "22023"),
    # compute_common_attribute runs first, then singleton evaluation in
    # backend order, followed by the original SET/RESET sequence.
    ("PARALLEL bogus COST -1.5", "22023"), ("SET work_mem TO 'bad' PARALLEL bogus", "42601"),
    ("PARALLEL bogus SUPPORT attrs.absent", "42883"), ("SET work_mem TO 1 SUPPORT attrs.absent", "42883"),
    ("SET work_mem TO 1 COST 0.5 COST 0.25", "42601"),
)
ROUTINE_EDITS = (
    ("ALTER FUNCTION mix COST 0.125", "00000"),
    ("ALTER PROCEDURE mix SECURITY DEFINER", "00000"),
    ("ALTER ROUTINE mix SECURITY INVOKER", "42725"),
    ("ALTER FUNCTION mix(integer) STRICT", "42809"),
    ("ALTER PROCEDURE mix() SECURITY DEFINER", "42809"),
    ("ALTER FUNCTION public.mix IMMUTABLE", "00000"),
    ("ALTER PROCEDURE public.mix SET work_mem TO '2MB'", "00000"),
    ("ALTER ROUTINE attrs.mix SECURITY DEFINER", "42725"),
    ("ALTER PROCEDURE attrs.p() SET work_mem TO '2MB'", "00000"),
    ("ALTER ROUTINE attrs.p SET work_mem FROM CURRENT SET statement_timeout TO '1s'", "00000"),
    ("ALTER FUNCTION attrs.f(integer) COST 0.125", "00000"),
    ("ALTER FUNCTION attrs.f(integer) ROWS 0.25", "22023"),
    ("ALTER FUNCTION attrs.f COST 1", "42725"),
    ("ALTER PROCEDURE attrs.f SECURITY DEFINER", "42883"),
    ("ALTER FUNCTION missing.s COST 1", "3F000"),
    ("ALTER PROCEDURE attrs.p SECURITY DEFINER SECURITY INVOKER COST 1", "42601"),
    ("ALTER PROCEDURE attrs.p COST 0.5", "42P13"),
)
BASE = "ALTER FUNCTION attrs.s "
MORE = ([(BASE + edit, "00000") for edit in NUMERICS + MEMORY] +
        [(BASE + "SET " + key + " TO 'YES'", "00000") for key in MORE_BOOLEAN] +
        [(BASE + edit, code) for edit, code in REJECTED] + list(ROUTINE_EDITS))
CHAIN = (
    "COST 0.1 ROWS 0.25 SET work_mem TO '3MB'",
    "SET enable_hashjoin TO off SET work_mem FROM CURRENT ROWS 1e-45",
    "COST 1e40 SET statement_timeout FROM CURRENT RESET enable_hashjoin",
    "COST 16777217 ROWS 1e38 RESET work_mem", "RESET ALL",
)
SESSION = ("SET enable_indexscan=off; SET enable_hashjoin=on; SET work_mem='2MB'; "
           "SET maintenance_work_mem='64MB'; SET statement_timeout='8s'; SET lock_timeout=0; "
           "SET search_path=pg_catalog,attrs,public;")
CURRENT = [["enable_indexscan", False], ["enable_hashjoin", True], ["work_mem", "2MB"],
           ["maintenance_work_mem", "64MB"], ["statement_timeout", "8s"], ["lock_timeout", "0"]]


def validate_defaults(pg):
    names = [*MORE_BOOLEAN, "work_mem", "maintenance_work_mem", "statement_timeout",
             "lock_timeout", "idle_session_timeout", "idle_in_transaction_session_timeout"]
    for key in names:
        observed = native(pg, "SELECT vartype,context,coalesce(unit,''),coalesce(min_val,''),coalesce(max_val,'') "
                          f"FROM pg_settings WHERE name='{key}'")
        if key in MORE_BOOLEAN:
            expected = "bool|user|||"
        elif key.endswith("_mem"):
            minimum = 64 if key == "work_mem" else 1024
            expected = f"integer|user|kB|{minimum}|2147483647"
        else:
            expected = "integer|user|ms|0|2147483647"
        assert observed == expected, (key, observed)
    observed = native(pg, "BEGIN;" + SESSION + "".join(f"SHOW {key};" for key, _ in CURRENT) + "ROLLBACK;")
    assert observed.splitlines() == ["off", "on", "2MB", "64MB", "8s", "0"], observed


def property_controls(pg, p):
    validate_defaults(pg)
    start = fixture(pg, "sqlean_test")
    # Compare the full original inventory before any changes. All five old
    # estimates are integral here and should agree with float8 promotion.
    for sql, current in ((ORIGINAL_ATTRS, start["routinePropertyState"]["attributes"]),
                         (ORIGINAL_OBJECTS, start["alterObjectState"]["objects"])):
        original = json.loads(native(pg, sql))
        ids = {row["oid"] for row in original}
        assert len(ids) == 5 and [row for row in current if row["oid"] in ids] == original
    p.write_text(json.dumps(start))
    for sql, expected in MORE:
        printed = canonical(sql)
        assert canonical(printed) == printed, (sql, printed)
        for text in (sql, printed):
            if expected == "00000":
                attrs = sample(pg, "sqlean_test", text)
            else:
                native(pg, "BEGIN;" + SESSION + text + "; ROLLBACK;", expected)
            for tier in ("contract", "checked"):
                good, bad = ("valid", "invalid") if tier == "contract" else ("checked", "rejected")
                result = report(p, text, good if expected == "00000" else bad,
                                None if expected == "00000" else "postgresql." + expected, tier)
                if expected == "00000":
                    assert result["outputRoutinePropertyState"]["attributes"] == attrs, (text, result, attrs)
    for printed in (False, True):
        before = start
        history = []
        for edit in CHAIN:
            q = BASE + edit
            history.append(canonical(q) if printed else q)
            p.write_text(json.dumps(before))
            result = report(p, history[-1], "valid")
            after = result["outputRoutinePropertyState"]
            assert after["attributes"] == sample(pg, "sqlean_test", ";".join(history)), history
            assert after["current"] == CURRENT and after["supports"] == start["routinePropertyState"]["supports"]
            before = dict(start, routinePropertyState=after)
    for current, wanted in (([], "unsupported"), ([["work_mem", "2048kB"]], "invalid"),
                            ([["work_mem", True]], "invalid"), ([["work_mem", "99MB"], ["work_mem", "99MB"]], "invalid")):
        state = dict(start["routinePropertyState"], current=current)
        p.write_text(json.dumps(dict(start, routinePropertyState=state)))
        report(p, BASE + "SET work_mem FROM CURRENT", wanted,
               "routine_property.config" if wanted == "unsupported" else "routine_property.state")
    for patch in ({"cost": 0.1}, {"cost": 0}, {"rows": 0.125}, {"unexpected": 1}):
        malformed = json.loads(json.dumps(start))
        malformed["routinePropertyState"]["attributes"][0].update(patch)
        p.write_text(json.dumps(malformed))
        report(p, BASE + "STRICT", "invalid", "routine_property.state")
    p.write_text(json.dumps(start))
    for edit in ("SET work_mem TO '0x40'", "SET search_path TO attrs", "SET work_mem TO '0xFF'"):
        report(p, BASE + edit, "unsupported", "routine_property.config")


def sample(pg, actor, sql=""):
    return json.loads(native(pg, "BEGIN; SET ROLE "+actor+"; "+SESSION+sql+"; RESET ROLE; "+ATTRS+"; ROLLBACK"))


def fixture(pg, actor):
    return {"tables": [], "alterObjectState":{"database":"postgres","actor":actor,"ownedRoles":[actor],
      "superuser":actor=="sqlean_test","schemas":["attrs","pg_catalog","public"],"usable":["attrs","pg_catalog","public"],
      "writable":["attrs","public"] if actor=="sqlean_test" else ["attrs"] if actor!="visitor" else [],"searchPath":["pg_catalog","attrs","public"],"extensions":[],
      "objects":json.loads(native(pg,OBJECTS)),"dependencies":[]},
      "routinePropertyState":{"attributes":sample(pg,actor),"supports":json.loads(native(pg,SUPPORTS)),
                             "current":CURRENT}}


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
        property_controls(pg,p)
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
    print(f"Passed {len(CASES)} routine property pairs, {len(MORE)} numeric, configuration and error-order pairs, "
          f"two chains of {len(CHAIN)} actions and six support/configuration transitions.")


if __name__=="__main__":
    main()
