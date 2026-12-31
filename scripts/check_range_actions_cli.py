#!/usr/bin/env python3
"""Replay typed FROM applications against PostgreSQL 16.15, without executing their bodies."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, compare_typed, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_range_projection_cli import catalog, observe, previous as prior_range
from check_select_dependencies_cli import EMPTY, corpus, observe as parse_state
from check_stock_call_inputs_cli import ids

PROFILE = "sqlean-pg16-range-actions-v0.1"
REVIEWED = ids("""
    16675 16678-16681 16684-16686 16689-16696 16703-16706 16745-16748 16878-16879 17042-17044 17088
    17129-17131 17155 17166 17223-17247 17342-17343 17345 17460 17464-17465 17467 17469-17470 17472 17474
    17476 17478 17539 17598-17606 17635 17722-17725 17744 17776-17779 17821 17885 18353 18892-18893 19174
    21000 25171 32566 33048-33052 33099 33102 33111 33115-33116 33118-33120 33139-33141 33143 33145-33147
    33171-33172 33193-33194 33278 33280-33287 33329-33330 33346-33347 33371-33373 33375 33389-33392
    33398-33403 33430 33435 33439-33441 33444-33445 33456 34235-34240 34245-34246 34266-34267 34291
    34448-34450 34454 34721 34734-34736 34738-34739 35176-35177 36065 36243-36245 36624 36839 36995 37135
    37235-37237 37239-37243 37245-37247 37249-37252 37254-37264 37268-37269 37272-37273
""")
HELD = set(ids("""
    17166 17227 17474 17478 17539 17598 17635 17744 17821 18353 18892-18893 19174 21000 25171 32566 33048
    33099 33278 33439 34246 34291 34448-34450 34721 36065 36839 36995 37236-37237 37254-37255 37258
"""))
RESOLVED = [i for i in REVIEWED if i not in HELD]
INCOMPATIBLE = ids("33119 37242 37256-37257 37260 37262 37264 37268 37272")
UNDEFINED_RECORD = ids("33052 34240")
INVALID = set(INCOMPATIBLE + UNDEFINED_RECORD)
SITES = {
    "element-array": ids("33139-33140"),
    "range-subtype-array": ids("33141"),
    "common-scalar": ids("37235 37239-37241"),
    "common-array": ids("37245-37247 37259"),
    "range": ids("37249 37252 37256"),
    "ranges": ids("37261-37262"),
    "multirange": ids("37250-37251 37257"),
    "multiranges": ids("37263-37264"),
    "four": ids("37242-37243"),
    "dargs": ids("33119-33120"),
    "ddate": ids("33111"),
    "dvar": ids("33115-33116 33118"),
    "nonarray": ids("37260"),
}
PAIRS = "ee9fc21d4c9d5072a74324c6e1a4dbc3eb2bad2e6cc89d989688f989964df9f3"
TREES = "39ed3601459a2e93ffcc6522796ca3d7bd50a4dc1b5764524633d181468eb8c2"
LIST_PAIRS = "219af354140562cb895ad498a9cec9db15a2bdea5ffa6cbcc65ab743aeae1409"
LIST_TREES = "dd5f1f92f86fd774064be61cd0622a72123b11c7e874dd26ad19330aee8453f8"
PRIOR = "8e46f7212236450d0af6204f3db208186ebc37a919bbd21b6610bb099446be31"
CURRENT = "1484bea2b89fff3c92779612a722e90571e012666b2fa3700332287ab80e4841"
NATIVE = "091d70eff1d97ee43b9d00c1ce87f3c59f2cee71c6cf055d4a8ee14966451142"
SIGNATURES_COUNT = 107


def decision(i):
    if i in INCOMPATIBLE:
        return "invalid", "postgresql.42883"
    if i in UNDEFINED_RECORD:
        return "invalid", "postgresql.42601"
    return "valid", None


def changed():
    texts = corpus()
    return {texts[i]: decision(i) for i in RESOLVED}


def previous(i, row):
    if i not in RESOLVED:
        return row
    require(row["profile"] == PROFILE and (row["status"], code(row)) == decision(i), (i, row))
    return prior_range(i, row)


def verify_changed(indexed):
    require([i for i, _ in indexed] == RESOLVED and digest(indexed) == CURRENT,
            ("range action decisions changed", len(indexed), digest(indexed)))
    for i, row in indexed:
        plan = row["staticContract"]
        require(row["profile"] == PROFILE and row["application"]["kind"] == "select-application"
                and (row["status"], code(row)) == decision(i)
                and plan["status"] == row["status"] and plan["kind"] == "select-range-actions"
                and plan["conditions"] == row["externalConditions"] and len(plan["conditions"]) == 4, (i, row))
        if i in INVALID:
            require(row["evidence"] == "none" and "outputColumns" not in row and "outputCollations" not in row
                    and plan["candidate"]["detail"], (i, row))
        else:
            require(row["catalogUnchanged"] and row["evidence"] == "declarative-derivation"
                    and row["typePrecision"] == "exact" and plan["bindings"], (i, row))


# Reference declarations use inert stubs for regression-only objects. Input
# types, OUT modes, set properties and named composite layouts are preserved.
DDL = """
CREATE EXTENSION hstore;
CREATE EXTENSION pg_buffercache;
CREATE EXTENSION pg_visibility;
CREATE EXTENSION pg_freespacemap;
CREATE EXTENSION pg_walinspect;
CREATE EXTENSION pgstattuple;
CREATE EXTENSION pageinspect;
CREATE EXTENSION tablefunc;
CREATE SEQUENCE regular_table;
CREATE SEQUENCE matview_visibility_test;
CREATE SEQUENCE test_partition;
CREATE SEQUENCE copyfreeze;
CREATE SEQUENCE freespace_tab;
CREATE SEQUENCE test_ginidx;
CREATE SEQUENCE test_hashidx;
CREATE TYPE rngfunc2 AS (rngfuncid int, f2 int);
CREATE TYPE rngfunc AS (rngfuncid int, rngfuncsubid int, rngfuncname text);
CREATE TYPE rngfunc_rescan_t AS (i int, s bigint);
CREATE TYPE my_crosstab_result AS (rowid text,rowdt timestamp,temperature int,test_result text,
                                 test_startdate timestamp,volts float8);
CREATE TYPE users AS (userid text,seq int,email text,todrop bool,moredrop int,enabled bool);
ALTER TYPE users DROP ATTRIBUTE todrop;
CREATE TYPE int8_tbl AS (q1 bigint,q2 bigint);
CREATE TYPE int4_tbl AS (f1 int);
CREATE TYPE found_test_tbl AS (a int);
CREATE TYPE record_type AS (x text, y int, z boolean);
CREATE TYPE tabwithcols AS (a int,b int,c int,d int);
CREATE TYPE person_type AS (id int,name text);
CREATE TYPE partitioned_table AS (a int,b text);
"""
SIGNATURES = """
rngfunct(int) RETURNS SETOF rngfunc2
getrngfunc1(int) RETURNS int
getrngfunc2(int) RETURNS SETOF int
getrngfunc3(int) RETURNS SETOF text
getrngfunc4(int) RETURNS rngfunc
getrngfunc5(int) RETURNS SETOF rngfunc
getrngfunc6(int) RETURNS record
getrngfunc7(int) RETURNS SETOF record
getrngfunc8(int) RETURNS int
getrngfunc9(int) RETURNS rngfunc
rngfunc_mat(int,int) RETURNS SETOF rngfunc_rescan_t
rngfunc_sql(int,int) RETURNS SETOF rngfunc_rescan_t
rngfunc(in f1 int, out f2 int)
rngfunc() RETURNS TABLE(a int)
rngfuncr(in f1 int, out f2 int, out text)
rngfuncb(in f1 int, inout f2 int, out text)
insert_tt2(text,text) RETURNS SETOF int
get_first_user() RETURNS users
get_users() RETURNS SETOF users
rngfuncbar() RETURNS SETOF text
testrngfunc() RETURNS SETOF record
crosstab_out(text,out rowid text,out att1 text,out att2 text,out att3 text) RETURNS SETOF record
crosstab_named(text,text) RETURNS SETOF my_crosstab_result
crosstab_out(text,text,out rowid text,out rowdt timestamp,out temperature int,out test_result text,out test_startdate timestamp,out volts float8) RETURNS SETOF record
chkrolattr() RETURNS TABLE ("role" name,rolekeyword text,canlogin bool,replication bool)
chksetconfig() RETURNS TABLE (db name,"role" name,rolkeyword text,setconfig text[])
chkumapping() RETURNS TABLE (umname name,umserver name,umoptions text[])
functest_sri1() RETURNS SETOF int
functest_sri2() RETURNS SETOF int
compare_relfilenode_part(text) RETURNS TABLE (relname name,relkind "char",state text)
mki8(bigint,bigint) RETURNS int8_tbl
mki4(int) RETURNS int4_tbl
hash_join_batches(text) RETURNS TABLE (original int,final int)
test_table_func_rec() RETURNS SETOF found_test_tbl
test_table_func_row() RETURNS SETOF found_test_tbl
test_ret_set_scalar(int,int) RETURNS SETOF int
test_ret_rec_dyn(int) RETURNS record
test_ret_set_rec_dyn(int) RETURNS SETOF record
sc_test() RETURNS SETOF integer
ret_query1(out int,out int) RETURNS SETOF record
ret_query2(int) RETURNS SETOF record_type
return_dquery() RETURNS SETOF int
returnqueryf() RETURNS SETOF tabwithcols
tftest(int) RETURNS TABLE(a int,b int)
rttest() RETURNS SETOF int
leaker_1(bool) RETURNS integer
conflict_test() RETURNS SETOF int8_tbl
get_from_partitioned_table(int) RETURNS partitioned_table
list_partitioned_table() RETURNS SETOF int
testpolym(int) RETURNS TABLE(a int)
explain_parallel_sort_stats() RETURNS SETOF text
explain_sq_limit() RETURNS SETOF text
get_all_persons() RETURNS SETOF person_type
unbounded_syntax_test1a(int) RETURNS TABLE(a int,b int,c int)
unbounded_syntax_test1b(int) RETURNS TABLE(a int,b int,c int)
unbounded_syntax_test2a(int) RETURNS TABLE(a int,b int,c int)
unbounded_syntax_test2b(int) RETURNS TABLE(a int,b int,c int)
f1(in i int, out j int)
unnest1(anyarray) RETURNS SETOF anyelement
unnest2(anyarray) RETURNS SETOF anyelement
array_to_set(anyarray) RETURNS SETOF record
dup(anyelement,out f2 anyelement,out f3 anyarray)
dup(anycompatible,anycompatiblearray,out f3 anycompatible,out f4 anycompatiblearray)
f1(anyelement,anyarray,anycompatible,anycompatible,out x anyarray,out y anycompatiblearray)
polyf(anyelement,anyarray,anycompatible,anycompatible,out x anyarray,out y anycompatiblearray)
mr_outparam_succeed(anymultirange,out r anymultirange,out t text)
mr_outparam_succeed2(anymultirange,out r anyarray,out t text)
mr_outparam_succeed3(anymultirange,out r anyrange,out t text)
mr_outparam_succeed4(anyrange,out r anymultirange,out t text)
mr_inoutparam_succeed(out i anyelement,inout r anymultirange)
mr_table_succeed(anyelement,anymultirange) RETURNS TABLE(i anyelement,r anymultirange)
outparam_succeed(anyrange,out r anyrange,out t text)
outparam2_succeed(anyrange,out lu anyarray,out ul anyarray)
inoutparam_succeed(out i anyelement,inout r anyrange)
table_succeed(anyrange) RETURNS TABLE(l anyelement,u anyelement)
"""
VARIANTS = {
    "nonarray": "anyctest(anycompatiblenonarray,anycompatiblenonarray) RETURNS anycompatiblearray",
    "dargs": "dfunc(a int,b int,c int=0,d int=0) RETURNS TABLE(a int,b int,c int,d int)",
    "ddate": "dfunc(a varchar,b numeric,c date=current_date) RETURNS TABLE(a varchar,b numeric,c date)",
    "dvar": "dfunc(a varchar='def a',out _a varchar,c numeric=NULL,out _c numeric)",
    "element-array": "duplic(anyelement,out j anyelement,out k anyarray)",
    "range-subtype-array": "duplic(anycompatiblerange,out j anycompatible,out k anycompatiblearray)",
    "common-scalar": "anyctest(anycompatible,anycompatible) RETURNS anycompatible",
    "common-array": "anyctest(anycompatible,anycompatiblearray) RETURNS anycompatiblearray",
    "range": "anyctest(anycompatible,anycompatiblerange) RETURNS anycompatiblerange",
    "multirange": "anyctest(anycompatible,anycompatiblemultirange) RETURNS anycompatiblemultirange",
    "ranges": "anyctest(anycompatiblerange,anycompatiblerange) RETURNS anycompatible",
    "multiranges": "anyctest(anycompatiblemultirange,anycompatiblemultirange) RETURNS anycompatible",
    "four": "anyctest(anyelement,anyarray,anycompatible,anycompatible) RETURNS anycompatiblearray",
}


def declare(db, signature):
    db.execute(f"CREATE FUNCTION public.{signature} LANGUAGE SQL AS $$SELECT NULL$$")


def setup(db):
    # REGCLASS accepts a visible sequence. Keep the ordinary table set
    # empty even for these external dependencies and named composites.
    db.execute(DDL)
    require(db.execute("""
        SELECT count(*) FILTER (WHERE relkind IN ('r','p')), count(*) FILTER (WHERE relkind='S')
          FROM pg_class WHERE relnamespace='public'::regnamespace
        """).fetchone() == (0, 7), "unexpected public table or sequence inventory")
    db.execute("SET check_function_bodies = off")
    for line in SIGNATURES.strip().splitlines():
        declare(db, line)


def signature(entry, many):
    return entry["schema"], entry["name"], tuple(entry["inputs"]), many


def native_type(t):
    t = t.replace("timestamp without time zone", "timestamp").replace("character varying", "varchar")
    return {"boolean": "bool", "integer": "int32"}.get(t, t)


def compare(row, actual, functions):
    plan = row["staticContract"]
    if isinstance(actual, str):
        require(code(row) == "postgresql." + actual, (actual, row))
        c = plan["candidate"]
        # Require the failed signature independently, including for 42883.
        matches = [f for f in functions.values()
                   if signature(f["binding"], None) == signature(c, None)]
        require(len(matches) == 1, (c, matches))
        if actual == "42601":
            require(matches[0]["binding"]["result"]["kind"] == "record", (c, matches))
        return
    native = sorted(signature(f["binding"], f["returnsSet"]) for f in actual["functions"])
    inferred = sorted(signature(b, b["returnsSet"]) for b in plan["bindings"])
    require(native == inferred and row["status"] == "valid", (native, inferred))
    columns = [[c["name"], c["type"], coll]
               for c, coll in zip(row["outputColumns"], row["outputCollations"], strict=True)]
    require(columns == [[n, native_type(t), c] for n, t, c in actual["columns"]], (columns, actual))


def analyze(db, sql, functions):
    # A failed Parse aborts its transaction. Roll it back before checking
    # the other form or the next declaration in this signature inventory.
    with db.transaction(force_rollback=True):
        return observe(db, sql, functions)


def replay(args, path, db):
    texts = corpus()
    queries = [texts[i] for i in REVIEWED]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    pairs = list(zip(REVIEWED, queries, forms, strict=True))
    legacy = args.baseline
    require(len(pairs) == 222 and digest(pairs) == (PAIRS if legacy else LIST_PAIRS),
            "range statement or rendering drift")
    require(digest([x["ast"] for x in compare_typed(args.binary, path, queries)]) == (TREES if legacy else LIST_TREES),
            "range AST drift")
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries) == (forms, rows),
            "empty raw variables changed table function decisions")
    indexed = dict(zip(REVIEWED, rows, strict=True))
    require(len(RESOLVED) == 188 and len(INVALID) == 11, "changed action population")
    if not args.baseline:
        verify_changed([(i, indexed[i]) for i in RESOLVED])
        from check_table_source_lookup_cli import restore_sources
        before = [previous(i, row) for i, row in restore_sources(indexed.items(), 34)]
    else:
        before = rows
    require(digest(before) == PRIOR, ("prior range application obligations changed", digest(before)))
    # Only the reviewed application subset is sent to the server. Never
    # execute a SELECT, including strings passed to a dynamic SQL routine.
    selected = {i: (sql, form) for i, sql, form in pairs if i in RESOLVED}
    fresh = {}
    for i, (sql, form) in selected.items():
        fresh[i] = parse_state(db, sql)
        require(fresh[i] == parse_state(db, form) == "42883", (i, fresh[i]))
    setup(db)
    require(VARIANTS.keys() == SITES.keys(), "variant installation changed")
    variants = [i for group in SITES.values() for i in group]
    require(len(variants) == len(set(variants)) and set(variants) <= selected.keys(), "overlapping variants")
    observed, signatures = {}, set()
    groups = dict(SITES, common=[i for i in selected if i not in variants])
    for name, group in groups.items():
        with db.transaction(force_rollback=True):
            if name != "common":
                declare(db, VARIANTS[name])
            functions = catalog(db)
            for i in group:
                sql, form = selected[i]
                actual = analyze(db, sql, functions)
                require(actual == analyze(db, form, functions), (i, sql, actual))
                if i in INVALID:
                    require(actual == decision(i)[1].split(".")[-1], (i, actual))
                else:
                    require(isinstance(actual, dict), (i, sql, actual))
                    signatures.update(signature(f["binding"], f["returnsSet"]) for f in actual["functions"])
                observed[i] = actual
                if not args.baseline:
                    compare(indexed[i], actual, functions)
    pin = digest([(i, fresh[i], observed[i]) for i in RESOLVED])
    require(pin == NATIVE and len(signatures) == SIGNATURES_COUNT,
            ("native range binding or output changed", pin, len(signatures)))
    return [dict(index=i, sql=sql, canonical=form, static=indexed[i], fresh=fresh.get(i), native=observed.get(i))
            for i, sql, form in pairs]


def controls(args, path, db):
    positives = [
        "SELECT * FROM public.getrngfunc3(27) WITH ORDINALITY AS u(value, seq)",
        "SELECT z.k FROM getrngfunc7(5) AS z(k text, v numeric(8,3))",
        "SELECT * FROM ROWS FROM (getrngfunc1(8),getrngfunc3(13)) WITH ORDINALITY AS t(v,s,n)",
        "SELECT * FROM (VALUES (3),(4)) AS u(v), LATERAL rngfunc_sql(v+2,9) AS f(x,y)",
        "SELECT * FROM mr_outparam_succeed2(nummultirange(numrange(1,4)))",
        "SELECT * FROM skeys('key=>123') AS t(label)",
        "SELECT * FROM pg_get_wal_record_info('A/d') WITH ORDINALITY",
        "SELECT * FROM pg_visibility_map('regular_table')",
        "SELECT * FROM pg_freespace('regular_table')",
        "SELECT * FROM pg_visibility_map('regular_table',0)",
    ]
    negatives = [
        ("SELECT * FROM array_to_set(ARRAY[7,8])", "42601"),
        ("SELECT * FROM polyf(4,ARRAY[3.2],1,2)", "42883"),
    ]
    outside = [
        ("SELECT * FROM getrngfunc1(1,2)", "42883"),
        ("SELECT * FROM getrngfunc5('x'::text)", "42883"),
        ("SELECT * FROM missing.getrngfunc2(1)", "3F000"),
        ("SELECT * FROM getrngfunc4(1) AS t(a,b,c,d)", "42P10"),
        ("SELECT * FROM getrngfunc1(3) AS t(x int)", "42601"),
        ("SELECT * FROM getrngfunc7(5) AS t(x int,x int)", "42701"),
        ("SELECT * FROM getrngfunc3(1) t WHERE missing=2", "42703"),
        ("SELECT * FROM skeys('bad')", "42601"),
        ("SELECT * FROM pg_get_wal_record_info('1/Z')", "22P02"),
        ("SELECT * FROM dup('unknown')", "42804"),
    ]
    queries = positives + [s for s, _ in negatives + outside]
    states = ["00000"] * len(positives) + [state for _, state in negatives + outside]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    functions = catalog(db)
    selected = []
    for j, (sql, form, row, state) in enumerate(zip(queries, forms, rows, states, strict=True)):
        actual = analyze(db, sql, functions)
        require(actual == analyze(db, form, functions)
                and (actual if isinstance(actual, str) else "00000") == state, (sql, state, actual))
        if j < len(positives) + len(negatives) and not args.baseline:
            require(row["profile"] == PROFILE, (sql, row))
            compare(row, actual, functions)
            selected.append((j, sql, form))
        else:
            require(row["profile"] != PROFILE, (sql, row))
    if selected:
        direct(args.binary, path, selected, rows[:len(selected)])
    with db.transaction(force_rollback=True):
        db.execute("DROP SEQUENCE regular_table")
        require(parse_state(db, positives[-1]) == "42P01", "missing regclass input remained viable")
    for schema in [dict(EMPTY, rawModeVariables=["v"]), dict(EMPTY, tableFunctions=[]),
                   dict(tables=[dict(name="unrelated", columns=[])])]:
        for row in paired(args.binary, path, schema, queries)[1]:
            require(row["profile"] != PROFILE, (schema, row))
    shadow = dict(name="getrngfunc3", schema="public", exposeUnqualified=True,
                  inputs=["integer"], result=dict(kind="scalar", type="boolean"))
    row, = paired(args.binary, path, dict(EMPTY, tableFunctions=[shadow]), positives[:1])[1]
    require(row["status"] == "valid" and row["outputColumns"][0]["type"] == "bool", row)
    return len(queries)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        cases = replay(args, path, db)
        checked = controls(args, path, db)
    require(h == sha256(args.binary.read_bytes()).hexdigest(), "parser changed during replay")
    counts = Counter(r["static"]["status"] for r in cases)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015, counts=counts, controls=checked,
                  pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE, records=cases)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"222 FROM statements, 188 native pairs, {SIGNATURES_COUNT} signatures, {checked} controls", dict(counts))


if __name__ == "__main__":
    main()
