#!/usr/bin/env python3
"""Check aggregate and operator creation in a private stock PostgreSQL 16.15 database."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import ROOT, EXE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

SPEC = ROOT / "SQLean/InitialCatalog/Callable.lean"
TYPES = """int2 int4 int8 float4 float8 numeric text bool point path polygon box oid any anyarray anyelement
           anycompatible anycompatiblearray internal record cstring bytea""".split()
SUPPORT = """int4um int4ne eqsel eqjoinsel int4eq int4lt int4gt int4pl int4mi int8eq int8ne int8lt int8gt int8xor poly_contain_pt path_inter
             factorial int2_sum int4_sum int4_avg_accum int8_avg int8inc int8inc_any ordered_set_transition
             ordered_set_transition_multi percentile_disc_final rank_final float8pl float8mi numeric_avg_accum
             numeric_avg numeric_add numeric_out array_larger numeric_avg_serialize numeric_avg_deserialize
             numeric_avg_combine array_append int2um int4larger""".split()


def stock(conn):
    """Render every overload of each supported function and its type inventory."""
    types = conn.execute("""
        SELECT oid::int,typname,typtype,typarray::int,
               typsubscript='array_subscript_handler'::regproc AND typelem<>0,typlen,typbyval,typalign
        FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace AND typisdefined
          AND (typname=ANY(%s) OR oid IN (SELECT typarray FROM pg_type WHERE typname=ANY(%s)))
        ORDER BY oid
    """, (TYPES, TYPES)).fetchall()
    functions = conn.execute("""
        SELECT oid::int,proname,proargtypes::oid[],prorettype::int,provolatile,proisstrict,provariadic::int,
               prokind,proretset
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s) ORDER BY oid
    """, (SUPPORT,)).fetchall()
    require({f[1] for f in functions} == set(SUPPORT) and all(f[-2:] == ('f', False) for f in functions),
            "changed ordinary support functions")
    operators = conn.execute("""
        SELECT DISTINCT oprname::text COLLATE "C" FROM pg_operator
        WHERE oprnamespace='pg_catalog'::regnamespace ORDER BY 1
    """).fetchall()
    j = json.dumps
    def array(entries):
        return "[\n    " + ",\n    ".join(entries) + "]"
    ty = array(f'⟨{oid},"pg_catalog","{n}","{k}",true,true,true,true,{("some "+str(a)) if a else "none"},'
               f'{j(arr)},{size},{j(value)},"{align}"⟩' for oid, n, k, a, arr, size, value, align in types)
    fn = array(f'⟨{oid},"pg_catalog","{n}",{j(args)},{result},"f",false,"{volatile}",true,true,true⟩'
               for oid, n, args, result, volatile, *_ in functions)
    strict = j([r[0] for r in functions if r[5]])
    variadic = "[" + ", ".join(f"({r[0]},{r[6]})" for r in functions if r[6]) + "]"
    ops = ",\n    ".join(", ".join(j(r[0]) for r in operators[i:i+12]) for i in range(0, len(operators), 12))
    return f"""private def types : List Ty := {ty}

private def supports : List Proc := {fn}

private def strictFunctions : List Nat := {strict}

private def variadics : List (Nat × Nat) := {variadic}

private def operatorNames : List Name :=
  [{ops}]
"""


# A different fresh-catalog projection is required when the implementation
# actually exists. Verify every overload, including the mixed input types.
BOOLEAN_OPERANDS = {790: "money", 1114: "timestamp", 1184: "timestamptz",
                    3614: "tsvector", 3615: "tsquery"}
BOOLEAN_PAIRS = "1f3ce245756f960d036b18f17ce42c29c6f789e95a79569064eac6b788807851"


def boolean_operators(conn):
    rows = conn.execute("""
    WITH f AS (
        SELECT proname FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace
         AND pronargs=2 AND proargtypes[0] IN (790,1114,1184,3614,3615)
         AND proargtypes[1] IN (790,1114,1184,3614,3615) AND prorettype=16
    )
    SELECT oid,proname,proargtypes::oid[],prorettype,provolatile,prokind,proisstrict,
           proretset,provariadic,prosupport::oid,proowner=current_user::regrole,
           has_function_privilege(oid,'EXECUTE')
      FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname IN (SELECT proname FROM f)
      ORDER BY oid
    """).fetchall()
    require(len(rows) == 46 and all(
        len(args) == 2 and all(t in BOOLEAN_OPERANDS for t in args) and oid < 12000
        and flags[0] == 16 and flags[2:] == ["f", True, False, 0, 0, True, True]
        for oid, _, args, *flags in rows), "changed Boolean operator functions")
    entries = ",\n    ".join(
        f'⟨{oid},"pg_catalog","{name}",{json.dumps(args)},16,"f",false,"{vol}",true,true,true⟩'
        for oid, name, args, _, vol, *_ in rows)
    require(f"private def booleanOperators : List Proc := [\n    {entries}]" in SPEC.read_text(),
            "changed operator support inventory")
    declarations = [
        (f"CREATE OPERATOR |=> (PROCEDURE = {name}, LEFTARG = {BOOLEAN_OPERANDS[left]}, "
         f"RIGHTARG = {BOOLEAN_OPERANDS[right]}, COMMUTATOR = <=|)", "00000")
        for _, name, (left, right), *_ in rows]
    return declarations + [
        ("CREATE OPERATOR |=> (FUNCTION=pg_catalog.timestamp_eq, LEFTARG=timestamp, RIGHTARG=timestamp)", "00000"),
        ("CREATE OPERATOR |=> (FUNCTION=timestamp_eq, LEFTARG=timestamp, RIGHTARG=timestamptz)", "42883"),
        ("CREATE OPERATOR |=> (FUNCTION=public.timestamp_eq, LEFTARG=timestamp, RIGHTARG=timestamp)", "42883"),
        ("CREATE OPERATOR |=> (FUNCTION=ts_match_vq, LEFTARG=tsquery, RIGHTARG=tsvector)", "42883"),
        ("CREATE OPERATOR |=> (FUNCTION=ts_match_vq, LEFTARG=tsvector, RIGHTARG=not_a_type)", "42704"),
        ("CREATE OPERATOR |=> (FUNCTION=cash_eq, RIGHTARG=money)", "42883"),
    ]


def stored_definition(conn):
    """Read the native successor in symbolic allocation order, without consulting the parser."""
    ns = "CASE WHEN n.oid=pg_my_temp_schema() THEN 'pg_temp' ELSE n.nspname END"
    fresh = "(n.nspname='public' OR n.oid=pg_my_temp_schema())"
    rows = conn.execute(f"""
       SELECT jsonb_build_object('oid', p.oid::int, 'schema', {ns}, 'name', proname, 'args', ARRAY(SELECT v::int FROM unnest(proargtypes) v),
                'result', prorettype::int, 'kind', prokind, 'setResult', proretset, 'volatility', provolatile,
                'owned', proowner=current_user::regrole, 'executable', has_function_privilege(p.oid,'EXECUTE'),
                'pinned', p.oid<12000),
              jsonb_build_object('oid', p.oid::int, 'kind', aggkind, 'directCount', aggnumdirectargs,
                'protectedObject', p.oid<12000, 'dependents', EXISTS(SELECT FROM pg_depend d
                    WHERE d.refclassid='pg_proc'::regclass AND d.refobjid=p.oid)),
              jsonb_build_object('oid', p.oid::int, 'stateType', aggtranstype::int,
                'trans', aggtransfn::oid::int, 'finalFn', aggfinalfn::oid::int, 'combine', aggcombinefn::oid::int,
                'space', aggtransspace, 'initial', agginitval, 'variadic', provariadic::int,
                'finalExtra', aggfinalextra, 'finalModify', aggfinalmodify, 'parallel', proparallel,
                'argumentNames', ARRAY(SELECT nullif(proargnames[i],'') FROM generate_series(1,pronargs) i)),
              ARRAY[aggserialfn::oid::int,aggdeserialfn::oid::int,aggmtranstype::int,
                    aggmtransfn::oid::int,aggminvtransfn::oid::int]
       FROM pg_proc p JOIN pg_namespace n ON n.oid=pronamespace JOIN pg_aggregate a ON p.oid=aggfnoid
       WHERE {fresh} ORDER BY p.oid
    """).fetchall()
    stored = [x for x, in conn.execute(f"""
       SELECT jsonb_build_object('oid',o.oid::int,'schema',{ns},'name',oprname,
            'left',oprleft::int,'right',oprright::int,'result',oprresult::int,
            'implementation',oprcode::oid::int,'restriction',oprrest::oid::int,'joinEstimator',oprjoin::oid::int,
            'commutator',oprcom::int,'negator',oprnegate::int,'canHash',oprcanhash,'canMerge',oprcanmerge,
            'owned',oprowner=current_user::regrole,'protectedObject',o.oid<12000,
            'dependents',EXISTS(SELECT FROM pg_depend d WHERE d.refclassid='pg_operator'::regclass AND d.refobjid=o.oid))
       FROM pg_operator o JOIN pg_namespace n ON n.oid=oprnamespace WHERE {fresh} ORDER BY o.oid
    """).fetchall()]
    require(bool(rows) != bool(stored) and len(rows) <= 1, "expected exactly one callable definition")
    allocated = [p["oid"] for p, *_ in rows] + [op["oid"] for op in stored]
    require(all(oid >= 16384 for oid in allocated), "not newly allocated")
    slots = {oid: 16384+i for i, oid in enumerate(allocated)}
    support = [0] * 5
    for p, aggregate, item, support in rows:
        for entry in (p, aggregate, item):
            entry["oid"] = slots[entry["oid"]]
    for op in stored:
        for field in ("oid", "commutator", "negator"):
            if op[field]:
                op[field] = slots[op[field]]
    return dict(operators=stored, routines=[r[0] for r in rows], aggregates=[r[1] for r in rows],
                aggregateRows=[r[2] for r in rows], support=support if any(support) else [],
                freshOids=list(range(16384+len(allocated), 16387)))


def effect(contract):
    state = contract["outputCallableDefinitionState"]
    objects = state["objects"]
    return dict(operators=objects["operators"], aggregateRows=state["aggregateRows"],
                routines=[f for f in objects["catalog"]["functions"] if f["oid"] >= 16384],
                aggregates=objects["aggregates"], support=contract["aggregateSupportOids"],
                freshOids=state["freshOids"])


def observe(conn, contract):
    """Verify successor rows inside the same transaction, using symbolic allocation slots."""
    observed = stored_definition(conn)
    expected = effect(contract)
    require(observed == expected, (observed, expected))
    return {"operators": observed["operators"], "routines": [observed[k] for k in
            ("routines", "aggregates", "aggregateRows")], "support": observed["support"]}


CASES = [
    ("CREATE AGGREGATE sum_i(int) (sfunc=int4pl, stype=int4)", "00000"),
    ("CREATE AGGREGATE add_all(*) (sfunc=int8inc, stype=int8, initcond='0')", "00000"),
    ("CREATE AGGREGATE mean(int) (sfunc=int4_avg_accum, stype=int8[], finalfunc=int8_avg,"
     " initcond='{-3,4}')", "00000"),
    ("CREATE AGGREGATE cmp(anyarray) (sfunc=array_larger, stype=anyarray, initcond='{}')", "00000"),
    ("CREATE AGGREGATE cmp(int) (sfunc=missing, stype=anyarray, initcond='{}')", "42P13"),
    ("CREATE AGGREGATE cmp(anyelement) (sfunc=missing, stype=anyarray, initcond='{}')", "42883"),
    ("CREATE AGGREGATE cmp(variadic x anycompatiblearray) (sfunc=missing, stype=anycompatible)", "42883"),
    ("CREATE AGGREGATE missing.cmp(int) (sfunc=missing, stype=no_type)", "3F000"),
    ("CREATE AGGREGATE cmp(int) (sfunc=missing, stype=no_type)", "42704"),
    ("CREATE AGGREGATE cmp(int) (sfunc=missing, stype=int, parallel=bogus)", "42601"),
    ("CREATE AGGREGATE cmp(int) (sfunc=int4pl, stype=int, finalfunc=int2um)", "42883"),
    ("CREATE AGGREGATE mean(numeric) (sfunc=numeric_avg_accum, stype=internal,"
     " serialfunc=numeric_avg_serialize)", "42P13"),
    ("CREATE AGGREGATE mean(numeric) (sfunc=numeric_avg_accum, stype=internal,"
     " serialfunc=numeric_avg_serialize, deserialfunc=numeric_avg_serialize)", "42883"),
    ("CREATE AGGREGATE mean(numeric) (sfunc=numeric_avg_accum, stype=internal, finalfunc=numeric_avg,"
     " serialfunc=numeric_avg_serialize, deserialfunc=numeric_avg_deserialize)", "00000"),
    ("CREATE AGGREGATE rolling(float8) (sfunc=float8pl, stype=float8,"
     " mstype=float8, msfunc=float8pl, minvfunc=float8mi)", "00000"),
    ("CREATE AGGREGATE rolling(float8) (sfunc=float8pl, stype=float8,"
     " mstype=float8, msfunc=float8pl, minvfunc=missing)", "42883"),
    ("CREATE OPERATOR === (LEFTARG=int, RIGHTARG=int, FUNCTION=int4eq, COMMUTATOR = ===)", "00000"),
    ("CREATE OPERATOR @#@ (RIGHTARG=int8, FUNCTION=factorial)", "00000"),
    ("CREATE OPERATOR pg_temp.@#@ (RIGHTARG=int8, FUNCTION=factorial)", "00000"),
    ("CREATE OPERATOR @#@ (LEFTARG=int8, FUNCTION=factorial)", "42P13"),
    ("CREATE OPERATOR @#@ (RIGHTARG=absent, FUNCTION=missing)", "42704"),
    ("CREATE OPERATOR @#@ (RIGHTARG=int8, FUNCTION=missing)", "42883"),
    ("CREATE OPERATOR #=# (LEFTARG=int8, RIGHTARG=int8, PROCEDURE=int8ne, NEGATOR = #<>#)", "00000"),
]
CONTROL_HASH = "562ca505d95334991a4a122b4aab620166440a63d2c966598ed17f28d4e2062d"
# Previous boundaries now have paired positive and negative coverage
# in check_initial_operator_ddl_cli.py and check_initial_privilege_controls_cli.py.
BOUNDARIES = [
    'CREATE AGGREGATE cmp(*) (sfunc=sum, stype=int)',
    'CREATE OPERATOR pg_catalog.+ (RIGHTARG=int8, FUNCTION=factorial)',
    'CREATE OPERATOR ### (LEFTARG=int8, RIGHTARG=int8, PROCEDURE=int8eq, NEGATOR = <>)',
]


def typed(binary, sql, schema=None):
    args = [binary, "--postgres-typed"]
    if schema:
        args.extend(["--schema", schema])
    result = subprocess.run(args, text=True, input=sql, capture_output=True, timeout=25, check=True)
    item, = json.loads(result.stdout)["statements"]
    return item["static"], item["canonical"]


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as temp:
        schema = Path(temp) / "explicit.json"
        schema.write_text('{"tables":[]}')
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
            text = SPEC.read_text().split("-- BEGIN stock inventory\n")[1].split("-- END stock inventory")[0]
            require(stock(conn) == text, "stock type, overload or operator inventory changed")
            require(not conn.execute("""
                SELECT FROM pg_operator WHERE oprname='##' AND oprleft='path'::regtype AND oprright='path'::regtype
            """).fetchall(), "changed path operator")
            require(not conn.execute("""
                SELECT FROM pg_cast WHERE castcontext='i' AND (castsource,casttarget) IN ((23,21),(2281,23))
            """).fetchall(), "changed implicit support coercion")
            pairs = [(sql, typed(args.binary, sql)[1], code) for sql, code in CASES]
            require(hashlib.sha256(json.dumps(pairs).encode()).hexdigest() == CONTROL_HASH,
                    "unreviewed callable controls or canonical rendering")
            from check_initial_composite_operator_cli import verify_types
            verify_types(conn)
            booleans = [(sql, typed(args.binary, sql)[1], code) for sql, code in boolean_operators(conn)]
            require(hashlib.sha256(json.dumps(booleans).encode()).hexdigest() == BOOLEAN_PAIRS,
                    "unreviewed operator implementation controls or canonical rendering")
            from check_callable_actions_cli import inspect
            from check_standalone_definitions_cli import inspect as standalone
            # A separate conditional projection can require missing support
            # functions or types. The fresh database results stay exact.
            projected = {0, 1, 2, 3, 4, 5, 7, 8, 9, 16, 17, 19, 20, 21, 22}
            for i, (sql, rendered, expected) in enumerate(pairs + booleans):
                observations = []
                supplied = []
                for q in (sql, rendered):
                    result, _ = typed(args.binary, q)
                    compact = typed(args.binary, q, schema)[0]
                    supplied.append(compact)
                    if i not in projected:
                        standalone(compact, dict(state=expected, effect=effect(result) if expected == "00000" else None))
                    else:
                        issue = expected if expected in {"42P13", "42601"} else None
                        plan = inspect(i, compact, issue)
                        if expected == "00000":
                            after = result["outputCallableDefinitionState"]
                            require(plan["effect"]["operators"] == after["objects"]["operators"] and
                                    plan["effect"]["aggregateRows"] == after["aggregateRows"], q)
                        elif not issue:
                            cat = plan["callableDefinitionState"]["objects"]["catalog"]
                            require(any(p["name"] == "missing" and not p["pinned"] for p in cat["functions"]), q)
                    require(result["status"] == ("valid" if expected == "00000" else "invalid")
                            and result.get("diagnostic", {}).get("code", "postgresql.00000") == "postgresql."+expected,
                            (q, result.get("diagnostic")))
                    try:
                        with conn.transaction(force_rollback=True):
                            conn.execute(q, prepare=False)
                            require(expected == "00000", q)
                            observations.append(observe(conn, result))
                    except psycopg.Error as exc:
                        require(exc.sqlstate == expected != "00000", (q, exc))
                        observations.append(exc.sqlstate)
                require(observations[0] == observations[1], (sql, observations))
                require(supplied[0] == supplied[1], ("compact callable drift", sql))
            from check_initial_privilege_controls_cli import check_promoted
            for sql in BOUNDARIES:
                check_promoted(args.binary, sql)
    print(f"Matched {len(CASES)} paired callable definitions, {len(booleans)} Boolean operator pairs "
          f"and {len(BOUNDARIES)} catalog boundaries")


if __name__ == "__main__":
    main()
