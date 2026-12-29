#!/usr/bin/env python3
"""Replay conditional callable registrations on isolated PostgreSQL 16.15 catalogs.

Only the reviewed definitions and fixed SQL helpers are installed. Each
catalog and its successor roll back. No aggregate or operator is invoked.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import CALL_PROFILE, code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus
from check_stock_call_inputs_cli import ids

PROFILE = "sqlean-pg16-callable-actions-v0.1"
CASES = ids("2871-2979 4124-4136 4138-4152 4154-4159 4186-4192 26130-26152 26872-26882 26893-26896")
RETAINED = set(ids("""2879-2885 2947-2951 2960-2961 2965-2966 2979 4125 4128 4138 4142 4147 4149 4188
                     4191 26135 26137 26140 26142-26143 26145-26146 26149-26150 26893"""))
AMBIGUOUS = set(ids("2888-2889 2891 2904-2907 2912-2913 2917 2920-2921 2934-2935 2938-2941"))
ERRORS = {**dict.fromkeys(AMBIGUOUS | {4129, 4130, 4135, 4136, 26151}, "42P13"), 2952: "42601"}
RESOLVED = sorted(set(CASES) - RETAINED)
PAIRS = "413fe172975f734677bf158e0336f37585a9a7c5e5950b5ad897b5f09d8b9b07"
TREES = "19b4d9cdc6605474bd9867eb9dcbe648aba4e652e3e7f92840b406a2ccd60c9c"
PRIOR = "d4aa6334411392188a587e8e96202e9426fd52ab27452359b1b15bba2c0756f3"
NATIVE = "46771b1e3dc07f421b0bd19c3b67b5f93b7619beee0e1b1094ba296a7b9285c2"
SCHEMAS = {2871: "addr_nsp", 2964: "schema_two", 2977: "testns", 2978: "testns",
           4186: "schema_op1", 26882: "alter1"}
# Independent installation recipes, keyed by the sorted upstream corpus.
# The transition, final and combine recipes return argument one. Operator
# helpers return Boolean. Internal array names are PostgreSQL pg_type names.
HELPERS = {
    2877: "balkifnull int8 int4",
    2878: "balkifnull int8 int8",
    2953: "sum3 anyelement anyelement anyelement",
    2963: "rwagg_sfunc anyarray anyarray, rwagg_finalfunc anyarray",
    2964: "add int4 int4",
    4124: "priv_testfunc5b priv_testdomain1",
    4131: "fn_op5 int8 int8",
    4132: "fn_op6 int8 int8",
    4133: "fn_op4 int8 type_op4",
    4134: "fn_op3 type_op3 int8",
    4139: "pt_in_widget point widget",
    4140: "leak int4 int4",
    4141: "op_leak int4 int4",
    4144: "ad_eq arrdomain arrdomain",
    4145: "inline_eq foodomain foodomain",
    4146: "testpub_rf_func1 int4 int4",
    4150: "fn_op2 bool bool",
    4154: "leak2 int4 int4",
    4192: "sum4 int8 int8 int8 int8",
    26130: "aggfns_trans _aggtype int4 int4 text",
    26131: "aggf_trans _aggtype int4 int4 text",
    26132: "add_group anyarray anyelement int4",
    26133: "add_group _int2 int8 int4",
    26134: "add_group _int8 int8 int4",
    26136: "first_el_transfn anyarray anyelement, first_el anyarray",
    26138: "least_accum int8 int4",
    26139: "least_accum int8 int8",
    26141: "avg_transfn avg_state int4, avg_finalfn avg_state",
    26144: "sum_transfn int4 int4, halfsum_finalfn int4",
    26147: "avg_transfn avg_state int4, sum_finalfn avg_state",
    26148: "sum_transfn int4 int4",
    26152: "sum3 int8 int8 int8",
    26872: "int8alias1lt int8alias1 int8alias1",
    26873: "myintne myint myint",
    26874: "int8alias1eq int8 int8alias1",
    26875: "int8alias1eq int8alias1 int8alias1",
    26876: "int8alias1eq int8alias1 int8alias2",
    26877: "int8alias2eq int8alias2 int8alias2",
    26878: "myinteq myint myint",
    26879: "bogus_int8_text_eq int8 text",
    26880: "same ctype ctype",
    26882: "same ctype ctype",
}
STOCK = {"int8", "int4", "bool", "point", "text", "anyelement", "anyarray", "_int2", "_int4", "_int8"}


def changed():
    texts = corpus()
    return {texts[i]: (("invalid", "postgresql." + ERRORS[i]) if i in ERRORS else ("valid", None))
            for i in RESOLVED}


def recipe(i, sql):
    if not 2886 <= i <= 2945 or i in AMBIGUOUS:
        return HELPERS.get(i, "")
    # Cross product of nullary and unary inputs, fixed and polymorphic
    # array states, with or without a unary final. The input SQL is pinned.
    text = sql.lower()
    ty = "anyarray" if "anyarray" in text else "_int4"
    tail = " anyelement" if "anyelement" in text else " int4" if "basetype" in text else ""
    step = re.search(r"sfunc = (\w+)", text)[1]
    last = re.search(r"finalfunc = (\w+)", text)
    return f"{step} {ty}{tail}" + (f", {last[1]} {ty}" if last else "")


def install(db, i, sql):
    from psycopg.sql import Identifier, SQL
    ns = SCHEMAS.get(i, "public")
    if ns != "public":
        db.execute(SQL("CREATE SCHEMA {}").format(Identifier(ns)))
    routines = [item.split() for item in recipe(i, sql).split(", ") if item]
    types = sorted({t.removeprefix("_") for _, *args in routines for t in args if t not in STOCK})
    for t in types:
        db.execute(SQL("CREATE TYPE {} AS (n int)").format(Identifier(ns, t)))
    for name, *args in routines:
        types = [Identifier("pg_catalog" if t in STOCK else ns, t) for t in args]
        predicate = "OPERATOR" in sql.upper()
        result = Identifier("pg_catalog", "bool") if predicate else types[0]
        body = SQL("SELECT true" if predicate else "SELECT $1")
        db.execute(SQL("CREATE FUNCTION {}({}) RETURNS {} LANGUAGE SQL IMMUTABLE AS '{}'").format(
            Identifier(ns, name), SQL(",").join(types), result, body))


def read(db, keys, query):
    keys = keys.split()
    return [dict(zip(keys, row, strict=True)) for row in db.execute(query)]


FUNCTIONS = """
  SELECT p.oid,n.nspname,p.proname,p.proargtypes::oid[],p.prorettype,p.prokind,p.proretset,p.provolatile,
         pg_has_role(p.proowner,'USAGE'),has_function_privilege(p.oid,'EXECUTE'),p.oid < 12000,
         p.proisstrict,p.provariadic,p.pronargdefaults
    FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace """
TYPES = """
  SELECT t.oid,n.nspname,t.typname,t.typtype,pg_has_role(t.typowner,'USAGE'),has_type_privilege(t.oid,'USAGE'),
         t.typisdefined,t.oid < 12000,nullif(t.typarray,0),
         t.typsubscript='array_subscript_handler'::regproc AND t.typelem<>0,t.typlen,t.typbyval,t.typalign
    FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace """
FKEYS = "oid schema name args result kind setResult volatility owned executable pinned strict variadic defaults"
TKEYS = "oid schema name kind owned usage defined pinned arrayOid isArray length byValue alignment"


def inventory(db, stock=False):
    scope = "WHERE n.nspname='pg_catalog'" if stock else "WHERE n.oid>=16384 OR n.nspname='public'"
    fs = read(db, FKEYS, FUNCTIONS + scope + " ORDER BY p.oid")
    ts = read(db, TKEYS, TYPES + scope + " ORDER BY t.oid")
    return {"types": ts, "functions": fs}


def receipt(db):
    routines = read(db, FKEYS, FUNCTIONS + " WHERE p.prokind='a' AND p.oid>=16384 ORDER BY p.oid")
    for r in routines:
        require(not r.pop("strict") and not r.pop("variadic") and not r.pop("defaults"), r)
    aggs = read(db, "oid kind directCount protectedObject dependents", """
        SELECT aggfnoid::oid,aggkind,aggnumdirectargs,aggfnoid::oid<12000,
               EXISTS(SELECT FROM pg_depend WHERE refclassid='pg_proc'::regclass AND refobjid=aggfnoid)
          FROM pg_aggregate WHERE aggfnoid::oid>=16384 ORDER BY 1""")
    rows = read(db, "oid stateType trans finalFn combine space initial finalExtra finalModify parallel variadic argumentNames", """
        SELECT a.aggfnoid::oid,a.aggtranstype,a.aggtransfn::oid,a.aggfinalfn::oid,a.aggcombinefn::oid,a.aggtransspace,
               a.agginitval,a.aggfinalextra,a.aggfinalmodify,p.proparallel,p.provariadic,
               ARRAY(SELECT nullif(p.proargnames[j],'') FROM generate_series(1,p.pronargs) j)
          FROM pg_aggregate a JOIN pg_proc p ON a.aggfnoid=p.oid WHERE p.oid>=16384 ORDER BY 1""")
    ops = read(db, "oid schema name left right result implementation commutator negator restriction joinEstimator "
               "canHash canMerge owned protectedObject dependents", """
        SELECT o.oid,n.nspname,o.oprname,o.oprleft,o.oprright,o.oprresult,o.oprcode::oid,o.oprcom,o.oprnegate,
               o.oprrest::oid,o.oprjoin::oid,o.oprcanhash,o.oprcanmerge,pg_has_role(o.oprowner,'USAGE'),o.oid<12000,
               EXISTS(SELECT FROM pg_depend WHERE refclassid='pg_operator'::regclass AND refobjid=o.oid)
          FROM pg_operator o JOIN pg_namespace n ON n.oid=o.oprnamespace WHERE o.oid>=16384 ORDER BY 1""")
    deps = read(db, "catalog oid referencedClass referencedOid", """
        SELECT classid::regclass::text,objid,refclassid::regclass::text,refobjid FROM pg_depend
         WHERE deptype='n' AND refclassid IN ('pg_proc'::regclass,'pg_type'::regclass)
           AND ((classid='pg_operator'::regclass AND objid>=16384) OR
                (classid='pg_proc'::regclass AND objid IN (SELECT oid FROM pg_proc WHERE prokind='a' AND oid>=16384)))""")
    return dict(operators=ops, aggregates=aggs, routines=routines, aggregateRows=rows, dependencies=deps)


def normalize(inputs, effect):
    """Replace allocated OIDs by typed identities and output allocation slots."""
    ids = {r["oid"]: f"{k}:{r['schema']}.{r['name']}" for k, rows in inputs.items()
           for r in rows if not r["pinned"]}
    if effect:
        ids.update({r["oid"]: 16384 + j for j, r in enumerate(effect["operators"] + effect["routines"])})
    keys = set("oid result args arrayOid stateType trans finalFn combine left right implementation "
               "commutator negator restriction joinEstimator referencedOid".split())

    def field(key, value):
        if key not in keys:
            return value
        if isinstance(value, list):
            return [ids.get(x, x) for x in value]
        return ids.get(value, value)

    def rows(items):
        return [{key: field(key, v) for key, v in r.items()} for r in items]
    before = {name: sorted(rows(items), key=lambda r: (r["schema"], r["name"]))
              for name, items in inputs.items() if items}
    after = {name: rows(items) for name, items in effect.items()} if effect else None
    if after:
        after["dependencies"].sort(key=lambda r: (r["oid"], r["referencedClass"], str(r["referencedOid"])))
    return dict(bindings=before, effect=after)


def observe(db, sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            return "00000", receipt(db)
    except psycopg.Error as error:
        return error.sqlstate, None


def native(db, i, sql, form):
    with db.transaction(force_rollback=True):
        fresh = observe(db, sql)[0]
        require(observe(db, form)[0] == fresh, (i, "fresh mismatch"))
        install(db, i, sql)
        inputs = inventory(db)
        code, effect = observe(db, sql)
        twin, other = observe(db, form)
        require(code == twin == ERRORS.get(i, "00000"), (i, sql, code, twin))
        seen = normalize(inputs, effect)
        require(normalize(inputs, other) == seen, (i, "catalog mismatch"))
        return dict(fresh=fresh, code=code, **seen)


def compare(i, plan, seen, stock):
    state = plan["callableDefinitionState"]
    obj = state["objects"]
    catalog = obj["catalog"]
    require(state["schemas"] == ["pg_catalog", "public"] + ([SCHEMAS[i]] if i in SCHEMAS else [])
            and state["creationSchema"] == "public" and state["stockRoutineAcl"]
            and state["createSchemas"] == state["schemas"] and obj["ownedSchemas"] == state["schemas"]
            and not obj["operators"] and not obj["aggregates"] and not state["aggregateRows"]
            and catalog["superuser"] and catalog["searchPath"] == ["pg_catalog", "public"]
            and catalog["usableSchemas"] == state["schemas"] and state["freshOids"] == [16384, 16385, 16386],
            (i, "invalid preconditions"))
    inputs = {"functions": [], "types": []}
    for key in inputs:
        for source in catalog[key]:
            row = dict(source)
            if key == "functions":
                row.update(strict=row["oid"] in state["strictFunctions"], defaults=0,
                           variadic=dict(state["variadicFunctions"]).get(row["oid"], 0))
            if row["pinned"]:
                require(row == stock[key].get(row["oid"]), (i, row, stock[key].get(row["oid"])))
            else:
                inputs[key].append(row)
    actual = normalize(inputs, plan["effect"])
    require(actual["bindings"] == seen["bindings"], (i, actual["bindings"], seen["bindings"]))
    require(actual["effect"] == seen["effect"], (i, actual["effect"], seen["effect"]))


def inspect(i, row, issue=None):
    plan = row["staticContract"]
    require(row["profile"] == PROFILE and row["assurance"] == "declarative"
            and plan["status"] == row["status"] and plan["kind"] == "callable-registration"
            and plan["resolution"] == "conditional" and plan["conditions"] == row["externalConditions"]
            and len(plan["conditions"]) == 3 and "outputCallableDefinitionState" not in row, (i, row))
    if issue is not None:
        require(row["status"] == "invalid" and code(row) == "postgresql." + issue
                and row["evidence"] == "none" and plan["effect"] is None, (i, row))
    else:
        require(row["status"] == "valid" and code(row) is None and row["evidence"] == "declarative-derivation"
                and not row.get("catalogUnchanged", False) and row["outputColumns"] == row["outputCollations"] == []
                and bool(plan["effect"]["operators"]) != bool(plan["effect"]["routines"]), (i, row))
    return plan


def concrete(binary, path, entries):
    """Require the same decisions from ordinary fully supplied snapshots."""
    for start in range(0, len(entries), 24):
        batch = entries[start:start+24]
        env = dict(statementContexts=[dict(EMPTY, callableDefinitionState=p["callableDefinitionState"])
                                      for _, _, _, p in batch])
        left, right = [typed(binary, path, [x[j] for x in batch], env) for j in (1, 2)]
        for (i, _, form, plan), a, b in zip(batch, left, right, strict=True):
            doc = a["static"]
            require(doc["profile"] == CALL_PROFILE and "staticContract" not in doc and doc == b["static"]
                    and a["canonical"] == b["canonical"] == form and a["ast"] == b["ast"]
                    and doc["status"] == plan["status"], (i, doc))
            if i in ERRORS:
                require(code(doc) == "postgresql." + ERRORS[i], (i, doc))
                continue
            after = doc["outputCallableDefinitionState"]
            catalog = after["objects"]["catalog"]
            expected = dict(operators=after["objects"]["operators"], aggregates=after["objects"]["aggregates"],
                            routines=[r for r in catalog["functions"] if r["kind"] == "a"],
                            aggregateRows=after["aggregateRows"], dependencies=doc["changedCallableDependencies"])
            require(plan["effect"] == expected, (i, expected, plan["effect"]))


def controls(args, path, db):
    texts = ["CREATE AGGREGATE fresh_step(int) (STYPE=int, SFUNC=fresh_helper)",
             "CREATE OPERATOR public.~#~ (LEFTARG=int, RIGHTARG=int, FUNCTION=int4eq, HASHES)"]
    forms, reports = paired(args.binary, path, EMPTY, texts)
    for env in [dict(tables=[dict(name="other", columns=[])]), dict(EMPTY, rawModeVariables=["x"]),
                dict(EMPTY, schemaState={})]:
        for row in paired(args.binary, path, env, texts)[1]:
            require(code(row) == "callable_definition.coverage" and row["profile"] == CALL_PROFILE, row)
    with db.transaction(force_rollback=True):
        require(all(observe(db, q)[0] == "42883" for q in (texts[0], forms[0])), texts)
        db.execute("CREATE FUNCTION fresh_helper(int,int) RETURNS bool IMMUTABLE LANGUAGE SQL AS 'SELECT true'")
        require(all(observe(db, q)[0] == "42804" for q in (texts[0], forms[0])), texts)
        db.execute(texts[1])
        require(all(observe(db, q)[0] == "42723" for q in (texts[1], forms[1])), texts)
    if args.baseline:
        require(all(code(r) == "callable_definition.coverage" for r in reports), reports)
        return
    step, op = [inspect(-1, r) for r in reports]
    altered = deepcopy(step["callableDefinitionState"])
    catalog = altered["objects"]["catalog"]
    boolean = next(t for t in op["callableDefinitionState"]["objects"]["catalog"]["types"] if t["oid"] == 16)
    catalog["types"].append(boolean)
    catalog["closedTypes"].append("bool")
    catalog["functions"][0]["result"] = 16
    wrong = paired(args.binary, path, dict(EMPTY, callableDefinitionState=altered), texts[:1])[1][0]
    require(code(wrong) == "postgresql.42804", wrong)
    env = dict(EMPTY, callableDefinitionState=op["callableDefinitionState"])
    occupied = paired(args.binary, path, env, texts[1:])[1][0]["outputCallableDefinitionState"]
    duplicate = paired(args.binary, path, dict(EMPTY, callableDefinitionState=occupied), texts[1:])[1][0]
    require(code(duplicate) == "postgresql.42723", duplicate)


def replay(args, path, db):
    texts = corpus()
    sql = [texts[i] for i in CASES]
    forms, rows = paired(args.binary, path, EMPTY, sql)
    pairs = list(zip(CASES, sql, forms, strict=True))
    require(len(pairs) == 188 and len(RESOLVED) == 153 and digest(pairs) == PAIRS, "unreviewed callable pair")
    trees = [r["ast"] for r in typed(args.binary, path, sql, EMPTY)]
    require(digest(trees) == TREES, "callable AST drift")
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), sql) == (forms, rows), "raw-variable drift")
    prior = dict(assurance="declarative", diagnostic={"code": "callable_definition.coverage",
                 "message": "Supply callableDefinitionState"}, evidence="none", profile=CALL_PROFILE,
                 status="unsupported")
    require(digest([prior] * 188) == PRIOR, "callable prior pin")
    stock = {k: {r["oid"]: r for r in items} for k, items in inventory(db, True).items()}
    records, observations, entries = [], [], []
    for (i, q, form), row, tree in zip(pairs, rows, trees, strict=True):
        if args.baseline:
            require(row == prior, (i, row))
        seen = None
        if i in RETAINED and not args.baseline:
            from check_standalone_definitions_cli import observe as standalone, inspect as verify, previous
            require(previous(row) == prior, (i, row))
            seen = standalone(db, tree, q)
            require(standalone(db, tree, form) == seen, (i, "standalone callable drift"))
            verify(row, seen)
        if i in RESOLVED:
            seen = native(db, i, q, form)
            observations.append((i, seen))
            if not args.baseline:
                plan = inspect(i, row, ERRORS.get(i))
                compare(i, plan, seen, stock)
                entries.append((i, q, form, plan))
        records.append(dict(index=i, sql=q, canonical=form, static=row, native=seen))
    require(digest(observations) == NATIVE, ("native catalog drift", digest(observations)))
    concrete(args.binary, path, entries)
    controls(args, path, db)
    path.write_text(json.dumps(EMPTY))
    direct(args.binary, path, pairs, rows)
    return records


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        records = replay(args, Path(root) / "schema.json", db)
    require(h == sha256(args.binary.read_bytes()).hexdigest(), "binary changed during replay")
    counts = Counter(r["static"]["status"] for r in records)
    report = dict(parserSha256=h, baseline=args.baseline, postgres=160015, counts=counts,
                  pairSha256=PAIRS, treeSha256=TREES, nativeSha256=NATIVE, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("188 callable pairs including 153 application catalog comparisons", dict(counts))


if __name__ == "__main__":
    main()
