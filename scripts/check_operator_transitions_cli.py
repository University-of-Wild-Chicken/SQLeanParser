#!/usr/bin/env python3
"""Replay operator and aggregate changes on private PostgreSQL 16.15 catalogs."""
from check_postgresql_grammar_cli import require
from check_domain_production_pairs_cli import typed
from transition_replay import changed_inputs, execute, replay

INDICES = [
    437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 8680, 8681, 8682, 8683, 8684, 8685,
    8686, 8687, 8688, 8689, 8690, 8691, 9060, 9061, 9062, 9064, 9065, 9066, 9067, 9068, 9069, 9070, 9071,
    9072, 9073, 9100, 9101, 9102, 9103, 9104, 9105, 29169, 29170, 29171, 29173, 29466, 29468, 29471, 29472,
    29481, 29482, 29483
]

GENERATED = [
    121, 375, 3768, 3769, 3770, 3771, 3772, 3773, 3774, 3775, 3776, 3777, 3778, 3779, 3781, 3782, 4092,
    4093, 4095, 4096, 4108, 4109, 4110, 4111, 4112, 4113, 4114, 4115, 4116, 4117, 4118, 4119, 4120, 4121,
    4122, 4123, 4124
]
ERRORS = {'3F000': [8691],
 '42601': [437, 438, 439, 443, 444],
 '42704': [8687, 9060, 29171, 29466, 29468],
 '42883': [442, 448, 449, 29170]}
PINS = (
    "79302d2a4480c3073eeae10da1fccd11d400b6b9bf4b0fd7e4f654a794d56cc7",
    "a243c6189c4d4626dc1588ea34eed5c2bd9b3544916a98d5dca567d19a454a2c",
    "52f45d4309af6c81f64af0216a14cec143d6c40f8866b05a1f97e450c45ed8ac",
    "055a995d9b281806b8e6bd958736f8356616355f16aeb740469937287a665bec",
)


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    reason = dict(code="operator_object.catalog",
                  message="Supply complete names, type and routine signatures, privileges and dependencies")
    prior = dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                 status="unsupported")
    if "staticContract" in row:
        prior["staticContract"] = row["staticContract"]
    return dict(sorted(prior.items()))


def type_name(obj):
    if not obj:
        return None
    if "name" not in obj:
        obj = obj["named"]["type"]["base"]
    n = obj["name"]
    if isinstance(n, dict):
        n = n["named"]["identifier"]
    return {"int": "int4", "bigInt": "int8"}.get(n, n)


# Only used after the exact paired SQL and AST digests have been checked.
def create_aggregate(db, name, args):
    function = "int4inc"
    state = "int"
    if args == ["int4"]:
        function = "int4pl"
    elif args == ["any"]:
        function, args, state = "int8inc_any", ['"any"'], "bigint"
    elif args:
        require(args in (["numeric"], ["anyarray"]), args)
        if args == ["anyarray"]:
            args = ["VARIADIC anyarray"]
        function = "transition_inc"
        db.execute(f"CREATE FUNCTION {function}(int,{args[0]}) RETURNS int LANGUAGE sql AS 'SELECT 1'")
    signature = ",".join(args) or "*"
    db.execute(f"CREATE AGGREGATE public.{name}({signature}) "
               f"(sfunc={function},stype={state},initcond='0')")


def create_operator(db, name, left, right):
    implementation = {
        (None, "int4"): "int4abs", ("int4", "int4"): "int4eq", ("int4", "int8"): "int48eq",
        ("int8", "int8"): "int8eq", ("point", "polygon"): "pt_contained_poly",
        ("record", "record"): "record_eq", ("bool", "bool"): "booleq",
    }[left, right]
    attrs = f"leftarg={left}," if left else ""
    if left == "bool":
        attrs += "restrict=eqsel,join=eqjoinsel,"
    db.execute(f"CREATE OPERATOR public.{name} ({attrs}rightarg={right},function=pg_catalog.{implementation})")


def seed(db, ast, fresh):
    variant, = ast["operatorObject"]["command"].items()
    kind, spec = variant
    if fresh != "42883" or kind == "dropOperatorDefinitions":
        return
    if kind.startswith("drop"):
        if spec["guarded"] or len(spec["targets"]) != 1:
            return
        target, = spec["targets"]
    else:
        target = spec.get("command", spec)["target"]
    name = target["path"][-1] if "path" in target else target["ref"]["name"]
    if "direct" in target:
        args = [type_name(t.get("type", t)) for t in target["direct"]]
        if target["ordered"] is None and args in ([], ["numeric"], ["anyarray"], ["int4"]):
            create_aggregate(db, name, args)
    else:
        if any(isinstance((arg or {}).get("name"), dict) and "declaredArray" in arg["name"]
               for arg in (target["left"], target["right"])):
            return
        create_operator(db, name, type_name(target["left"]), type_name(target["right"]))


def snapshot(db):
    ops = []
    for name, left, right, result, fn, comm, neg, rst, join, hashes, merges, owned in db.execute("""
        SELECT oprname,oprleft,oprright,oprresult,oprcode::oid,oprcom,oprnegate,oprrest::oid,
          oprjoin::oid,oprcanhash,oprcanmerge,oprowner=current_user::regrole
        FROM pg_operator WHERE oprnamespace='public'::regnamespace
    """):
        ops.append(dict(name=name, schema="public", oid=16384, left=left, right=right, result=result,
                        implementation=fn, commutator=comm, negator=neg, restriction=rst, joinEstimator=join,
                        canHash=hashes, canMerge=merges, owned=owned, protectedObject=False, dependents=False))
    procs, aggs = [], []
    for name, args, result, kind, returns, vol, owned, access, ak, count in db.execute("""
        SELECT proname,proargtypes::text,prorettype,prokind,proretset,provolatile,proowner=current_user::regrole,
          has_function_privilege(p.oid,'EXECUTE'),aggkind,aggnumdirectargs
        FROM pg_proc p LEFT JOIN pg_aggregate ON p.oid=aggfnoid
        WHERE pronamespace='public'::regnamespace AND prokind='a'
    """):
        procs.append(dict(name=name, schema="public", oid=16384, args=list(map(int, args.split())),
                          result=result, kind=kind, setResult=returns, volatility=vol,
                          owned=owned, executable=access, pinned=False))
        aggs.append(dict(oid=16384, kind=ak, directCount=count, protectedObject=False, dependents=False))
    return dict(operators=ops, procedures=procs, aggregates=aggs)


def observe(db, ast, query):
    with db.transaction(force_rollback=True):
        fresh = execute(db, query)
    with db.transaction(force_rollback=True):
        seed(db, ast, fresh)
        before = snapshot(db)
        state = execute(db, query)
        return dict(fresh=fresh, state=state, before=before, after=snapshot(db))


def inspect(row, native):
    c = row["operatorTransition"]
    require((c["sqlstate"] or "00000") == native["state"] and
            c["fresh"] == (not any(native["before"].values())), (c, native))
    for k in ("before", "after"):
        require(c[k] == native[k], (k, c[k], native[k]))


def controls(args, db, path):
    q = "DROP OPERATOR public.=== (int, int)"
    with db.transaction(force_rollback=True):
        require(execute(db, q) == "42883", q)
        create_operator(db, "===", "int4", "int4")
        db.execute("CREATE VIEW uses_op AS SELECT 1 OPERATOR(public.===) 1 AS n")
        require(execute(db, q) == "2BP01" and execute(db, q + " CASCADE") == "00000", q)
    for schema in [dict(tables=[], other=True), dict(tables=[], operatorObjectState=None)]:
        doc, = typed(args.binary, path, [q], schema)
        require("operatorTransition" not in doc["static"], doc)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
