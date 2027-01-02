#!/usr/bin/env python3
"""Replay 91 routine decisions against PostgreSQL 16.15 in isolated transactions.

CALL uses Parse and Describe only. The reviewed SQL bodies are installed with
check_function_bodies enabled. Neither the procedures nor the DROP fixtures
are invoked. Only the SQL pair and AST digests below authorize DDL replay.
"""
from check_initial_call_arguments_cli import describe
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, paired, replay

INDICES = [
    *range(2444, 2484), 4409, 4411, 8830, 8831, 8832, 8840, 8841, 8844, 8851,
    8854, 8857, 8858, 8901, 8910, 8913, 8940, 8943, 8944, 8945, 8946, 8965,
    9162, 26031, *range(29235, 29240), *range(29241, 29248), 29261, 29276,
    29277, 29293, 29294, 29319, 29330, 29344, 29349, *range(29354, 29358),
    29387, 29402, 29403,
]
ERRORS = {"42883": [2444, 2474], "42809": [2477, 2478, 2483], "0A000": [4411]}
PINS = (
    "6b844df611717e76f67a7e02a2a8b2e83bcdacecaa83c3d618cdb080d078c379",
    "14fd27afe321956e0cdf81eea42576889629f8b1633be4df436e62426ce811db",
    "6b4639d33a712a31a9a0c5f74ac2808dfb4a68942037a91e4f0b4aec581013ce",
    "74e0273485849f8bfe3653878da07beff6e46feb959ca88131580194df994f6b",
)

# One independent fixture per spelling. Names, argument modes, defaults and
# result types are read back from the server before comparing to Lean.
SIGNATURES = {
    "sum_one": "i int", "sum_two": "i int, j int", "priv_testproc1": "int",
    "p1": "", "proc_with_utility_stmt": "", "ptest1": "x text", "ptest1s": "x text",
    "ptest2": "", "ptest3": "y text", "ptest4a": "INOUT a int, INOUT b int",
    "ptest4c": "INOUT comp int8_tbl", "ptest5": "a int, b text, c int DEFAULT 100",
    "ptest6": "a int, b anyelement", "ptest6a": "INOUT a anyelement, OUT b anyelement",
    "ptest6b": "a anyelement, OUT b anyelement, OUT c anyarray",
    "ptest6c": "INOUT a anyelement, INOUT b anyelement", "ptest7": "a text, b text",
    "ptest8": "x text", "ptest9": "OUT a int", "ptest10": "OUT a int, IN b int, IN c int",
    "ptest11": "OUT a int, VARIADIC b int[]",
}
APP = {"rainbow": 16384, "myvarchar": 16385, "base_type": 16386,
       "p2": 16387, "hstore": 16388, "_hstore": 16389}
CALL_TYPES = {23: "int4", 25: "text", 1007: "int4[]", 1700: "numeric",
              1231: "numeric[]", 2283: "anyelement", 2277: "anyarray"}


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    message = ("SQL CALL requires a routine registry" if row["staticContract"]["kind"] == "procedure-inputs"
               else "Supply routineRegistry with a search path and schema-qualified definitions")
    return dict(assurance="declarative", diagnostic=dict(code="call_environment", message=message),
                evidence="none", profile=row["profile"], staticContract=row["staticContract"], status="unsupported")


def install(db, name):
    types = CALL_TYPES.copy()
    if name == "ptest4c":
        db.execute("CREATE TYPE public.int8_tbl AS (q1 bigint, q2 bigint)")
        types[db.execute("SELECT 'public.int8_tbl'::regtype::oid").fetchone()[0]] = "public.int8_tbl"
    if name in SIGNATURES:
        db.execute(f"CREATE PROCEDURE public.{name}({SIGNATURES[name]}) LANGUAGE plpgsql AS 'BEGIN NULL; END'")
    rows = db.execute("""
        SELECT n.nspname, p.prokind, p.proargnames, p.proargmodes,
               coalesce(p.proallargtypes, p.proargtypes::oid[]), p.pronargdefaults,
               pg_get_expr(p.proargdefaults, 0)
          FROM pg_proc p JOIN pg_namespace n ON p.pronamespace = n.oid
         WHERE p.proname = %s AND pg_function_is_visible(p.oid)
           AND (p.proname <> 'sum' OR p.oid = 'pg_catalog.sum(integer)'::regprocedure)
    """, (name,)).fetchall()
    if name == "nonexistent":
        require(not rows, rows)
        return types, None
    (schema, kind, names, modes, oids, count, expression), = rows
    names = names or [""] * len(oids)
    modes = modes or ["i"] * len(oids)
    parameters = [dict(name=n, mode=m, type=types[t]) for n, m, t in zip(names, modes, oids, strict=True)]
    require(count in (0, 1), count)
    defaults = [[len(oids) - 1, int(expression)]] if count else []
    return types, dict(name=name, schema=schema, kind=kind, parameters=parameters, defaultIntegers=defaults)


def call(db, cmd, sql):
    types, signature = install(db, cmd["name"])
    args = signature["parameters"] if signature else []
    names = [a["name"] for a in args]
    named = {i: a[0] for i, a in cmd["namedArguments"]}
    positions = [names.index(named[i]) if i in named else min(i, len(args) - 1)
                 for i in range(len(cmd["arguments"]))]
    state = describe(db, sql)
    columns = []
    if state == "00000":
        desc = db.pgconn.describe_prepared(b"")
        aliases = {"int4": "int32", "int4[]": "integer[]"}
        for i in range(desc.nfields):
            typ = types[desc.ftype(i)]
            require(desc.fmod(i) == -1, (cmd, desc.fmod(i)))
            columns.append(dict(name=desc.fname(i).decode(), type=aliases.get(typ, typ), nullable=True))
    return dict(state=state, signature=signature, positions=positions, output=columns)


def body(db, definition, sql):
    require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body checks disabled")
    calls = [r["procedureCall"]["cmd"] for r in definition["body"]["quotedCommands"]["commands"]]
    args = definition["arguments"]
    names = [a["name"] for a in args]
    slots = [[names.index(x["name"]) + 1 if "name" in x else x["parameter"]["numbered"]["index"]
              for x in cmd["arguments"]] for cmd in calls]
    outputs = [i for i, a in enumerate(args, 1) if a["mode"] == "inout"]
    callee, = {c["name"] for c in calls}
    _, signature = install(db, callee)
    state = execute(db, sql)
    installed, = db.execute("""SELECT count(*) FROM pg_proc WHERE pronamespace='public'::regnamespace
                              AND prokind='p' AND proname=%s""", (definition["name"],)).fetchone()
    require(installed == int(state == "00000"), (sql, installed))
    return dict(state=state, signature=signature, inputSlots=slots, inoutPositions=outputs)


def type_name(t):
    if isinstance(t, str):
        return t
    if "array" in t:
        return type_name(t["array"]["element"]) + "[]"
    return t["named"]["identifier"]


def drop(db, cmd, sql):
    schema = cmd["schema"] or "public"
    inputs = [type_name(t["name"]) for t in cmd["types"]]
    if cmd["ifExists"]:
        require(db.execute("SELECT to_regnamespace('no_such_schema'), to_regtype('no_such_type')").fetchone()
                == (None, None), cmd)
        return dict(state=execute(db, sql), schema=schema, name=cmd["name"], kind="f",
                    types=inputs, inputOids=[], targets=[None], removed=[], dependencies=[])
    if schema == "testns":
        db.execute("CREATE SCHEMA testns")
    for typ in sorted(set(inputs)):
        if typ in ("hstore", "hstore[]"):
            db.execute("CREATE EXTENSION hstore")
        elif typ in APP:
            db.execute(f"CREATE DOMAIN {typ} AS int4")
    target = f"{schema}.{cmd['name']}({','.join(inputs)})"
    if cmd["kind"] == "procedure":
        db.execute(f"CREATE PROCEDURE {target} LANGUAGE SQL AS 'SELECT 1'")
    else:
        # Pseudotype signatures need internal-language declarations. They
        # exist solely as DROP identities, and are never called.
        impl = "RETURNS int LANGUAGE SQL AS 'SELECT 1'"
        if "internal" in inputs:
            impl = "RETURNS double precision LANGUAGE internal AS 'contsel'"
        if "cstring" in inputs:
            impl = "RETURNS int LANGUAGE internal AS 'int4in'"
        if "record" in inputs:
            impl = "RETURNS bool LANGUAGE internal AS 'record_eq'"
        db.execute(f"CREATE FUNCTION {target} {impl}")
    oid, kind, ns, owner, types = db.execute("""
        SELECT oid, prokind, pronamespace, proowner=current_user::regrole, proargtypes::oid[]
          FROM pg_proc WHERE oid=%s::regprocedure""", (target,)).fetchone()
    require(oid >= 16384 and owner, target)
    names, symbolic = [], []
    translation = {("pg_namespace", ns): 2200 if schema == "public" else 24576}
    for t in types:
        n, namespace = db.execute("SELECT typname,typnamespace::regnamespace::text FROM pg_type WHERE oid=%s",
                                  (t,)).fetchone()
        require(namespace == ("public" if n in APP else "pg_catalog"), (n, namespace))
        names.append(n)
        symbolic.append(APP.get(n, t))
        if n in APP:
            translation["pg_type", t] = APP[n]
    root = dict(catalog="pg_proc", oid=32768, subId=0)
    dependencies = []
    for cat, ref, edge in db.execute("""
        SELECT refclassid::regclass::text, refobjid, deptype FROM pg_depend
        WHERE classid='pg_proc'::regclass AND objid=%s ORDER BY 1,2""", (oid,)):
        dep = dict(catalog=cat, oid=translation[cat, ref], subId=0)
        dependencies.append(dict(dependent=root, referenced=dep, kind=edge))
    require(not db.execute("SELECT 1 FROM pg_depend WHERE refclassid='pg_proc'::regclass AND refobjid=%s",
                           (oid,)).fetchone(), target)
    state = execute(db, sql)
    require(not db.execute("SELECT 1 FROM pg_proc WHERE oid=%s", (oid,)).fetchone(), (target, state))
    require(not db.execute("SELECT 1 FROM pg_depend WHERE classid='pg_proc'::regclass AND objid=%s",
                           (oid,)).fetchone(), (target, state))
    return dict(state=state, schema=schema, name=cmd["name"], kind=kind, types=names,
                inputOids=symbolic, targets=[32768], removed=[root], dependencies=dependencies)


def observe(db, ast, sql):
    with db.transaction(force_rollback=True):
        if "procedureCall" in ast:
            return call(db, ast["procedureCall"]["command"], sql)
        if "routine" in ast:
            return body(db, ast["routine"]["definition"], sql)
        return drop(db, ast["dropRoutine"]["command"], sql)


def operand_type(expr):
    op = expr["constructor"]
    if op == "literal":
        return {"text": "unknown", "int": "int4"}[next(iter(expr["value"]))]
    if op == "binary":
        lhs, rhs = map(operand_type, (expr["left"], expr["right"]))
        require(expr["op"] == "div" and lhs == rhs, expr)
        return lhs
    return {"null": "null", "decimal": "numeric", "call": "text", "concat": "text", "least": "text"}[op]


def inspect(row, native):
    action = row["procedureTransition"]
    expected = {k: v for k, v in native.items() if k != "state"}
    if "signature" in native:
        expected["issue"] = None if native["state"] == "00000" else native["state"]
    if "positions" in native:
        types = [operand_type(arg) for arg in row["staticContract"]["command"]["arguments"]]
        params = native["signature"]["parameters"] if native["signature"] else []
        elements = {types[i] for i, slot in enumerate(native["positions"])
                    if params[slot]["type"] == "anyelement" and types[i] != "null"}
        require(len(elements) <= 1, (params, types))
        expected.update(actualTypes=types, element=next(iter(elements), None))
    require(action == expected, (action, expected))
    if native["state"] == "00000":
        require(row["outputColumns"] == native.get("output", []) and
                row["outputCollations"] == [None] * len(row["outputColumns"]), row)


def body_request(index, row):
    """Verify the selected callee, then recover the earlier open SQL obligation."""
    require(index in (134, 136), index)
    positive = index == 134
    name = "ptest1" if positive else "ptest4a"
    params = ([dict(name="x", type="text", mode="i")] if positive else
              [dict(name=n, type="int4", mode="b") for n in ("a", "b")])
    declaration = dict(kind="p", schema="public", name=name, parameters=params, defaultIntegers=[])
    inspect(row, dict(signature=declaration, state="00000" if positive else "0A000",
                      inputSlots=[[1], [1]] if positive else [[2, 1]], inoutPositions=[] if positive else [1, 2]))
    allowed, denied = (("valid", "invalid") if row["assurance"] == "declarative" else ("checked", "rejected"))
    require(row["status"] == (allowed if positive else denied) and row["externalConditions"] and
            row["staticContract"]["kind"] == "procedure-inputs" and row["stage"] == "sql-body" and
            row.get("diagnostic", {}).get("code") == (None if positive else "postgresql.0A000"), row)
    return dict(previous(row), assurance=row["assurance"])


def controls(args, db, path):
    require(not db.execute("SELECT 1 FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchone(),
            "fixture escaped rollback")
    # Explicit registries and extra catalog fields must suppress inferred declarations.
    from check_select_dependencies_cli import corpus
    texts = corpus()
    inputs = [texts[i] for i in (2447, 4409, 4411, 29261)]
    stub = "CREATE PROCEDURE public.ptest1(x text) LANGUAGE SQL AS 'SELECT 1'"
    for definitions in ([], [stub]):
        schema = dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=definitions))
        rows = paired(args.binary, path, schema, inputs)[1]
        expected = ([("valid", None)] * 2 if definitions else
                    [("invalid", "call_missing"), ("invalid", "postgresql.42883")])
        expected.append(("invalid", "postgresql.42883"))
        # An explicitly empty public registry lets the independent DROP
        # checker rule out concat(text, anyarray) by its exact input OIDs.
        # The installed procedure and the historical baseline still defer.
        if definitions or args.baseline:
            expected.append(("unsupported", "drop_routine_type"))
        else:
            expected.append(("invalid", "postgresql.42883"))
            drop = rows[-1]
            require(drop.get("refutation") == "missing-stock-signature" and
                    drop.get("dropSignature") == dict(name="concat", inputOids=[25, 2277]) and
                    drop.get("externalConditions"), drop)
        require(all("procedureTransition" not in r for r in rows) and
                [(r["status"], r.get("diagnostic", {}).get("code")) for r in rows] == expected, rows)
    rows = paired(args.binary, path, dict(tables=[], extra="opaque"), inputs)[1]
    require(all("procedureTransition" not in r and r["status"] == "unsupported" and
                r["diagnostic"]["code"] == "call_environment" for r in rows), rows)
    if args.baseline:
        return
    # New parameter order, new default usage, changed element witness and wrong OUT type.
    inputs = ["CALL ptest10(c => 9, a => NULL, b => 4)", "CALL ptest5(8, b := 'xyz')",
              "CALL ptest6b(9.2, NULL, NULL)", "CALL ptest9(3.4)", "CALL ptest11(NULL, 2)"]
    forms, rows = paired(args.binary, path, {"tables": []}, inputs)
    for sql, canonical, row, state in zip(inputs, forms, rows, ["00000"] * 3 + ["42883", "00000"], strict=True):
        cmd = row["staticContract"]["command"]
        require(row["status"] == ("valid" if state == "00000" else "invalid"), row)
        for form in (sql, canonical):
            with db.transaction(force_rollback=True):
                native = call(db, cmd, form)
                require(native["state"] == state, (form, native))
                inspect(row, native)


if __name__ == "__main__":
    replay(__doc__, INDICES, [], PINS, previous, changed(), observe, inspect, controls)
