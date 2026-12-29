#!/usr/bin/env python3
"""Compare routine attributes with PostgreSQL 16.15 on an isolated cluster."""

from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [306, 307, 308, 309, 310, 311, 312, 313, 315, 316, 318, 319, 320, 321, 323, 326, 25295, 25296, 25297, 25298, 25299, 25300]
GENERATED = [26, 168, 673, 675, 676, 677, 678, 679, 680, 682, 3793, 3794, 3796, 3797, 3798, 3800, 3801, 3802, 4032, 4033, 4036, 4042, 4043, 4046, 4047, 4048, 4049, 4050, 4051, 4052, 4053, 4054, 4055, 4056, 4057, 4061, 4062, 4063, 4064, 4065, 4066, 4067, 4068, 4069, 4070, 4071, 4072, 4073]
PINS = (
    "96c357f3a8d3eff7c73756eb1bf48015651814b9069713bb8ac53dd537a17ae3",
    "a6520b509e806284b84df4975330baacb40fbf09598ee02df026014fc1d23fff",
    "1e98921e0b5928b70d0153677218641d28ec05c8378953e87e0e454fffde0fe2",
    "2c4cbb595491a4282fc8b3b8464ef41c63519246f8cc8e516eaba68ad68027ba",
)


def changed():
    return changed_inputs(INDICES, {'3F000': [306], '42883': [323]})


def previous(row):
    code = "routine_property.state"
    reason = dict(code=code, message="Supply the visible routine identities, ownership and stored attributes")
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def observe(db, ast, query):
    from psycopg import sql
    from check_routine_properties_cli import ATTRS, OBJECTS
    cmd = ast["routineProperties"]["command"]
    identity = cmd["identity"]
    name = identity["name"]
    args = identity["arguments"]

    def project(text):
        prefix, sep, _ = text.partition("WHERE pronamespace='attrs'::regnamespace")
        require(sep, text)
        rows = db.execute(prefix + "WHERE pronamespace='public'::regnamespace AND proname=%s",
                          (name,)).fetchone()[0] or []
        return [dict(r, oid=32768) for r in rows]

    with db.transaction(force_rollback=True):
        if args is not None and identity["schema"] in (None, "public"):
            types = {"int": "integer", "text": "text"}
            sql_types = sql.SQL(", ").join(sql.SQL(types[t["name"]]) for t in args)
            db.execute(sql.SQL("CREATE FUNCTION public.{}({}) RETURNS integer LANGUAGE sql AS 'SELECT 1'")
                       .format(sql.Identifier(name), sql_types))
        objects, before = project(OBJECTS), project(ATTRS)
        state = execute(db, query)
        return dict(state=state, objects=objects, before=before,
                    after=project(ATTRS) if state == "00000" else None)


def inspect(row, native):
    cert = row["routineAttributes"]
    require((cert["sqlstate"] or "00000") == native["state"] and
            cert["catalog"]["objects"] == native["objects"] and
            cert["before"]["attributes"] == native["before"], (cert, native))
    if native["after"] is None:
        require(cert["after"] is None, cert)
    else:
        require(cert["after"] == dict(cert["before"], attributes=native["after"]), (cert, native))


def controls(args, db, path):
    query = "ALTER FUNCTION f(integer) STRICT"
    require(execute(db, query) == "42883", query)
    for text, env in [(query, dict(tables=[], extra=[])),
                      ("ALTER FUNCTION abs(integer) STRICT", dict(tables=[], rawModeVariables=["v"]))]:
        item, = typed(args.binary, path, [text], env)
        require(item["static"]["status"] == "unsupported" and
                "routineAttributes" not in item["static"] and "callableAnalysis" not in item["static"], item)
    text = "ALTER FUNCTION abs(integer) STRICT"
    compact, = typed(args.binary, path, [text], dict(tables=[]))
    row = compact["static"]
    if args.baseline:
        require(row["status"] == "unsupported" and "routineAttributes" not in row, compact)
        return
    from check_stock_callable_analysis_cli import previous as before_callable, observe as observe_callable
    native = observe_callable(db, text, "routineProperties")
    require(native == observe_callable(db, compact["canonical"], "routineProperties") and
            native["sqlstate"] == "00000" and native["effect"] == row["callableAnalysis"]["effect"] and
            "routineAttributes" not in row, (native, row))
    require(before_callable(row, "routineProperties", "00000") ==
            previous(dict(row, profile="sqlean-pg16-routine-properties-v0.1")), row)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
