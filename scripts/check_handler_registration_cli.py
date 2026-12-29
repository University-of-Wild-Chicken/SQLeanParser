#!/usr/bin/env python3
"""Verify handler registration against an isolated PostgreSQL 16.15 instance."""

from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [2864, 2865, 2866, 2867, 2868, 2869, 2870, 3041, 3042, 3043, 3044, 3049, 3050, 4069, 4070, 26173]
GENERATED = [55, 305, 2134, 2135, 2136, 2137, 2138, 2139, 2140, 2141, 2142, 2143, 2446, 2447]
PINS = (
    "12e35e7857e52435f509c3c2c3dc9353052c3490f2ba80f3335aa15cae964ad4",
    "5520b3807712d410c8e39ebe57514f2d31af17f02284b64dd9a05ff709cb6fe5",
    "256d503f2b25c132a159093ad7c3224478f1e4f2ade670a1480809fd895b36d1",
    "7647bfc105e71423fafcbc8288f8636601d36ae069e8856757d740c3e978154a",
)


def changed():
    return changed_inputs(INDICES, {'42809': [2864, 2866], '42883': [2865, 2867], '3F000': [26173]})


def previous(row):
    reason = dict(code="handler.catalog",
                  message="Supply exact handler signatures and the registered catalogs")
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def observe(db, ast, query):
    key, = ast["handlerDDL"]["cmd"]
    name = ast["handlerDDL"]["cmd"][key]["name"]
    with db.transaction(force_rollback=True):
        state = execute(db, query)
        if state != "00000":
            return dict(state=state)
        if key == "accessMethod":
            table, handler = db.execute("SELECT amtype='t', amhandler::oid FROM pg_am WHERE amname=%s",
                                        (name,)).fetchone()
            return dict(state=state, catalog="methods", added=dict(name=name, table=table, handler=handler))
        if key == "language":
            data = db.execute("""SELECT pg_get_userbyid(lanowner), lanpltrusted, lanispl, lanplcallfoid,
                                      laninline, lanvalidator, lanacl::text FROM pg_language WHERE lanname=%s""",
                              (name,)).fetchone()
            fields = ["owner", "trusted", "procedural", "call", "inlineFn", "validator", "acl"]
            return dict(state=state, catalog="languages", added=dict(name=name, **dict(zip(fields, data, strict=True))))
        data = db.execute("""SELECT n.nspname, pg_get_userbyid(conowner), conforencoding, contoencoding,
                                 conproc::oid, condefault FROM pg_conversion c
                             JOIN pg_namespace n ON n.oid=c.connamespace
                             WHERE nspname='public' AND conname=%s""", (name["name"],)).fetchone()
        fields = ["schema", "owner", "source", "target", "handler", "preferred"]
        return dict(state=state, catalog="conversions",
                    added=dict(name=name["name"], **dict(zip(fields, data, strict=True))))


def inspect(row, native):
    registration = row["handlerRegistration"]
    require((registration["sqlstate"] or "00000") == native["state"], registration)
    if native["state"] == "00000":
        key = native["catalog"]
        before = registration["before"]
        require(registration["after"] == {**before, key: before[key] + [native["added"]]}, (registration, native))
    else:
        require(registration["after"] is None, registration)


def controls(args, db, path):
    text = "CREATE ACCESS METHOD demo TYPE TABLE HANDLER lower"
    sample, outside = typed(args.binary, path, ["CREATE LANGUAGE lang HANDLER plpgsql_call_handler", text],
                            dict(tables=[]))
    if args.baseline:
        require(sample["static"]["status"] == outside["static"]["status"] == "unsupported", (sample, outside))
        return
    from check_stock_callable_analysis_cli import previous as before_callable
    row = outside["static"]
    for sql in (text, outside["canonical"]):
        with db.transaction(force_rollback=True):
            require(execute(db, sql) == "42883", sql)
    require("handlerRegistration" not in row and
            before_callable(row, "handlerDDL", "42883") == previous(dict(row, profile="sqlean-pg16-handler-ddl-v0.1")),
            outside)
    rich, = typed(args.binary, path, [text], dict(tables=[], rawModeVariables=["v"]))
    require(rich["static"]["status"] == "unsupported" and rich["static"]["diagnostic"]["code"] == "handler.catalog"
            and "callableAnalysis" not in rich["static"], rich)
    catalog = sample["static"]["handlerRegistration"]["before"]
    rows = db.execute("""
        SELECT oid, proname, proargtypes::oid[], prorettype, prokind, proretset, provolatile,
               proowner=current_user::regrole, has_function_privilege(oid, 'EXECUTE')
          FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s) ORDER BY oid""",
                      (catalog["closedFunctions"],)).fetchall()
    fields = ["oid", "name", "args", "result", "kind", "setResult", "volatility", "owned", "executable"]
    require(rows == [tuple(p[k] for k in fields) for p in catalog["functions"]], rows)
    require(db.execute("SELECT amname, amtype='t', amhandler::oid FROM pg_am ORDER BY amname").fetchall() ==
            sorted((v["name"], v["table"], v["handler"]) for v in catalog["methods"]), catalog["methods"])


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
