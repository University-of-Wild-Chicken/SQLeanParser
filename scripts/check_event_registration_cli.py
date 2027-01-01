#!/usr/bin/env python3
"""Compare event registration with PostgreSQL 16.15 on an isolated cluster."""

from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [3095, 3096, 3097, 3098, 3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106, 3107, 25265, 25266, 25267, 25268, 26238, 26239, 26240, 26249, 26252, 26253]
GENERATED = [15, 2591, 2592, 2593]
PINS = (
    "102a155a404b88148015ca99d93e5e782784cdfb76aca38a8f185c8eb6111a3c",
    "b87e3a79adfe98842ff51305620a84ed8a726f0ab79dfacd797e88009b8698ff",
    "d04cd1f7802cf45baa03e65fadad3bcf284b3a5f7b6d59a823bd73a97b1e7af6",
    "29884e2ccca78dda9b316116f4bd734e805269b6244afd421dcb738328e8b39f",
)


def changed():
    return changed_inputs(INDICES, {'42P17': [26239]})


def previous(row):
    code = "event_trigger.catalog"
    reason = dict(code=code, message="Event trigger and zero-argument routine metadata are required")
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def observe(db, ast, query):
    from psycopg import sql
    from check_event_trigger_production_pairs_cli import inventory
    command = ast["eventTrigger"]["command"]
    alter = "alter" in command
    handler = "sqlean_event_handler" if alter else command["create"]["function"][-1]
    schema = "pg_catalog" if handler == "pg_backend_pid" else "public"
    with db.transaction(force_rollback=True):
        if schema == "public":
            db.execute(sql.SQL("CREATE FUNCTION public.{}() RETURNS event_trigger LANGUAGE plpgsql "
                               "AS 'BEGIN END'").format(sql.Identifier(handler)))
        if alter:
            db.execute(sql.SQL("CREATE EVENT TRIGGER {} ON ddl_command_end "
                               "EXECUTE FUNCTION sqlean_event_handler()").format(
                sql.Identifier(command["alter"]["name"])))
        result, = db.execute("""SELECT prorettype='event_trigger'::regtype
                                  FROM pg_proc JOIN pg_namespace ON pronamespace=pg_namespace.oid
                                 WHERE nspname=%s AND proname=%s AND pronargs=0""", (schema, handler))
        entry = dict(schema=schema, name=handler, eventResult=result[0])

        def current():
            return dict(inventory(db)["eventTriggerState"], functions=[entry])

        before = current()
        state = execute(db, query)
        return dict(state=state, before=before, after=current() if state == "00000" else None)


def inspect(row, native):
    cert = row["eventRegistration"]
    require((cert["sqlstate"] or "00000") == native["state"] and
            all(cert[k] == native[k] for k in ("before", "after")), (cert, native))
    if cert["after"]:
        require(row.get("catalogUnchanged", False) == (cert["before"] == cert["after"]), row)


def controls(args, db, path):
    query = "ALTER EVENT TRIGGER absent DISABLE"
    require(execute(db, query) == "42704", query)
    rows = typed(args.binary, path, [query], dict(tables=[], extra=[]))
    row = rows[0]["static"]
    require(row["status"] == "unsupported" and "eventRegistration" not in row, row)
    # The bootstrap lookup resolves now() to a non-event function. The
    # partial catalog still needs the zero-argument handler inventory.
    query = "CREATE EVENT TRIGGER e ON sql_drop EXECUTE FUNCTION now()"
    forms, rows = paired(args.binary, path, dict(tables=[]), [query])
    row, = rows
    direct(args.binary, path, [(0, query, forms[0])], rows)
    for sql in (query, forms[0]):
        require(execute(db, sql) == "42P17", sql)
    partial, = typed(args.binary, path, [query], dict(tables=[], extra=[]))
    prior = partial["static"]
    require(prior["status"] == "unsupported" and code(prior) == "event_trigger.catalog", prior)
    if args.baseline:
        require(row["status"] == "unsupported" and code(row) == code(prior), row)
    else:
        require(row["status"] == "invalid" and code(row) == "postgresql.42P17"
                and row["externalConditions"] and "eventRegistration" not in row
                and row["standaloneObjects"] == dict(rule="object-lookup", sqlstate="42P17",
                                                     priorDiagnostic=prior["diagnostic"]), row)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
