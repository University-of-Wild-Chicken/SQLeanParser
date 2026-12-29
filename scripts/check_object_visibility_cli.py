#!/usr/bin/env python3
"""Compare conditional COMMENT and DROP visibility with stock PostgreSQL 16.15."""
from check_definition_prerequisites_cli import code, paired
from check_postgresql_grammar_cli import require
from transition_replay import EMPTY, changed_inputs, replay, verdict

INDICES = [2613, 2614, 2615, 2616, 2617, 2622, 9386, 9507, 9928, 10247]
GENERATED = [273, 348, 349, 350, 351, 2930, 2931, 2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940,
             2941, 2967, 2972, 2973, 2974, 2975, 2976, 2977, 3001, 3003, 3004]
ERRORS = {"3F000": [2622, 9507], "42704": [2613, 2614, 2615, 2616, 2617, 9386, 10247], "42P01": [9928]}
PINS = (
    "2833065192c8c53b98b7526b596238acd2231f6dc7435e70c1bebf908742e60b",
    "8b94f23aba7b78f8a5d2aff9adee4861958c9ec0b479a0f773127e33c8b2a71e",
    "90a70ec9aa9d71ed066df65fc5f56abc80e99b58c50d767a2f98c7194c205c54",
    "4e394516b70ba66f8e562bfdd6b4d65242aaf9ae18bc821d3c9ce2076e9ee76e",
)


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if "objectVisibility" not in row:
        return row
    plan = row["staticContract"]
    if plan["kind"] == "comment-prerequisites":
        reason = dict(code="comment.catalog", message="Supply consistent role and native object address inventories")
    else:
        require(plan["kind"] == "object-drop-prerequisites", plan)
        reason = dict(code="object_drop.catalog",
                      message="Supply closed object names, identities, ownership and pg_depend edges")
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=plan, status="unsupported")


def observe(db, ast, sql):
    import psycopg
    warnings = []
    def handler(n):
        if n.severity_nonlocalized == "WARNING":
            warnings.append(n.sqlstate)
    with db.transaction(force_rollback=True):
        db.add_notice_handler(handler)
        try:
            descriptions = db.execute("TABLE pg_shdescription ORDER BY classoid,objoid").fetchall()
            status = db.execute(sql, prepare=False).statusmessage
            require(status == "COMMENT" and ast["commentOn"]["command"]["kind"] == "database"
                    and warnings == ["3D000"], (sql, warnings))
            require(descriptions == db.execute("TABLE pg_shdescription ORDER BY classoid,objoid").fetchall(),
                    "absent database comment wrote a description")
            return dict(state="00000", warning=warnings[0])
        except psycopg.Error as exc:
            require(not warnings, (sql, warnings))
            return dict(state=exc.sqlstate, warning=None, origin=exc.diag.source_function)
        finally:
            db.remove_notice_handler(handler)


def inspect(row, native):
    state = native["state"]
    require(row["externalConditions"] and (row["status"], code(row)) == verdict(state)
            and row["objectVisibility"] == dict(changed=False, warning=native["warning"],
                sqlstate=None if state == "00000" else state), (row, native))
    if state == "00000":
        require(row["evidence"] == "declarative-derivation" and row["catalogUnchanged"]
                and row["outputColumns"] == row["outputCollations"] == [], row)
    else:
        require(row["evidence"] == "none" and "outputColumns" not in row, row)


def restore(row, state):
    inspect(row, dict(state=state, warning="3D000" if state == "00000" else None))
    return previous(row)


def controls(args, db, path):
    require(db.execute("""
        SELECT current_schemas(true)='{pg_catalog,public}'::name[] AND pg_my_temp_schema()=0
          AND (SELECT array_agg(datname::text ORDER BY datname) FROM pg_database)
              = ARRAY['postgres','template0','template1']
          AND NOT EXISTS (SELECT FROM pg_trigger WHERE tgrelid='pg_description'::regclass)
          AND NOT EXISTS (SELECT FROM pg_rewrite WHERE ev_class='pg_description'::regclass)
          AND (SELECT oid=23 AND typtype='b' FROM pg_type WHERE oid='int'::regtype)
        """).fetchone() == (True,), "unexpected bootstrap inventory")
    q = "COMMENT ON ROLE witness_1 IS NULL"
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE witness_1")
        require(db.execute(q).statusmessage == "COMMENT", "installed role not visible")
    for env in [dict(tables=[], rawModeVariables=["value"]), dict(tables=[], unrelated=[])]:
        row, = paired(args.binary, path, env, [q])[1]
        require(row["status"] == "unsupported" and "objectVisibility" not in row, row)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
