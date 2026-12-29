#!/usr/bin/env python3
"""Check standalone role, wrapper, CALL, removal and reset decisions against PostgreSQL 16.15."""
from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY
from transition_replay import replay, verdict

INDICES = []
GENERATED = [
    48, 135, 249, 251, 526, 527, 529, 531, 533, 535, 536, 538, 547, 549, 550, 2230, 2232,
    3270, 3271, 3272, 3273, 3274, 3275, 3319, 3325, 3326, 3549, 3550, 3559, 3567, 3568,
    3572, 3573, 4077, 4080, 4083, 4086, 4089, 4094, 13732, 13797, 13862,
]
PINS = (
    "82134943f1e3c5e0feeb84c8a126169b061694ea6e0fee8f3b1ccd5bcb8f32c9",
    "4a5d5340e028129fbfaceec64dc9b7f53d71a9456c785aeb90154c0519302ee0",
    "c7df95f298c690e4002a39005ba4a51b0b82a496b18e9deeb9606cbadd79d4b6",
    "697cfddd4730584514f79d3f430bc30dce232596e86f33569b41b3565c2f0d3d",
)
STATES = {
    "00000": {135, 249, 251, 529, 535, 550, 4077, 4083, 4089, 4094},
    "42883": {48, 3549, 3550, 4080, 4086, 13732, 13797, 13862},
    "42704": {527, 533, 547, 2230, 2232, 3270, 3271, 3272, 3273, 3274, 3275, 3319, 3325, 3326},
    "3D000": {526, 531, 536, 538},
    "2BP01": {3559, 3567, 3573},
    "42725": {3568, 3572},
    "0LP01": {549},
}
EXPECTED = {i: state for state, indices in STATES.items() for i in indices}
require(len(EXPECTED) == sum(map(len, STATES.values())) and sorted(EXPECTED) == GENERATED, EXPECTED)


def previous(row):
    if "roleRoutineLookup" not in row:
        return row
    # A schema-qualified name-only DROP can lack a registry plan.
    extra = {"staticContract": row["staticContract"]} if "staticContract" in row else {}
    return dict(assurance=row["assurance"], diagnostic=row["roleRoutineLookup"]["priorDiagnostic"],
                evidence="none", profile=row["profile"], **extra, status="unsupported")


def restore(row, state):
    proof = row["roleRoutineLookup"]
    require(row["externalConditions"] and (proof["sqlstate"] or "00000") == state and
            verdict(state) == (row["status"], row.get("diagnostic", {}).get("code")) and
            row.get("catalogUnchanged", False) == (state == "00000"), row)
    return previous(row)


def snapshot(db, kind):
    sql = {
        "role-setting": "SELECT * FROM pg_db_role_setting ORDER BY 1,2",
        "membership": "SELECT * FROM pg_auth_members ORDER BY oid",
        "routine": "SELECT oid FROM pg_proc ORDER BY oid",
        "aggregate": "SELECT aggfnoid FROM pg_aggregate ORDER BY aggfnoid",
        "reset": "SELECT name,setting FROM pg_settings ORDER BY name",
    }
    if kind in sql:
        return db.execute(sql[kind]).fetchall()
    return None


def observe(db, ast, query):
    import psycopg
    (key, value), = ast.items()
    kind = {"procedureCall": "call", "guc": "reset", "routineRemoval": "routine",
            "operatorObject": "aggregate", "foreignDDL": "wrapper"}.get(key)
    if key == "roleDDL":
        kind = "role-setting" if "settings" in value["command"]["edit"] else "membership"
    require(kind, query)
    notices = []

    def capture(notice):
        notices.append(notice.sqlstate)

    with db.transaction(force_rollback=True):
        if kind == "reset":
            # The cluster harness sets a statement timeout on its test connection.
            db.execute("RESET statement_timeout")
        before = snapshot(db, kind)
        db.add_notice_handler(capture)
        try:
            with db.transaction():
                db.execute(query)
            state = "00000"
        except psycopg.Error as error:
            state = error.sqlstate
        finally:
            db.remove_notice_handler(capture)
        require(before == snapshot(db, kind), (query, kind, state))
    return dict(kind=kind, state=state, notices=notices)


def inspect(row, native):
    restore(row, native["state"])
    proof = row["roleRoutineLookup"]
    require(proof["kind"] == native["kind"], row)
    if native["kind"] in ("routine", "aggregate"):
        require(native["notices"] == ["00000"] * proof["skipped"], (row, native))
    elif native["kind"] == "membership" and native["state"] == "00000":
        require(native["notices"] == ["01000"], (row, native))


def controls(args, db, path):
    if args.baseline:
        return
    tests = {
        "DROP FUNCTION IF EXISTS unseen_a, unseen_b, unseen_a": "00000",
        "DROP FUNCTION pg_catalog.lower": "42725",
        "DROP FUNCTION pg_catalog.now": "2BP01",
        "DROP AGGREGATE IF EXISTS absent_agg(*), missing_agg(*)": "00000",
        "ALTER ROLE nobody_here IN DATABASE missing_db SET NAMES": "42704",
        "ALTER USER ALL IN DATABASE postgres SET NAMES": "00000",
        "ALTER GROUP CURRENT_USER ADD USER SESSION_USER": "0LP01",
        "GRANT missing_grant, pg_monitor TO SESSION_USER": "42704",
        "ALTER FOREIGN DATA WRAPPER no_wrapper VALIDATOR missing_schema.validate": "42704",
        "CALL public.unavailable(price => 24.50)": "42883",
    }
    texts = list(tests)
    docs = typed(args.binary, path, texts, EMPTY)
    other = typed(args.binary, path, texts, dict(EMPTY, rawModeVariables=["x"]))
    for q, doc, alt in zip(texts, docs, other, strict=True):
        obs = observe(db, doc["ast"], q)
        row = doc["static"]
        require(obs["state"] == tests[q] and
                verdict(tests[q]) == (row["status"], row.get("diagnostic", {}).get("code")), (q, row))
        inspect(row, obs)
        require("roleRoutineLookup" not in alt["static"], (q, alt))


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, {}, observe, inspect, controls)
