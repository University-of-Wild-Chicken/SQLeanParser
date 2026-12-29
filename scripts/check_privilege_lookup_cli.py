#!/usr/bin/env python3
"""Replay closed PostgreSQL 16.15 object ACLs, privilege templates and bulk ownership checks."""
import json

from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [*range(79, 99), *range(100, 105), *range(9106, 9132), 11325, 11433, 11454, 11455, 11493,
           11566, 11567, 11587, 11592, *range(11599, 11604), *range(14790, 14798), 15023,
           15046, 15047, 15052, 15141, *range(15143, 15153), 25235]
GENERATED = [96, 119, *range(2863, 2870), 3187, 3188, 3192, 3193, 3194, *range(3196, 3201), 3213,
             3214, 3218, 3219, 3220, *range(3223, 3228), 3241, 3242, 3246, 3247, 3248,
             *range(3251, 3256), 3294, 3295, *range(3299, 3307), 3351, 3353]
PINS = (
    "92b9c9fa0214e04a14a27c6df13b0f4f3c3fbadd00849dca169427405547d15a",
    "c218384bdfe1c64a4fa25c3c9038c209ae183984311e9590af5c14ca1d1dabad",
    "3abb2f0bd2928525310106c31f5da060a554d591ef11ac6949f403cac6128c60",
    "863216628c81b291ac47de5ab386c9054de4fcca25bd0ccb923c43381347bb6a",
)
ERRORS = {
    "42704": [*range(81, 96), 98, 101, 103, 104, *range(9106, 9132), 11433, 11566, 11567, 11592,
              *range(11599, 11604), *range(14790, 14798), 15046, 15052, 15141, *range(15143,
              15153), 25235],
    "3F000": [97, 100, 102, 11325, 15023, 15047],
    "42809": [11587],
}
GENERATED_ERRORS = {
    "2BP01": [96, 119, *range(2863, 2867), 2868, 2869],
    "42704": [2867, 3187, 3188, 3193, 3194, 3197, 3198, 3213, 3214, 3219, 3220, 3224, 3225, 3241, 3242,
              3247, 3248, 3252, 3253, 3294, 3295, 3300, 3301, 3303, 3304],
    "3D000": [3192, 3218, 3246, 3299],
    "3F000": [3196, 3199, 3200, 3223, 3226, 3227, 3251, 3254, 3255, 3302, 3305, 3306, 3351, 3353],
}


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    plan = row["staticContract"]
    code, message = {
        "object-privilege-prerequisites": ("acl.state", "Object privileges require an expanded ACL snapshot"),
        "bulk-ownership-prerequisites": ("ownership.state", "Bulk ownership requires an ownership and ACL inventory"),
        "default-privilege-prerequisites": (
            "default_privileges.catalog", "Supply consistent default templates, role memberships and namespace inventories"),
    }[plan["kind"]]
    return dict(assurance="declarative", diagnostic=dict(code=code, message=message), evidence="none",
                profile=row["profile"], staticContract=plan, status="unsupported")


def restore(row, state):
    """Verify the projected decision before comparing historical prerequisites."""
    cert = row["privilegeLookup"]
    require(row["externalConditions"] and row["staticContract"]["resolution"] == "registration" and
            cert["roles"] and cert["schemas"] and (cert["sqlstate"] or "00000") == state, row)
    if state == "00000":
        require(row["status"] == "valid" and row["evidence"] == "declarative-derivation" and
                row.get("catalogUnchanged", False) == (cert["before"] == cert["after"]) and
                cert["before"] is not None and cert["after"] is not None, row)
    else:
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + state and
                row["evidence"] == "none" and cert["before"] is None and cert["after"] is None, row)
    return previous(row)


def generated(index, row):
    state, = [s for s, ids in GENERATED_ERRORS.items() if index in ids]
    return restore(row, state)


TABLES = ["pg_attribute", "pg_authid", "pg_description", "pg_proc"]


def table_grants(db):
    rows = db.execute("""
        WITH targets AS (
          SELECT oid, relname, relacl, relowner FROM pg_class WHERE relnamespace='pg_catalog'::regnamespace
            AND relname=ANY(%s)
        ), acls AS (
          SELECT relname, null::name attname, coalesce(relacl,acldefault('r',relowner)) AS acl FROM targets
          UNION ALL
          SELECT t.relname, a.attname, a.attacl FROM targets t JOIN pg_attribute a ON a.attrelid=t.oid
        )
        SELECT relname,attname,lower(privilege_type),CASE WHEN grantee<>0 THEN pg_get_userbyid(grantee) END,
               pg_get_userbyid(grantor),is_grantable
        FROM acls CROSS JOIN LATERAL aclexplode(acl)
        ORDER BY 1,2,3,4,5,6""", (TABLES,)).fetchall()
    return [dict(object=dict(kind="table", name=name, schema="pg_catalog"), column=column, privilege=priv,
                 grantee=user, grantor=grantor, grantable=flag)
            for name, column, priv, user, grantor, flag in rows]


def templates(db):
    rows = db.execute("""
        SELECT pg_get_userbyid(defaclrole), defaclnamespace, defaclobjtype, pg_get_userbyid(grantor),
               CASE WHEN grantee<>0 THEN pg_get_userbyid(grantee) END, lower(privilege_type), is_grantable
          FROM pg_default_acl CROSS JOIN LATERAL aclexplode(defaclacl) ORDER BY 1,2,3,4,5,6,7""").fetchall()
    require(db.execute("SELECT count(*) FROM pg_default_acl").fetchone()[0] == len(rows), rows)
    result = []
    for owner, schema, kind, grantor, grantee, privilege, grantable in rows:
        require(owner == grantor and schema == 0 and kind == "T", rows)
        result.append(dict(key=dict(owner=owner, schema=None, kind="types"),
                           acl=[dict(privilege=privilege, grantee=grantee, grantable=grantable)]))
    return result


def observe(db, ast, query):
    with db.transaction(force_rollback=True):
        state = execute(db, query)
        if state != "00000":
            return dict(state=state)
        if "defaultPrivileges" in ast:
            return dict(state=state, rows=templates(db))
        require("objectPrivileges" in ast, query)
        return dict(state=state, acl=table_grants(db))


def ordered(acl):
    return sorted(acl, key=lambda e: json.dumps(e, sort_keys=True))


def inspect(row, native):
    cert = row["privilegeLookup"]
    require((cert["sqlstate"] or "00000") == native["state"], cert)
    if native["state"] != "00000":
        require(cert["before"] is None and cert["after"] is None, cert)
        return
    require(row.get("catalogUnchanged", False) == (cert["before"] == cert["after"]), row)
    if "rows" in native:
        require(not cert["before"]["rows"] and cert["after"]["rows"] == native["rows"], (cert, native))
    else:
        require(cert["after"] == dict(cert["before"], acl=cert["after"]["acl"]) and
                ordered(cert["after"]["acl"]) == ordered(native["acl"]), (cert, native))


def controls(args, db, path):
    name = "DROP OWNED BY counterexample"
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE counterexample")
        require(execute(db, name) == "00000", name)
    sample, = typed(args.binary, path, [name], dict(tables=[], unrelated=[]))
    require(sample["static"]["status"] == "unsupported" and "privilegeLookup" not in sample["static"], sample)
    if args.baseline:
        return
    docs = typed(args.binary, path, [name, "DROP OWNED BY CURRENT_USER",
                                     "GRANT SELECT (proname) ON pg_proc TO CURRENT_USER"], dict(tables=[]))
    require([r["static"].get("diagnostic", {}).get("code") for r in docs] ==
            ["postgresql.42704", "postgresql.2BP01", None], docs)
    cert = docs[2]["static"]["privilegeLookup"]
    for doc in docs:
        require(doc["static"]["privilegeLookup"]["roles"] == cert["roles"], doc)
    require(db.execute("SELECT rolname FROM pg_roles WHERE oid<12000 ORDER BY 1").fetchall() ==
            [(r,) for r in sorted(cert["roles"])] and
            db.execute("SELECT count(*) FROM pg_roles WHERE oid>=12000").fetchone()[0] == 0, cert["roles"])
    require(db.execute("SELECT nspname FROM pg_namespace ORDER BY 1").fetchall() ==
            [(n,) for n in sorted(cert["schemas"])], cert["schemas"])
    before = cert["before"]
    require(db.execute("SELECT current_user,session_user,current_database()").fetchone() ==
            (before["currentUser"], before["sessionUser"], before["database"]), cert)
    require(not templates(db) and ordered(before["acl"]) == ordered(table_grants(db)), before)
    columns = db.execute("""
        SELECT relname,pg_get_userbyid(relowner),array_agg(attname ORDER BY attnum)
        FROM pg_class c JOIN pg_attribute a ON c.oid=a.attrelid
        WHERE relnamespace='pg_catalog'::regnamespace AND attnum>0 AND NOT attisdropped AND relname=ANY(%s)
        GROUP BY relname,relowner ORDER BY relname""", (TABLES,)).fetchall()
    require(columns == [(o["id"]["name"], o["owner"], o["columns"]) for o in before["objects"]], columns)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
