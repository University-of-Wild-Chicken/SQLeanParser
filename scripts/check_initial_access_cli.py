#!/usr/bin/env python3
"""Replay reviewed PG16 ACLs and object definitions with a fresh rollback per spelling."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_definitions_cli import typed
import check_initial_callable_cli as callable_gate
import check_initial_operators_cli as operators
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

# 655 new decisions and 248 prior missing-table or namespace errors now use this profile.
REVIEWED = "4c85786f00024dba993f79517b295ac3d0e2a38d4fdaaac96f3b3adad18ac621"
OBSERVATIONS = "bf48309c3ff55261377abbf7626ff3031dd7b451ee1084dd3a41493003d02272"
FAMILIES = {
    "bulk-ownership": {"DropOwnedStmt", "ReassignOwnedStmt"},
    "object-owner": {"AlterOwnerStmt"},
    "default-privileges": {"AlterDefaultPrivilegesStmt"},
    "row-policy": {"CreatePolicyStmt", "AlterPolicyStmt"},
    "object-privileges": {"GrantStmt"},
    "routine-lo-parameter-privileges": {"GrantStmt"},
    "operator-classes": set(operators.NODES),
    "aggregate-operator-creation": {"DefineStmt"},
}
PROFILES = {"sqlean-pg16-" + k + "-v0.1": v for k, v in FAMILIES.items()}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def applies(row):
    return row["nativeNodeOrState"] in PROFILES.get(row.get("emptyCatalogContract", {}).get("profile"), ())


def fingerprint(pairs):
    return sha(json.dumps(sorted((node, sha(q), sha(c)) for node, q, c in pairs)))


def authorize(rows):
    pairs = [(r["nativeNodeOrState"], r["sql"], r["canonical"]) for r in rows
             if r["native"] == "accepted" and applies(r)]
    require(len(pairs) == 903 and fingerprint(pairs) == REVIEWED, "changed ACL or operator replay cohort")
    return {q: node for node, s, c in pairs for q in (s, c)}


# Collect the entire projected ACL inventory, including empty changes and
# entries not addressed by the statement. aclexplode expands owner and
# PUBLIC independently. The default grantor of a template is its owner.
GRANTS = """
WITH objects(kind, name, col, owner, acl) AS (
    SELECT 'table', relname::text, NULL::text, relowner, relacl FROM pg_class
      WHERE relnamespace='pg_catalog'::regnamespace AND relname IN ('pg_proc','pg_authid','pg_description')
    UNION ALL SELECT 'table', c.relname, a.attname, c.relowner, a.attacl FROM pg_attribute a
      JOIN pg_class c ON c.oid=a.attrelid WHERE c.relnamespace='pg_catalog'::regnamespace
      AND c.relname IN ('pg_proc','pg_authid','pg_description') AND a.attacl IS NOT NULL
    UNION ALL SELECT 'schema', nspname, NULL, nspowner, coalesce(nspacl,acldefault('n',nspowner))
      FROM pg_namespace WHERE nspname IN ('pg_catalog','pg_toast','information_schema','public')
    UNION ALL SELECT 'language', lanname, NULL, lanowner, coalesce(lanacl,acldefault('l',lanowner))
      FROM pg_language WHERE lanpltrusted
    UNION ALL SELECT 'routine', oid::text, NULL, proowner, coalesce(proacl,acldefault('f',proowner))
      FROM pg_proc WHERE oid IN (481,4543)
    UNION ALL SELECT 'parameter', parname, NULL, 10, paracl FROM pg_parameter_acl
)
SELECT kind, name, col, pg_get_userbyid(owner), pg_get_userbyid(g.grantor),
    CASE WHEN g.grantee<>0 THEN pg_get_userbyid(g.grantee) END, lower(g.privilege_type), g.is_grantable
FROM objects LEFT JOIN LATERAL aclexplode(acl) g ON true
"""
TEMPLATES = """
SELECT pg_get_userbyid(d.defaclrole), n.nspname, d.defaclobjtype, pg_get_userbyid(g.grantor),
  CASE WHEN g.grantee<>0 THEN pg_get_userbyid(g.grantee) END, lower(g.privilege_type), g.is_grantable
FROM pg_default_acl d LEFT JOIN pg_namespace n ON n.oid=d.defaclnamespace
LEFT JOIN LATERAL aclexplode(d.defaclacl) g ON true
"""


def rights(target, owner, grantor, user, name, grantable):
    if name is not None:
        require(owner == grantor, ("unexpected delegated grant", grantor, owner))
        target.append((user, name, grantable))


def snapshot(conn):
    objects, templates = {}, {}
    for kind, name, col, owner, grantor, user, priv, option in conn.execute(GRANTS):
        rights(objects.setdefault((kind, name, col, owner), []), owner, grantor, user, priv, option)
    kinds = {"r": "tables", "S": "sequences", "f": "routines", "T": "types", "n": "schemas"}
    for owner, schema, kind, grantor, user, priv, option in conn.execute(TEMPLATES):
        rights(templates.setdefault((owner, schema, kinds[kind]), []), owner, grantor, user, priv, option)
    return objects, templates


def normalized(items):
    return sorted([[list(k), sorted(v, key=repr)] for k, v in items.items()], key=repr)


def project(before, result):
    def grants(items):
        return [(g["grantee"], g["privilege"], g["grantable"]) for g in items]
    after = dict(before)
    templates = {}
    touched = set()
    for row in result["rows"]:
        key = (row["kind"], row["name"], row["column"], row["grantor"])
        require(key not in touched, ("duplicate ACL", key))
        touched.add(key)
        after[key] = grants(row["rights"])
    for t in result["templates"]:
        key = tuple(t["key"][k] for k in ("owner", "schema", "kind"))
        require(key not in templates, ("duplicate template", key))
        templates[key] = grants(t["acl"])
    return normalized(after), normalized(templates)


def observe(conn, before, contract):
    require(not before[1] and not any(k[0] == "parameter" for k in before[0]), "non-stock ACL state")
    model = project(before[0], contract["outputInitialPrivileges"])
    actual = tuple(normalized(items) for items in snapshot(conn))
    require(actual == model, ("wrong ACL projection", [x for x in actual[0] if x not in model[0]],
                              [x for x in model[0] if x not in actual[0]], actual[1], model[1]))
    return actual


def probe(conn, approved, text, result, expected):
    import psycopg
    node = approved.get(text)
    require(node in PROFILES.get(result["profile"], ()) and conn.autocommit and conn.info.server_version == 160015
            and ";" not in text.strip().rstrip(";"), "unreviewed access or operator command")
    if node in operators.NODES:
        return {"initialObject": operators.probe(conn, node, text, result, expected)}
    stored = None
    before = snapshot(conn) if expected == "00000" and node != "DefineStmt" else None
    try:
        with conn.transaction(force_rollback=True):
            conn.execute(text, prepare=False)
            require(expected == "00000", ("unexpected native success", text, expected))
            stored = callable_gate.observe(conn, result) if node == "DefineStmt" else observe(conn, before, result)
    except psycopg.Error as exc:
        require(exc.sqlstate == expected != "00000", (text, exc.sqlstate, expected))
    if before is not None:
        require(snapshot(conn) == before, "ACL change escaped rollback")
    digest = sha(json.dumps(stored, sort_keys=True, separators=(",", ":"))) if stored is not None else None
    return {"initialObject": {"sqlstate": expected, "skipped": False, "catalogSha256": digest}}


def validate(receipt, row):
    item = receipt.get("initialObject", {})
    code = receipt["sourceSqlstate"]
    stored = item.get("catalogSha256")
    require(applies(row) and item.get("sqlstate") == code and "catalogSha256" in item and
            item.get("skipped") is (row["nativeNodeOrState"] == "DropStmt" and code == "00000") and
            ((receipt["status"] == "valid" and code == "00000" and isinstance(stored, str)
              and re.fullmatch("[0-9a-f]{64}", stored)) or
             (receipt["status"] == "invalid" and code != "00000" and stored is None)),
            "wrong access or operator observation")


def validate_observations(rows):
    """Bind all ACL and operator observations, including symbolic OIDs, to both SQL hashes."""
    items = sorted((r["sqlSha256"], r["canonicalSha256"], r["node"], r["initialObject"])
                   for r in rows if "initialObject" in r)
    require(len(items) == 903 and sha(json.dumps(items, sort_keys=True)) == OBSERVATIONS,
            "changed ACL or operator observation")
    return len(items)


def check_initial(conn):
    import check_initial_parameter_names as parameter_names
    import check_initial_roles_cli as roles
    roles.check_initial(conn)
    parameter_names.check(conn)
    signatures = conn.execute("""
        SELECT oid, proname, proargtypes::text, prokind FROM pg_proc
        WHERE pronamespace='pg_catalog'::regnamespace AND oid IN (481,4543) ORDER BY oid
    """).fetchall()
    require(signatures == [(481, "int8", "23", "f"), (4543, "pg_log_backend_memory_contexts", "23", "f")],
            ("wrong projected signatures", signatures))
    require(dict(conn.execute("SELECT lanname,lanpltrusted FROM pg_language").fetchall()) ==
            {"internal": False, "c": False, "sql": True, "plpgsql": True}, "unexpected language inventory")
    require(set(conn.execute("SELECT spcname FROM pg_tablespace").fetchall()) ==
            {("pg_default",), ("pg_global",)}, "unexpected tablespaces")
    require(conn.execute("""
        SELECT NOT EXISTS(SELECT FROM pg_largeobject_metadata) AND NOT EXISTS(SELECT FROM pg_foreign_server)
          AND NOT EXISTS(SELECT FROM pg_foreign_data_wrapper) AND NOT EXISTS(SELECT FROM pg_policy)
    """).fetchone() == (True,), "expected empty large object, foreign and policy catalogs")
    objects, defaults = snapshot(conn)
    require(not defaults and sha(json.dumps(normalized(objects))) == INITIAL, "changed initial ACLs")


CASES = [
    ("AlterOwnerStmt", "ALTER SCHEMA absent OWNER TO missing", "42704"),
    ("AlterOwnerStmt", "ALTER FUNCTION f OWNER TO PUBLIC", "42704"),
    ("AlterOwnerStmt", "ALTER FUNCTION f OWNER TO CURRENT_USER", "42883"),
    ("AlterOwnerStmt", "ALTER AGGREGATE agg(int2) OWNER TO SESSION_USER", "42883"),
    ("DropOwnedStmt", "DROP OWNED BY missing", "42704"),
    ("ReassignOwnedStmt", "REASSIGN OWNED BY missing TO CURRENT_ROLE", "42704"),
    ("AlterDefaultPrivilegesStmt", "ALTER DEFAULT PRIVILEGES IN SCHEMA absent GRANT SELECT ON TABLES TO r", "42704"),
    ("AlterDefaultPrivilegesStmt", "ALTER DEFAULT PRIVILEGES IN SCHEMA absent GRANT SELECT ON TABLES TO PUBLIC", "3F000"),
    ("AlterDefaultPrivilegesStmt", "ALTER DEFAULT PRIVILEGES IN SCHEMA public GRANT SELECT ON TABLES TO PUBLIC", "00000"),
    ("AlterDefaultPrivilegesStmt", "ALTER DEFAULT PRIVILEGES REVOKE EXECUTE ON FUNCTIONS FROM PUBLIC", "00000"),
    ("CreatePolicyStmt", "CREATE POLICY p ON absent TO missing", "42704"),
    ("AlterPolicyStmt", "ALTER POLICY p ON absent TO missing", "42704"),
    ("CreatePolicyStmt", "CREATE POLICY p ON pg_description TO PUBLIC, missing", "42501"),
    ("GrantStmt", "GRANT ALL ON SCHEMA public TO PUBLIC", "00000"),
    ("GrantStmt", "GRANT SELECT (prosrc) ON pg_proc TO CURRENT_USER", "00000"),
    ("GrantStmt", "GRANT SELECT (rolname, rolsuper) ON pg_authid TO pg_signal_backend", "00000"),
    ("GrantStmt", "GRANT ALL ON TABLE missing TO absent GRANTED BY CURRENT_USER", "42P01"),
    ("GrantStmt", "GRANT SELECT ON TABLE missing TO absent GRANTED BY unknown_role", "42704"),
    ("GrantStmt", "GRANT EXECUTE ON FUNCTION absent(int) TO missing", "42883"),
    ("GrantStmt", "GRANT EXECUTE ON FUNCTION absent.f(missing_type) TO missing", "42704"),
    ("GrantStmt", "GRANT EXECUTE ON FUNCTION absent.f(int) TO missing", "3F000"),
    ("GrantStmt", "REVOKE ALL ON FUNCTION int8(integer) FROM PUBLIC", "00000"),
    ("GrantStmt", "GRANT EXECUTE ON FUNCTION pg_log_backend_memory_contexts(int) TO PUBLIC", "00000"),
    ("GrantStmt", "GRANT SELECT ON LARGE OBJECT 1234 TO PUBLIC", "42704"),
    ("GrantStmt", "GRANT SELECT ON LARGE OBJECT 9999999999999 TO PUBLIC", "22003"),
    ("GrantStmt", "GRANT ALL ON DATABASE absent TO missing", "3D000"),
    ("GrantStmt", "GRANT ALL ON ALL TABLES IN SCHEMA absent TO missing", "3F000"),
    ("GrantStmt", "GRANT ALL ON LANGUAGE c TO missing", "42704"),
    ("GrantStmt", "GRANT USAGE ON LANGUAGE c TO PUBLIC", "42809"),
    ("GrantStmt", "REVOKE USAGE ON LANGUAGE sql FROM PUBLIC", "00000"),
    ("GrantStmt", "GRANT ALL ON SCHEMA public TO PUBLIC WITH GRANT OPTION", "0LP01"),
    ("GrantStmt", "GRANT SET ON PARAMETER missing_variable TO missing", "42602"),
    ("GrantStmt", "REVOKE SET ON PARAMETER missing_variable FROM missing", "42704"),
    ("GrantStmt", "GRANT ALL ON PARAMETER foo.bar TO PUBLIC", "00000"),
    ("GrantStmt", "GRANT SET ON PARAMETER sort_mem TO PUBLIC", "00000"),
    ("GrantStmt", "REVOKE SET ON PARAMETER work_mem FROM PUBLIC", "00000"),
    ("GrantStmt", "GRANT SET ON PARAMETER role TO PUBLIC", "00000"),
]
# The expanded initial object and ACL cases, including the original
# exclusions, are replayed by check_initial_stock_actions_cli.py.
OUTSIDE = [
    "DROP FUNCTION abs(text)",
    "DROP FUNCTION pg_catalog.now()",
    "ALTER ROLE CURRENT_ROLE PASSWORD ''",
    "ALTER ROLE CURRENT_ROLE PASSWORD 'non-ascii-é'",
    "ALTER ROLE CURRENT_ROLE LOGIN PASSWORD 'untested'",
    "GRANT ALL ON TABLESPACE pg_default TO PUBLIC",
    "GRANT EXECUTE ON FUNCTION abs(bigint) TO PUBLIC",
    "GRANT SELECT (pronargs) ON pg_proc TO PUBLIC",
    "GRANT SELECT ON pg_proc,pg_attribute TO PUBLIC",
]
INITIAL = "5e94c2eda8e5ab92cd10f528230cbf1e2e43c0b73f0bf1ff606a66efa246eb74"
CONTROL_HASH = "1534e8d896758a58cf60b28bc9a1071cb3ca71e3787ff4080890af82897ef483"


NAME_CASES = [
    ("DROP OWNED BY CURRENT_ROLE", "2BP01"),
    ("REASSIGN OWNED BY CURRENT_ROLE TO CURRENT_ROLE", "2BP01"),
    ("COMMENT ON COLUMN witness_1 IS NULL", "42601"),
    ("COMMENT ON DATABASE witness_1 IS NULL", "00000"),
    ("ALTER ROLE CURRENT_ROLE PASSWORD 'value_1'", "00000"),
    ("ALTER ROLE CURRENT_ROLE ENCRYPTED PASSWORD 'value_1'", "00000"),
    ("DROP OWNED BY CURRENT_ROLE , CURRENT_ROLE", "2BP01"),
    ("DROP OWNED BY CURRENT_ROLE CASCADE", "2BP01"),
    ("DROP OWNED BY CURRENT_ROLE RESTRICT", "2BP01"),
    ("REASSIGN OWNED BY CURRENT_ROLE , CURRENT_ROLE TO CURRENT_ROLE", "2BP01"),
    ("REASSIGN OWNED BY CURRENT_ROLE TO CURRENT_USER", "2BP01"),
    ("REASSIGN OWNED BY CURRENT_ROLE TO SESSION_USER", "2BP01"),
    ("COMMENT ON COLUMN witness_1 IS 'value_1'", "42601"),
    ("COMMENT ON TABLESPACE witness_1 IS NULL", "42704"),
    ("COMMENT ON DATABASE witness_1 IS 'value_1'", "00000"),
    ("ALTER DEFAULT PRIVILEGES FOR ROLE CURRENT_ROLE FOR ROLE CURRENT_ROLE GRANT ALL ON TABLES TO CURRENT_ROLE", "42601"),
    ("ALTER DEFAULT PRIVILEGES GRANT ALL ( witness_1 ) ON TABLES TO CURRENT_ROLE", "0LP01"),
    ("ALTER DEFAULT PRIVILEGES GRANT ALL PRIVILEGES ( witness_1 ) ON TABLES TO CURRENT_ROLE", "0LP01"),
    ("ALTER DEFAULT PRIVILEGES REVOKE ALL ( witness_1 ) ON TABLES FROM CURRENT_ROLE", "0LP01"),
    ("ALTER DEFAULT PRIVILEGES REVOKE ALL PRIVILEGES ( witness_1 ) ON TABLES FROM CURRENT_ROLE", "0LP01"),
    ("ALTER DEFAULT PRIVILEGES REVOKE GRANT OPTION FOR ALL ( witness_1 ) ON TABLES FROM CURRENT_ROLE", "0LP01"),
    ("ALTER DEFAULT PRIVILEGES REVOKE GRANT OPTION FOR ALL PRIVILEGES ( witness_1 ) ON TABLES FROM CURRENT_ROLE", "0LP01"),
    ("DROP FUNCTION CURRENT_SCHEMA", "2BP01"),
    ("DROP FUNCTION LEFT", "2BP01"),
    ("DROP FUNCTION LIKE", "42725"),
    ("DROP FUNCTION OVERLAPS", "42725"),
    ("DROP FUNCTION RIGHT", "2BP01"),
    ("DROP OWNED BY pg_read_all_data", "2BP01"),
    ("DROP OWNED BY CURRENT_USER, absent_role", "42704"),
    ("REASSIGN OWNED BY SESSION_USER TO absent_role", "42704"),
    ("ALTER DEFAULT PRIVILEGES IN SCHEMA x IN SCHEMA y GRANT SELECT ON TABLES TO unknown_role", "42601"),
    ("ALTER DEFAULT PRIVILEGES GRANT SELECT (x) ON TABLES TO CURRENT_USER", "0LP01"),
    ("ALTER DEFAULT PRIVILEGES GRANT ALL (x) ON TABLES TO unknown_role", "42704"),
    ("COMMENT ON DATABASE absent_db IS 'missing'", "00000"),
    ("COMMENT ON COLUMN unqualified IS 'missing'", "42601"),
    ("DROP FUNCTION pg_catalog.length", "42725"),
    ("DROP FUNCTION IF EXISTS pg_catalog.abs", "42725"),
    ("DROP FUNCTION IF EXISTS pg_catalog.version", "2BP01"),
    ("ALTER ROLE CURRENT_USER PASSWORD 'sample_2'", "00000"),
    ("ALTER ROLE SESSION_USER ENCRYPTED PASSWORD 'sample_3'", "00000"),
]
NAME_HASH = "34e5ea501dc5845553bba46250effb4d1bdb62fc43594b2229e92cf5ed05cf6d"


def check_names(conn, pg):
    from check_routine_signature_types_cli import initial_routines
    initial_routines(pg, write=False)
    require(conn.execute("""
        SELECT current_user='sqlean_test' AND current_role=current_user AND current_user=session_user
            AND current_schemas(true)='{pg_catalog,public}'::name[]
            AND current_setting('allow_system_table_mods')='off'
            AND current_setting('password_encryption')='scram-sha-256'
            AND (SELECT oid=10 AND rolsuper FROM pg_roles WHERE rolname=current_user)
            AND NOT EXISTS (SELECT FROM pg_roles WHERE oid>=12000 OR rolname IN ('absent_role','unknown_role'))
            AND NOT EXISTS (SELECT FROM pg_event_trigger)
            AND NOT EXISTS (SELECT FROM pg_default_acl)
            AND NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
            AND (SELECT array_agg(datname ORDER BY datname)::text='{postgres,template0,template1}' FROM pg_database)
    """).fetchone() == (True,), "unexpected database, owner or privilege state")
    names = conn.execute("""
        SELECT proname, CASE WHEN bool_and(prokind='f' AND oid<12000)
            THEN CASE WHEN count(*)>1 THEN 'ambiguous' ELSE 'pinned' END ELSE 'outside' END
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace
        GROUP BY proname ORDER BY proname COLLATE "C"
    """).fetchall()
    source = (Path(__file__).resolve().parents[1] / "SQLean/InitialCatalog/Spec.lean").read_text()
    for key, category in [("otherRoutineNames", "outside"), ("overloadedFunctions", "ambiguous")]:
        text = source.split(f"private def {key} : List Name :=", 1)[1].split("\n\n", 1)[0]
        require(json.loads(text) == [n for n, k in names if k == category], ("changed routine cohort", key))
    require(len(names) == 2694 and all(kind in ("pinned", "ambiguous") for n, kind in names
            if n in ("left", "right", "current_schema", "abs", "version", "like", "overlaps", "length")),
            "unverified DROP FUNCTION targets")


def role_projection(conn, text):
    # Parse and describe only, never send Bind or Execute. The result is
    # deliberately compared only on the non-credential role projection.
    import psycopg
    import check_initial_roles_cli as roles
    before = roles.inventory(conn)
    for response in [conn.pgconn.prepare(b"", text.encode()), conn.pgconn.describe_prepared(b"")]:
        require(response.status == psycopg.pq.ExecStatus.COMMAND_OK, "role Parse/Describe failed")
    require(roles.inventory(conn) == before, "changed role state during Parse/Describe")
    actor, = (r for r in before["roleCatalog"]["entries"] if r["name"] == "sqlean_test")
    del actor["passwordFree"]
    return before


def native_name(conn, text):
    import psycopg
    if text.startswith("ALTER ROLE "):
        return "00000", role_projection(conn, text)
    notices = []

    def warning(diag):
        if diag.severity_nonlocalized == "WARNING":
            notices.append(diag.sqlstate)

    conn.add_notice_handler(warning)
    try:
        with conn.transaction(force_rollback=True):
            before = conn.execute("SELECT * FROM pg_shdescription ORDER BY classoid,objoid").fetchall()
            conn.execute(text, prepare=False)
            require(text.startswith("COMMENT ON DATABASE ") and notices == ["3D000"],
                    ("unexpected success or warning", text, notices))
            require(conn.execute("SELECT * FROM pg_shdescription ORDER BY classoid,objoid").fetchall() == before,
                    "database comment changed a description")
    except psycopg.Error as exc:
        return exc.sqlstate, None
    finally:
        conn.remove_notice_handler(warning)
    return "00000", notices


def name_controls(conn, pg, binary, explicit):
    from check_role_declarations_cli import comparable
    pairs = [(code, s, typed(binary, s)[1]) for s, code in NAME_CASES]
    require(len(pairs) == 40 and fingerprint(pairs) == NAME_HASH, "changed bootstrap name controls")
    check_names(conn, pg)
    for code, source, canonical in pairs:
        for text in (source, canonical):
            result, rendered = typed(binary, text)
            require(rendered == canonical, "wrong name rendering")
            supplied = typed(binary, text, explicit)[0]
            from check_initial_standalone_ddl_cli import previous as before_ddl
            supplied = before_ddl(supplied, result, text)
            if source.startswith("COMMENT ON COLUMN ") and code == "42601":
                require(supplied["status"] == "invalid" and supplied["diagnostic"]["code"] == "postgresql.42601",
                        ("unqualified column", text, supplied))
            elif source.startswith("COMMENT "):
                from check_object_visibility_cli import restore
                prior = restore(supplied, code)
                report = supplied["staticContract"]
                require(prior["status"] == "unsupported" and prior["diagnostic"]["code"] == "comment.catalog"
                        and report["kind"] == "comment-prerequisites" and report["resolution"] == "registration"
                        and report["warnIfAbsent"] == source.startswith("COMMENT ON DATABASE ")
                        and "outputCommentState" not in supplied, ("comment registration", text, supplied))
            elif source.startswith(("DROP OWNED BY ", "REASSIGN OWNED BY ")):
                from check_privilege_lookup_cli import restore
                restore(supplied, code)
            elif source.startswith("ALTER DEFAULT PRIVILEGES "):
                # A missing recipient can precede the disallowed column list.
                conflict = "scope" if code == "42601" else "privilege"
                require(supplied["status"] == "invalid" and
                        supplied["diagnostic"]["code"] == "default_privileges." + conflict and
                        supplied["staticContract"]["resolution"] == "template-refutation",
                        ("default privilege scope", text, supplied))
            elif source.startswith(("ALTER ROLE CURRENT_ROLE ", "ALTER ROLE CURRENT_USER ")):
                # Changing one's own password has a symbolic effect even when
                # the actor is unnamed. SESSION_USER still needs identity facts.
                require(supplied["status"] == "valid" and supplied["externalConditions"]
                        and supplied.get("roleAction") == {"kind": "setOwnPassword"}
                        and supplied["outputColumns"] == [] and "outputCatalog" not in supplied
                        and "outputRoleRegistration" not in supplied,
                        ("wrong self password action", text, supplied))
            elif source.startswith("DROP FUNCTION "):
                from check_role_routine_lookup_cli import restore
                require(restore(supplied, code)["diagnostic"]["code"] == "routine_drop.catalog",
                        ("name-only DROP", text, supplied))
            else:
                require(supplied["status"] == "unsupported", ("wrong name scope", text, supplied))
            actual, observed = native_name(conn, text)
            require(actual == code, ("wrong first native state", source, actual, code))
            if code != "00000":
                require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + code,
                        ("wrong first static state", text, result))
            elif source.startswith("ALTER ROLE "):
                require(result["status"] == "valid" and result["catalogUnchanged"] is False and
                        "outputCatalog" not in result and comparable(result["outputRoleRegistration"]) == observed,
                        "wrong projected role attributes")
            else:
                require(result["status"] == "valid" and result["skipped"] and result["catalogUnchanged"] and
                        observed == [result["warningSqlstate"]], ("missing database warning", result))
    check_names(conn, pg)


def check_missing_policy_target(binary, source, canonical, empty, target, supplied):
    """The complete table inventory can exclude success even if role lookup fails first."""
    from check_definition_prerequisites_cli import direct
    from check_rule_policy_targets_cli import inspect as check_policy_target

    pair = [(0, source, canonical)]
    check_policy_target(source, supplied, True, [target])
    direct(binary, empty, pair, [supplied])
    known = empty.with_name("policy-target.json")
    known.write_text(json.dumps({"tables": [{"name": target, "columns": []}]}))
    pending = typed(binary, source, known)[0]
    check_policy_target(source, pending, False, [target])
    direct(binary, known, pair, [pending])


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    pairs = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in CASES]
    require(fingerprint(pairs) == CONTROL_HASH, "changed access controls")
    approved = {q: node for node, s, c in pairs for q in (s, c)}
    with connection(args) as pg, TemporaryDirectory() as tmp:
        explicit = Path(tmp) / "schema.json"
        explicit.write_text('{"tables":[]}')
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            check_initial(conn)
            name_controls(conn, pg, args.binary, explicit)
            for (node, source, canonical), (_, _, code) in zip(pairs, CASES, strict=True):
                results = []
                for text in (source, canonical):
                    result, _ = typed(args.binary, text)
                    partial, _ = typed(args.binary, text, explicit)
                    from check_initial_standalone_ddl_cli import previous as before_ddl
                    partial = before_ddl(partial, result, text)
                    if node in FAMILIES["row-policy"] and code == "42704":
                        if text == source:
                            check_missing_policy_target(args.binary, source, canonical, explicit, "absent", partial)
                        else:
                            require(partial == typed(args.binary, source, explicit)[0], (text, partial))
                    elif node in FAMILIES["row-policy"] and code == "42501":
                        from check_system_protection_cli import confirm
                        confirm(partial)
                    elif node == "GrantStmt" and " ON TABLE missing " in source:
                        # A bad explicit grantor changes the native SQLSTATE.
                        # The same named table is required in both commands.
                        from check_privilege_targets_cli import missing, pending
                        missing(partial, ["missing"])
                        known = explicit.with_name("grant-target.json")
                        known.write_text(json.dumps({"tables": [{"name": "missing", "columns": []}]}))
                        pending(typed(args.binary, text, known)[0])
                    elif node == "GrantStmt" and code == "22003":
                        # The first large object OID overflows before any object lookup.
                        require(partial["status"] == "invalid" and partial["evidence"] == "none"
                                and partial["diagnostic"]["code"] == "postgresql.22003"
                                and "outputCatalog" not in partial, (text, partial))
                    elif node == "GrantStmt":
                        from check_initial_privilege_controls_cli import check_compact
                        check_compact(source, partial, code)
                        if text != source:
                            require(partial == typed(args.binary, source, explicit)[0],
                                    ("compact privilege rendering drift", source, text))
                    elif node in FAMILIES["object-owner"]:
                        from check_domain_production_pairs_cli import typed as batch
                        from check_object_transitions_cli import compare, witness
                        doc, = batch(args.binary, Path(tmp) / "owner.json", [text], dict(tables=[]))
                        require(partial == doc["static"], text)
                        observation = witness(conn, text, doc["ast"])
                        require(observation["initial"] == code, (text, observation))
                        compare(partial, observation, text)
                    elif node in FAMILIES["default-privileges"] | FAMILIES["bulk-ownership"]:
                        from check_privilege_lookup_cli import restore
                        restore(partial, code)
                        if code == "00000":
                            require(partial["privilegeLookup"]["after"]["rows"] ==
                                    result["outputInitialPrivileges"]["templates"], (source, partial, result))
                    else:
                        require(partial["status"] == "unsupported", (text, partial))
                    expected = "valid" if code == "00000" else "invalid"
                    require(result["status"] == expected and
                            (expected == "valid" or result["diagnostic"]["code"] == "postgresql." + code), result)
                    results.append(probe(conn, approved, text, result, code))
                require(results[0] == results[1], (node, source, results))
            check_initial(conn)
    # The new commands also receive native ACL and dependency checks in
    # check_initial_privilege_controls_cli.
    from check_initial_privilege_controls_cli import check_promoted
    for sql in OUTSIDE:
        if sql.startswith("ALTER ROLE "):
            from check_initial_standalone_ddl_cli import role_login
            fresh, canonical = typed(args.binary, sql)
            role_login(fresh)
            require(typed(args.binary, canonical)[0] == fresh, "role round trip")
        else:
            check_promoted(args.binary, sql)
    print(f"PASS: {len(CASES)} paired access commands, {len(NAME_CASES)} initial name controls and {len(OUTSIDE)} controls")


if __name__ == "__main__":
    main()
