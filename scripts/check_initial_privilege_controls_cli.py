#!/usr/bin/env python3
"""Check PostgreSQL 16.15 routine identities, privilege edits and operators.

A hash over both spellings and expectations is required before opening the
private postmaster. Every DDL command runs in its own rollback-only transaction.
No application SQL or assigned function is called.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_definitions_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import ROOT, require
from check_sql_polymorphic_families_cli import assurance


# The first nine entries are existing boundary cases. The remaining ones
# change arity, identity, grantee, operator, operand type or support function.
CASES = [
    ("DROP FUNCTION abs(text)", "42883"),
    ("DROP FUNCTION pg_catalog.now()", "2BP01"),
    ("GRANT ALL ON TABLESPACE pg_default TO PUBLIC", "00000"),
    ("GRANT EXECUTE ON FUNCTION abs(bigint) TO PUBLIC", "00000"),
    ("GRANT SELECT (pronargs) ON pg_proc TO PUBLIC", "00000"),
    ("GRANT SELECT ON pg_proc,pg_attribute TO PUBLIC", "00000"),
    ("CREATE AGGREGATE cmp(*) (sfunc=sum, stype=int)", "42883"),
    ("CREATE OPERATOR pg_catalog.+ (RIGHTARG=int8, FUNCTION=factorial)", "42723"),
    ("CREATE OPERATOR ### (LEFTARG=int8, RIGHTARG=int8, PROCEDURE=int8eq, NEGATOR = <>)", "00000"),
    ("DROP FUNCTION pg_catalog.abs(boolean)", "42883"),
    ("DROP FUNCTION pg_catalog.abs(integer,text)", "42883"),
    ("DROP FUNCTION abs()", "42883"),
    ("DROP FUNCTION abs", "42725"),
    ("DROP FUNCTION pg_catalog.abs(smallint)", "2BP01"),
    ("DROP FUNCTION now", "2BP01"),
    ("DROP FUNCTION IF EXISTS absent(), now()", "2BP01"),
    ("DROP FUNCTION IF EXISTS abs(boolean), abs(bigint)", "2BP01"),
    ("GRANT CREATE ON TABLESPACE pg_global TO pg_monitor", "00000"),
    ("GRANT CREATE ON TABLESPACE pg_default TO pg_read_all_data WITH GRANT OPTION", "00000"),
    ("GRANT ALL ON TABLESPACE pg_default TO PUBLIC WITH GRANT OPTION", "0LP01"),
    ("GRANT EXECUTE ON FUNCTION pg_catalog.abs(real), abs(integer), abs(smallint) TO pg_monitor", "00000"),
    ("GRANT EXECUTE ON FUNCTION pg_catalog.abs(double precision), abs(numeric) TO PUBLIC", "00000"),
    ("GRANT EXECUTE ON FUNCTION pg_catalog.abs(text) TO pg_monitor", "42883"),
    ("REVOKE EXECUTE ON FUNCTION abs(numeric) FROM PUBLIC", "00000"),
    ("GRANT SELECT (proname,pronargs,prorettype), UPDATE (prosrc) ON pg_catalog.pg_proc TO pg_read_all_data", "00000"),
    ("GRANT SELECT (attnum,attlen) ON pg_catalog.pg_attribute TO PUBLIC", "00000"),
    ("GRANT SELECT, REFERENCES ON pg_catalog.pg_proc, pg_attribute TO pg_read_all_data", "00000"),
    ("GRANT SELECT (description) ON pg_description TO pg_read_all_data", "00000"),
    ("REVOKE SELECT ON pg_proc,pg_attribute FROM PUBLIC", "00000"),
    ("CREATE AGGREGATE agg_test(*) (SFUNC=pg_catalog.sum, STYPE=bigint)", "42883"),
    ("CREATE AGGREGATE agg_test(*) (SFUNC=sum, STYPE=numeric)", "42883"),
    ("CREATE AGGREGATE agg_test(int) (SFUNC=sum, STYPE=int)", "42883"),
    ("CREATE OPERATOR pg_catalog.- (RIGHTARG=int2, FUNCTION=int2um)", "42723"),
    ("CREATE OPERATOR pg_catalog.@ (RIGHTARG=int4, FUNCTION=int4um)", "42723"),
    ("CREATE OPERATOR pg_catalog.~ (RIGHTARG=int8, FUNCTION=factorial)", "42723"),
    ("CREATE OPERATOR pg_catalog.+ (RIGHTARG=int8, FUNCTION=missing)", "42883"),
    ("CREATE OPERATOR pg_catalog.+ (RIGHTARG=int4, FUNCTION=factorial)", "42883"),
    ("CREATE OPERATOR ### (LEFTARG=int8, RIGHTARG=int8, PROCEDURE=int8ne, NEGATOR = =)", "00000"),
    ("CREATE OPERATOR ### (LEFTARG=int8, RIGHTARG=int8, FUNCTION=int8gt, NEGATOR = <=)", "00000"),
    ("CREATE OPERATOR ### (LEFTARG=int8, RIGHTARG=int8, FUNCTION=int8lt, NEGATOR = >=)", "00000"),
    ("CREATE OPERATOR ### (LEFTARG=int4, RIGHTARG=int4, FUNCTION=int4eq, NEGATOR = <>)", "00000"),
    ("CREATE OPERATOR ### (LEFTARG=int8, RIGHTARG=int8, PROCEDURE=int8eq, NEGATOR = OPERATOR(pg_catalog.<>))", "00000"),
]

REVIEWED = "5e5597095aca971ac74f68612d8a9870def8b615720436c18f24003920b2a555"
NATIVE = "fd60d69f21846d4f8d3b5512ef1097fc0f948f64c5890f333979b13827dcf65a"
METADATA = "061fd551a9848e603e9b6a7686f5a09b6afd41f5d6f9d6ee75918825afe3d79f"


# The same stock commands have a conditional effect when only tables
# are supplied. Pin the slots independently of the initial ACL replay.
OWNER_ACTIONS = {
    "GRANT ALL ON DATABASE postgres TO PUBLIC":
        ("grant", ("postgres",), ("create", "connect", "temporary"), None),
    "GRANT CONNECT, TEMPORARY ON DATABASE postgres TO PUBLIC":
        ("grant", ("postgres",), ("connect", "temporary"), None),
    "GRANT ALL ON DATABASE absent TO missing":
        ("grant", ("absent",), ("create", "connect", "temporary"), "missing"),
    "GRANT ALL ON SCHEMA public TO PUBLIC":
        ("grant", ("public",), ("usage", "create"), None),
    "GRANT USAGE ON LANGUAGE sql,plpgsql TO PUBLIC":
        ("grant", ("sql", "plpgsql"), ("usage",), None),
    "REVOKE USAGE ON LANGUAGE sql, plpgsql FROM PUBLIC":
        ("revoke", ("sql", "plpgsql"), ("usage",), None),
    "REVOKE USAGE ON LANGUAGE sql FROM PUBLIC":
        ("revoke", ("sql",), ("usage",), None),
    "GRANT ALL ON TABLESPACE pg_default TO PUBLIC":
        ("grant", ("pg_default",), ("create",), None),
    "GRANT CREATE ON TABLESPACE pg_global TO pg_monitor":
        ("grant", ("pg_global",), ("create",), "pg_monitor"),
    "GRANT CREATE ON TABLESPACE pg_default TO pg_read_all_data WITH GRANT OPTION":
        ("grantWithOption", ("pg_default",), ("create",), "pg_read_all_data"),
}


# Bind every overload in order, including the requests whose lookup fails
# in the separate initial database. These controls all have one argument.
FUNCTION_EDITS = {
    "GRANT EXECUTE ON FUNCTION abs(integer) TO PUBLIC": [("abs", "INTEGER")],
    "GRANT EXECUTE ON FUNCTION pg_catalog.abs(int) TO CURRENT_ROLE": [("pg_catalog.abs", "INTEGER")],
    "REVOKE EXECUTE ON FUNCTION pg_catalog.abs(int) FROM PUBLIC": [("pg_catalog.abs", "INTEGER")],
    "GRANT EXECUTE ON FUNCTION absent(int) TO missing": [("absent", "INTEGER")],
    "GRANT EXECUTE ON FUNCTION absent.f(missing_type) TO missing": [("absent.f", '"missing_type"')],
    "GRANT EXECUTE ON FUNCTION absent.f(int) TO missing": [("absent.f", "INTEGER")],
    "REVOKE ALL ON FUNCTION int8(integer) FROM PUBLIC": [("int8", "INTEGER")],
    "GRANT EXECUTE ON FUNCTION pg_log_backend_memory_contexts(int) TO PUBLIC":
        [("pg_log_backend_memory_contexts", "INTEGER")],
    "GRANT EXECUTE ON FUNCTION abs(bigint) TO PUBLIC": [("abs", "BIGINT")],
    "GRANT EXECUTE ON FUNCTION pg_catalog.abs(real), abs(integer), abs(smallint) TO pg_monitor":
        [("pg_catalog.abs", "REAL"), ("abs", "INTEGER"), ("abs", "SMALLINT")],
    "GRANT EXECUTE ON FUNCTION pg_catalog.abs(double precision), abs(numeric) TO PUBLIC":
        [("pg_catalog.abs", "DOUBLE PRECISION"), ("abs", "NUMERIC")],
    "GRANT EXECUTE ON FUNCTION pg_catalog.abs(text) TO pg_monitor": [("pg_catalog.abs", "TEXT")],
    "REVOKE EXECUTE ON FUNCTION abs(numeric) FROM PUBLIC": [("abs", "NUMERIC")],
}
PARAMETER_EDITS = {
    "GRANT SET ON PARAMETER trace_sort TO PUBLIC": "trace_sort",
    "GRANT SET ON PARAMETER trace_sort TO CURRENT_USER": "trace_sort",
    "GRANT SET ON PARAMETER missing_variable TO missing": "missing_variable",
    "REVOKE SET ON PARAMETER missing_variable FROM missing": "missing_variable",
    "GRANT ALL ON PARAMETER foo.bar TO PUBLIC": "foo.bar",
    "GRANT SET ON PARAMETER sort_mem TO PUBLIC": "sort_mem",
    "REVOKE SET ON PARAMETER work_mem FROM PUBLIC": "work_mem",
    "GRANT SET ON PARAMETER role TO PUBLIC": "role",
}


def check_extended(sql, supplied, target, binding, defaults, rights):
    from check_extended_privileges_cli import PROFILE
    role = sql.split()[-1]
    recipient = role if role in {"PUBLIC", "CURRENT_ROLE", "CURRENT_USER"} else {"name": role}
    operation = "remove" if sql.startswith("REVOKE ") else "add-preserving-option"
    effect = dict(binding=binding, operation=operation, ownerDefaults=defaults,
                  slots=[dict(grantee=recipient, privilege=p) for p in rights])
    plan = supplied["staticContract"]
    require(supplied["status"] == plan["status"] == "valid" and supplied["profile"] == PROFILE and
            supplied["evidence"] == "declarative-derivation" and supplied["outputColumns"] == [] and
            not {"outputRoutineDropState", "outputExtendedPrivilegeState", "diagnostic"} & supplied.keys() and
            plan["kind"] == "extended-privilege-prerequisites" and plan["resolution"] == "conditional-owner-edit" and
            plan["conditions"] == supplied["externalConditions"] and len(plan["conditions"]) == 3 and
            plan["obligations"] == [dict(field="routineDropState", type="RoutineDropContract.State"),
                                    dict(field="extendedPrivilegeState", type="ExtendedPrivilegeContract.State")] and
            plan["target"] == target and plan["grantees"] == [recipient] and plan["grantor"] is None and
            plan["effect"] == effect, (sql, supplied, effect))


def check_compact(sql, supplied, state="00000"):
    from check_direct_acl_actions_cli import check_action
    if sql in FUNCTION_EDITS:
        refs = FUNCTION_EDITS[sql]
        target = dict(catalog="pg_proc", kind="FUNCTION",
                      routines=[dict(path=n.split("."), arity=1) for n, _ in refs])
        binding = dict(defaultPublicExecute=True, inputTypes=[[arg] for _, arg in refs])
        return check_extended(sql, supplied, target, binding, ["EXECUTE"], ["EXECUTE"])
    if sql in PARAMETER_EDITS:
        name = PARAMETER_EDITS[sql]
        target = dict(catalog="pg_parameter_acl", paths=[name.split(".")], customNames=["." in name])
        binding = dict(beforeAlias=[name], skipAbsentOnRevoke=True, removeWhenDefault=True)
        defaults = ["SET", "ALTER SYSTEM"]
        return check_extended(sql, supplied, target, binding, defaults,
                              defaults if sql.startswith("GRANT ALL ") else ["SET"])
    if sql == "GRANT SELECT ON LARGE OBJECT 1234 TO PUBLIC":
        target = dict(catalog="pg_largeobject", oids=["1234"])
        return check_extended(sql, supplied, target, dict(objectIds=[1234]), ["SELECT", "UPDATE"], ["SELECT"])
    if sql not in OWNER_ACTIONS:
        if sql.startswith(("GRANT ", "REVOKE ")):
            from check_privilege_lookup_cli import restore
            restore(supplied, state)
        elif sql in {"DROP FUNCTION abs", "DROP FUNCTION now"}:
            from check_role_routine_lookup_cli import restore
            prior = restore(supplied, state)
            require(prior["diagnostic"]["code"] == "routine_drop.catalog", (sql, prior))
        elif sql.startswith("DROP FUNCTION ") and dict(CASES).get(sql) == "42883":
            require(supplied["status"] == "invalid" and supplied["diagnostic"]["code"] == "postgresql.42883"
                    and supplied["externalConditions"] and supplied["refutation"] == "initial-catalog"
                    and supplied["priorDiagnostic"]["code"] == "call_environment"
                    and supplied["staticContract"], (sql, supplied))
        elif sql.startswith("DROP FUNCTION ") and dict(CASES).get(sql) == "2BP01":
            from check_initial_standalone_objects_cli import restore as prior_object
            prior = prior_object(supplied, "2BP01")
            require(prior["diagnostic"]["code"] in ("routine_drop.catalog", "call_environment"), (sql, prior))
        else:
            require(supplied["status"] == "unsupported", (sql, supplied))
        return
    check_action(supplied)
    operation, names, privileges, grantee = OWNER_ACTIONS[sql]
    action = supplied["staticContract"]["action"]
    slots = [dict(name=n, privilege=p, grantee=grantee) for n in names for p in privileges]
    require(action["onSuccess"] == operation and action["slots"] == slots, (sql, action))


def check_promoted(binary, sql):
    code = dict(CASES[:9])[sql]
    model, canonical = typed(binary, sql)
    replay, rendered = typed(binary, canonical)
    require(model == replay and canonical == rendered, (sql, model, replay))
    require(model["status"] == ("valid" if code == "00000" else "invalid") and
            model.get("diagnostic", {}).get("code", "postgresql.00000") == "postgresql." + code,
            (sql, code, model))


def metadata(conn):
    routines = conn.execute("""
        SELECT oid,proname,proargtypes::text,prorettype::int,prokind,proretset,
               provariadic::int,pronargdefaults,proowner::int,proacl IS NULL
        FROM pg_proc WHERE pronamespace=11 AND proname IN ('abs','now','sum') ORDER BY oid
    """).fetchall()
    operators = conn.execute("""
        SELECT oid,oprname,oprleft::int,oprright::int,oprresult::int,
               oprcode::oid::int,oprnegate::int,oprcom::int
        FROM pg_operator WHERE oprnamespace=11 AND oprright IN (20,21,23)
          AND (oprleft=0 OR (oprleft=oprright AND oprname IN ('=','<>','<','>','<=','>=')))
        ORDER BY oid
    """).fetchall()
    columns = conn.execute("""
        SELECT c.relname,a.attnum,a.attname,a.attacl IS NULL FROM pg_attribute a
        JOIN pg_class c ON c.oid=a.attrelid WHERE c.relnamespace=11 AND a.attnum>0 AND NOT a.attisdropped
          AND c.relname IN ('pg_proc','pg_attribute','pg_authid','pg_description') ORDER BY c.oid,a.attnum
    """).fetchall()
    require(all(row[3] for row in columns), "expected no preexisting column grants")
    source = (ROOT / "SQLean/InitialCatalog/Access.lean").read_text()
    projection = source.split("def stockColumns : List (Name × List Name) :=", 1)[1].split("\n\n", 1)[0]
    expected = json.loads(projection.replace("(", "[").replace(")", "]"))
    actual = {}
    for name, _, field, _ in columns:
        actual.setdefault(name, []).append(field)
    require(expected == [[k, actual[k]] for k in sorted(actual)], "stale stock privilege fields")
    return routines, operators, columns


def snapshot(conn):
    from check_initial_access_cli import rights
    # Include unaffected rows in the projection. Default ACLs (null proacl
    # and spcacl) carry exactly the implicit owner and PUBLIC entries.
    inventory = conn.execute("""
        WITH objects(kind, name, col, owner, acl) AS (
          SELECT 'table', relname::text, NULL::text, relowner, coalesce(relacl,acldefault('r',relowner))
          FROM pg_class WHERE relnamespace=11 AND relname IN ('pg_proc','pg_attribute','pg_authid','pg_description')
          UNION ALL SELECT 'table', c.relname, a.attname, c.relowner, a.attacl FROM pg_attribute a
          JOIN pg_class c ON c.oid=a.attrelid WHERE c.relnamespace=11 AND a.attacl IS NOT NULL
            AND c.relname IN ('pg_proc','pg_attribute','pg_authid','pg_description')
          UNION ALL SELECT 'tablespace', spcname, NULL, spcowner, coalesce(spcacl,acldefault('t',spcowner))
          FROM pg_tablespace
          UNION ALL SELECT 'routine', oid::text, NULL, proowner, coalesce(proacl,acldefault('f',proowner))
          FROM pg_proc WHERE pronamespace=11 AND proname='abs'
        )
        SELECT kind,name,col,pg_get_userbyid(owner),pg_get_userbyid(g.grantor),
               CASE WHEN g.grantee<>0 THEN pg_get_userbyid(g.grantee) END,
               lower(g.privilege_type),g.is_grantable
        FROM objects LEFT JOIN LATERAL aclexplode(acl) g ON true
    """)
    result = {}
    for kind, name, col, owner, grantor, grantee, right, option in inventory:
        rights(result.setdefault((kind, name, col, owner), []), owner, grantor, grantee, right, option)
    return result


def observe(conn, text):
    import psycopg
    from check_initial_access_cli import normalized
    from check_initial_operator_ddl_cli import observe as operator
    require(";" not in text.removesuffix(";"), "multiple statements")
    if text.startswith("CREATE "):
        return operator(conn, text)
    require(text.startswith(("GRANT ", "REVOKE ", "DROP FUNCTION ")), text)
    with conn.transaction(force_rollback=True):
        conn.execute("SET LOCAL statement_timeout='3s'")
        try:
            conn.execute(text, prepare=False)
        except psycopg.Error as exc:
            return exc.sqlstate, exc.diag.source_function, None
        require(not text.startswith("DROP "), ("unexpected deletion", text))
        return "00000", None, normalized(snapshot(conn))


def compare(before, observation, text, model, checked):
    from check_initial_access_cli import project
    from check_initial_operator_ddl_cli import check as operator
    state, _, effect = observation
    if text.startswith("CREATE "):
        operator(model, observation, text, checked)
        return
    require(model["assurance"] == ("executable" if checked else "declarative"), (text, model))
    if state != "00000":
        require(model["status"] == ("rejected" if checked else "invalid") and
                model["diagnostic"]["code"] == "postgresql." + state and model["evidence"] == "none"
                and "outputInitialPrivileges" not in model, (text, state, model))
        return
    require(model["status"] == ("checked" if checked else "valid") and
            model["evidence"] == ("checker-acceptance" if checked else "declarative-derivation")
            and model["externalConditions"], (text, model))
    changes = model["outputInitialPrivileges"]
    require(changes["rows"] and project(before, changes) == (effect, []), (text, changes, effect))


def replay(bins, pairs):
    from check_initial_operator_ddl_cli import verify_snapshot
    from check_initial_stock_actions_cli import stock
    require(digest(encoded(pairs)) == REVIEWED, "unreviewed command, rendering or SQLSTATE")
    with local_cluster(bins) as conn:
        stock(conn)
        verify_snapshot(conn)
        facts = metadata(conn)
        require(digest(encoded(facts)) == METADATA, ("catalog drift", digest(encoded(facts))))
        before = snapshot(conn)
        records = []
        for query, canonical, state in pairs:
            first, second = (observe(conn, text) for text in (query, canonical))
            require(first == second and first[0] == state, (query, first, second, state))
            records.append(first)
        stock(conn)
        verify_snapshot(conn)
        require(snapshot(conn) == before and metadata(conn) == facts, "catalog state escaped rollback")
    require(digest(encoded(records)) == NATIVE, ("native outcomes changed", digest(encoded(records))))
    return before, records, list(map(len, facts))


def check(binary, bins, empty):
    pairs = [(sql, typed(binary, sql)[1], code) for sql, code in CASES]
    require(len(set(q for q, _, _ in pairs)) == len(pairs), "duplicate input")
    before, observations, fact_sizes = replay(bins, pairs)
    empty.write_text('{"tables":[]}')
    for (sql, canonical, _), record in zip(pairs, observations, strict=True):
        first, stable = typed(binary, sql)
        for text in (sql, canonical):
            current, rendered = typed(binary, text)
            require(stable == canonical == rendered and first == current, text)
            supplied = typed(binary, text, empty)[0]
            if sql.startswith(("CREATE AGGREGATE ", "CREATE OPERATOR ")):
                from check_standalone_definitions_cli import inspect
                state, _, op = record
                inspect(supplied, dict(state=state, effect=dict(operator=op) if op else None))
            else:
                check_compact(sql, supplied, dict(CASES)[sql])
            for tier in ("contract", "checked"):
                result = assurance(binary, text, tier)
                if tier == "contract":
                    require(result == current, (text, current, result))
                compare(before, record, text, result, tier == "checked")
    return dict(pairs=len(pairs), native_sha256=NATIVE, reviewed_sha256=REVIEWED,
                inventory_sizes=fact_sizes, metadata_sha256=METADATA,
                states=dict(Counter(code for _, _, code in pairs)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    binary_sha = digest(args.binary.read_bytes())
    with TemporaryDirectory() as tmp:
        receipt = check(args.binary, args.local_bin, Path(tmp) / "empty.json")
    require(binary_sha == digest(args.binary.read_bytes()), "binary changed during replay")
    print(json.dumps(dict(binary_sha256=binary_sha, **receipt), sort_keys=True))


if __name__ == "__main__":
    main()
