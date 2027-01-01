#!/usr/bin/env python3
"""Compare compact privilege edits with stored PostgreSQL 16.15 ACLs."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_extended_privilege_pairs_cli import compare, compile_parameter_fixture, scalar
from check_extended_privileges_cli import PARAMS, PROFILE, observations, parameter_rows
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import ROLES, catalog_row
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus
from check_stock_call_inputs_cli import ids

REVIEWED = ids("""
    11324 11326-11332 11371-11382 11387 11403-11425 11458-11461 11518 11520-11521
    11529-11540 11553 11585-11586 11590 15021-15022 15025-15043 15057-15072 15077
    15080-15081 15090-15100 15119-15122 15124-15126
""")
REFUTED = {11518, 11585, 11586, 11590}
PAIRS = "f2018f94df8f81a3acdaecdabb30c7d451071336fd3e6a1cc3bff6f5ba8e5bc6"
TREES = "9198700c4e237f7b064ff4629fdc863269d6fcb18c271729f0b4dfec0a6b16ea"
PRIOR = "8352a5cd604a5e68fb35327510862adaad25c9872a2a28cb14fc13eea427b986"
NATIVE = "9150a8d84e921bd9bbd4743073f983e750472f9615f928f7e5f9ad08a2d39db2"
CURRENT = "bd94bf794437780d222b2a906f980e081d3c84fd646d5911f708e0d7fafa0810"

DEFAULTS = {"routines": ["EXECUTE"], "routinesInSchemas": ["EXECUTE"],
            "parameters": ["SET", "ALTER SYSTEM"], "largeObjects": ["SELECT", "UPDATE"]}
TYPES = {"int": "INTEGER", "bigInt": "BIGINT", "bool": "BOOLEAN", "text": "TEXT"}
TYPE_IDS = {"INTEGER": 23, "BIGINT": 20, "BOOLEAN": 16, "TEXT": 25, '"int2"': 21,
            '"int8"': 20, '"bool"': 16, '"pg_lsn"': 3220, '"regclass"': 2205}
ROLE = {"currentRole": "CURRENT_ROLE", "currentUser": "CURRENT_USER", "sessionUser": "SESSION_USER",
        "publicRole": "PUBLIC"}


def changed():
    texts = corpus()
    return {texts[i]: ("invalid", "extended_privilege.mask") if i in REFUTED else ("valid", None)
            for i in REVIEWED}


def argument(arg):
    name = arg["type"]["named"]["type"]["base"]["name"]
    if isinstance(name, str):
        return TYPES[name]
    require(name["named"]["schema"] is None, name)
    return '"' + name["named"]["identifier"] + '"'


def effect(cmd):
    kind, body = next(iter(cmd["targets"].items()))
    action, flags = next(iter(cmd["edit"].items()))
    if action == "grant":
        op = "add-with-option" if flags["grantOption"] else "add-preserving-option"
    else:
        op = "clear-option" if flags["optionOnly"] else "remove"
    if kind == "routines":
        types = [None if t["arguments"] is None else [argument(a) for a in t["arguments"]] for t in body["targets"]]
        binding = dict(inputTypes=types, defaultPublicExecute=True)
    elif kind == "routinesInSchemas":
        binding = dict(expandAll=True, defaultPublicExecute=True)
    elif kind == "parameters":
        binding = dict(beforeAlias=[".".join(p).lower() for p in body["paths"]],
                       skipAbsentOnRevoke=True, removeWhenDefault=True)
    else:
        # The grammar already canonicalizes integer tokens. Longer spellings
        # admitted by oidin use unsigned base-zero conversion.
        def oid(token):
            octal = token.lstrip("+-").startswith("0") and token.lstrip("+-").isdigit()
            return int(token, 8 if octal else 0) % (2 ** 32)
        binding = dict(objectIds=[oid(n) for n in body["oids"]])
    roles = [g["named"] if isinstance(g, dict) else ROLE[g] for g in cmd["grantees"]]
    rights = DEFAULTS[kind]
    if "listed" in cmd["privileges"]:
        rights = list(dict.fromkeys(x["name"].upper() for x in cmd["privileges"]["listed"]["privileges"]))
    if set(rights) - set(DEFAULTS[kind]):
        return None
    return dict(operation=op, binding=binding, ownerDefaults=DEFAULTS[kind],
                slots=[dict(grantee=g, privilege=n) for g in roles for n in rights])


def inspect(i, row, cmd, expected):
    plan = row["staticContract"]
    require(row["profile"] == PROFILE and plan["kind"] == "extended-privilege-prerequisites" and
            plan["obligations"] == [dict(field="routineDropState", type="RoutineDropContract.State"),
                                    dict(field="extendedPrivilegeState", type="ExtendedPrivilegeContract.State")] and
            not {"outputRoutineDropState", "outputExtendedPrivilegeState", "catalogUnchanged"} & row.keys(), (i, row))
    if expected is None:
        require(row["status"] == plan["status"] == "invalid" and code(row) == "extended_privilege.mask" and
                plan["resolution"] == "privilege-refutation" and plan["maskError"] == "0LP01" and
                plan["allowed"] == DEFAULTS[next(iter(cmd["targets"]))] and
                row["refutation"] == "extended-privilege-mask" and "effect" not in plan, (i, row))
    else:
        require(row["status"] == plan["status"] == "valid" and row["evidence"] == "declarative-derivation" and
                row["externalConditions"] == plan["conditions"] and len(plan["conditions"]) == 3 and
                row["outputColumns"] == row["outputCollations"] == [] and "diagnostic" not in row and
                plan["resolution"] == "conditional-owner-edit" and plan["effect"] == expected, (i, row, expected))


def reviewed(args, path):
    texts = corpus()
    queries = [texts[i] for i in REVIEWED]
    docs = typed(args.binary, path, queries, EMPTY)
    forms, reports = paired(args.binary, path, EMPTY, queries)
    pairs = list(zip(REVIEWED, queries, forms, strict=True))
    require(len(pairs) == 125 and digest(pairs) == PAIRS and digest([x["ast"] for x in docs]) == TREES,
            "reviewed inputs, canonical forms or ASTs changed")
    require(reports == [d["static"] for d in docs], "replay drift")
    commands = [doc["ast"]["extendedPrivileges"]["command"] for doc in docs]
    for i, cmd, row in zip(REVIEWED, commands, reports, strict=True):
        expected = effect(cmd)
        require((expected is None) == (i in REFUTED), i)
        if args.baseline:
            require(row["status"] == "unsupported" and code(row) == "extended_privilege.catalog", (i, row))
        else:
            inspect(i, row, cmd, expected)
    print("reports", digest(reports), flush=True)
    require(digest(reports) == (PRIOR if args.baseline else CURRENT), "compact report drift")
    if not args.baseline:
        direct(args.binary, path, pairs, reports)
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), queries)[1] == reports,
            "raw mode changed compact results")
    return pairs, commands, reports


def target_names(commands):
    routines, recipients, objects = {}, set(), set()
    for cmd in commands:
        recipients.update(r["named"]["name"] for r in cmd["grantees"] if isinstance(r, dict))
        kind, body = next(iter(cmd["targets"].items()))
        if kind == "routines":
            for t in body["targets"]:
                path = tuple(t["path"])
                args = tuple(argument(a) for a in t["arguments"] or [])
                routines[(path, args)] = body["kind"]
        elif kind == "largeObjects":
            objects.update(int(x) for x in body["oids"])
    return routines, sorted(recipients), sorted(objects)


def install(db, commands):
    from psycopg import sql
    routines, recipients, objects = target_names(commands)
    for role in recipients:
        db.execute(sql.SQL("CREATE ROLE {} NOLOGIN").format(sql.Identifier(role)))
    db.execute("""CREATE SCHEMA s; CREATE SCHEMA testns;
                  CREATE FUNCTION testns.f() RETURNS int RETURN 1;
                  CREATE AGGREGATE testns.agg(int) (SFUNC=int4pl, STYPE=int);
                  CREATE PROCEDURE testns.p() LANGUAGE SQL AS 'SELECT 1'""")
    for (path, args), kind in routines.items():
        name = path[-1]
        if name in ("int8", "pg_log_backend_memory_contexts", "priv_testproc1"):
            continue
        require(set(args) <= TYPE_IDS.keys(), (path, args))
        ref = sql.SQL("{}({})").format(sql.Identifier(*path), sql.SQL(",").join(sql.SQL(a) for a in args))
        if kind == "procedure":
            db.execute(sql.SQL("CREATE PROCEDURE {} LANGUAGE SQL AS 'SELECT 1'").format(ref))
        elif name == "priv_testagg1":
            db.execute(sql.SQL("CREATE AGGREGATE {} (SFUNC=int4pl,STYPE=int)").format(ref))
        else:
            db.execute(sql.SQL("CREATE FUNCTION {} RETURNS int RETURN 1").format(ref))
    db.execute("CREATE PROCEDURE priv_testproc1(int) LANGUAGE SQL AS 'SELECT 1'")
    for oid in objects:
        db.execute("SELECT lo_create(%s::oid)", (oid,))


OBJECTS = 'SELECT json_agg(obj) FROM (' + ' UNION ALL '.join([
    catalog_row("pg_namespace", "nspname", "nspowner", "nspname IN ('s','testns','public','pg_catalog')"),
    catalog_row("pg_type", "typname", "typowner", "o.oid IN (16,20,21,23,25,2205,3220)",
                ns="typnamespace", kind="typtype"),
    catalog_row("pg_proc", "proname", "proowner",
                "pronamespace IN ('public'::regnamespace,to_regnamespace('s'),to_regnamespace('testns')) "
                "OR (pronamespace='pg_catalog'::regnamespace AND proname IN ('int8','pg_log_backend_memory_contexts'))",
                ns="pronamespace", kind="prokind", args="proargtypes::oid[]", acl="proacl"),
    catalog_row("pg_largeobject_metadata", "o.oid::text", "lomowner", "true", acl="lomacl"),
]) + ') q'


def snapshot(db, commands):
    routines, _, objects = target_names(commands)
    rows = scalar(db, OBJECTS)
    owners = scalar(db, """SELECT json_build_object('database',current_database(),'actor',current_user,
        'sessionUser',session_user,'roles',(""" + ROLES.replace('ACTOR', 'current_user') + """),
        'searchPath',current_schemas(true),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')))""")
    require(owners["searchPath"] == ["pg_catalog", "public"] and scalar(db, "SELECT pg_my_temp_schema()=0"),
            "unexpected routine search path")
    oids = [o["oid"] for o in rows if o["catalog"] == "pg_proc"]
    args = db.execute("SELECT oid,coalesce(proallargtypes,proargtypes::oid[]) FROM pg_proc WHERE oid=ANY(%s::oid[])",
                      (oids,)).fetchall()
    names = dict(owners=dict(owners, objects=rows), relations=[], members=[],
                 signatures=[dict(oid=oid, allArgs=types) for oid, types in args])
    graph = dict(names=names, columns=[], temporarySchema=None, additional=[], dependencies=[], closed=[], pinned=[])
    registry = dict(bootstrap=scalar(db, "SELECT rolname FROM pg_roles WHERE oid=10"),
                    knownParameters=scalar(db, "SELECT json_agg(name ORDER BY name) FROM pg_settings"),
                    parameterAliases=[], parameterAcls=scalar(db, PARAMS),
                    closedRoutineNames=sorted({path[-1] for path, args in routines}),
                    completeRoutineSchemas=["testns"], closedLargeObjects=objects)
    return dict(tables=[], routineDropState=graph, extendedPrivilegeState=registry)


def native(db, text):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            return "00000", observations(scalar(db, OBJECTS)), parameter_rows(scalar(db, PARAMS))
    except psycopg.Error as exc:
        return exc.sqlstate, None, None


def identities(rows):
    # User object OIDs change across installations. Retain the signature instead.
    return {(o["catalog"], o["oid"]): (o["catalog"], o["schema"] or "", o["name"], tuple(o["args"]))
            for o in rows if o["catalog"] in ("pg_proc", "pg_largeobject")}


def stored(index, objects, params):
    result = {index[(cat, oid)]: acl for cat, oid, acl in objects}
    result.update({("pg_parameter_acl", "", name, ()): acl for name, acl in params})
    return result


def resolve(owners, target, binding):
    catalog = target["catalog"]
    if catalog == "pg_parameter_acl":
        return [(catalog, "", name, ()) for name in binding["beforeAlias"]]
    if catalog == "pg_largeobject":
        return [(catalog, "", str(oid), ()) for oid in binding["objectIds"]]
    routines = [o for o in owners["objects"] if o["catalog"] == "pg_proc" and
                (target["kind"] == "ROUTINE" or (target["kind"] == "PROCEDURE") == (o["kind"] == "p"))]
    if "schemas" in target:
        selected = [o for o in routines if o["schema"] in target["schemas"]]
    else:
        selected = []
        for arg, types in zip(target["routines"], binding["inputTypes"], strict=True):
            path = arg["path"]
            schemas = path[:-1] or owners["searchPath"]
            matches = [o for o in routines if o["name"] == path[-1] and o["schema"] in schemas and
                       (types is None or o["args"] == [TYPE_IDS[t] for t in types])]
            require(len(matches) == 1, ("fixture overload", path, types, len(matches)))
            selected.extend(matches)
    return list(identities(selected).values())


def apply_action(owners, prior, target, action):
    result = dict(prior)
    actor = owners["actor"]
    binding = action["binding"]
    for key in resolve(owners, target, binding):
        param = key[0] == "pg_parameter_acl"
        if param and key not in result and action["operation"] in ("remove", "clear-option"):
            continue
        # Each target in these fixtures is owned by the bootstrap user.
        default = [(actor, actor, n, False) for n in action["ownerDefaults"]]
        if binding.get("defaultPublicExecute"):
            default.append((actor, "", "EXECUTE", False))
        explicit = result.get(key)
        acl = {(g, r, p): w for g, r, p, w in (default if explicit is None else explicit)}
        for slot in action["slots"]:
            role = slot["grantee"]
            if isinstance(role, dict):
                user = role["name"]
            elif role == "PUBLIC":
                user = ""
            else:
                user = owners["sessionUser"] if role == "SESSION_USER" else actor
            address = (actor, user, slot["privilege"])
            if action["operation"] == "remove":
                acl.pop(address, None)
            elif action["operation"] == "clear-option":
                if address in acl:
                    acl[address] = False
            elif action["operation"] == "add-with-option":
                acl[address] = True
            else:
                acl.setdefault(address, False)
        after = sorted((*a, w) for a, w in acl.items())
        if param and after == sorted(default):
            result.pop(key, None)
        else:
            result[key] = after
    return result


def replay(args, db, path, pairs, commands, compact, label):
    env = snapshot(db, commands)
    owners = env["routineDropState"]["names"]["owners"]
    rows = owners["objects"]
    index = identities(rows)
    before = stored(index, observations(rows), parameter_rows(env["extendedPrivilegeState"]["parameterAcls"]))
    forms, reports = paired(args.binary, path, env, [s for _, s, _ in pairs])
    results = []
    for (i, q, canonical), form, cmd, preview, row in zip(pairs, forms, commands, compact, reports, strict=True):
        require(form == canonical and "staticContract" not in row, ("supplied-state precedence", i))
        observed = native(db, q)
        require(native(db, form) == observed, (label, i, "native drift"))
        compare(row, observed, (label, i, q))
        state, objects, params = observed
        edits = []
        if state == "00000":
            plan = preview["staticContract"]
            after = stored(index, objects, params)
            action = effect(cmd) if args.baseline else plan["effect"]
            predicted = apply_action(owners, before, plan["target"], action)
            require(predicted == after, ("slot edits", label, i, q,
                    [k for k in predicted.keys() | after.keys() if predicted.get(k) != after.get(k)]))
            for k in sorted(before.keys() | after.keys()):
                if before.get(k) != after.get(k):
                    edits.append(dict(target=k, before=before.get(k), after=after.get(k)))
        results.append(dict(sqlstate=state, edits=edits))
    return results


ABSENT_TARGET = [
    "GRANT EXECUTE ON FUNCTION priv_testfunc1(int) TO PUBLIC WITH GRANT OPTION",
    "GRANT EXECUTE ON FUNCTION priv_testfunc1(int) TO CURRENT_ROLE GRANTED BY SESSION_USER",
    "GRANT ALL ON LARGE OBJECT 1005, 1.25 TO CURRENT_ROLE",
]


def initial_controls(args, db, path):
    # PostgreSQL looks up 1005 before converting the malformed second OID.
    forms, rows = paired(args.binary, path, EMPTY, ABSENT_TARGET)
    for query, form, row, state in zip(ABSENT_TARGET, forms, rows, ("42883", "42883", "42704"), strict=True):
        require(native(db, query)[0] == native(db, form)[0] == state, query)
        if not args.baseline:
            require(row["status"] == "invalid" and code(row) == "postgresql." + state
                    and row["priorDiagnostic"]["code"] == "extended_privilege.catalog"
                    and row["externalConditions"] and row["staticContract"]["status"] == "unsupported", row)
    if not args.baseline:
        require(rows[2]["controlPrincipal"] == dict(rule="privilege-lookup", sqlstate="42704"), rows[2])
        richer = paired(args.binary, path, dict(EMPTY, rawModeVariables=["x"]), ABSENT_TARGET)[1]
        require(all(r["status"] == "unsupported" and code(r) == "extended_privilege.catalog"
                    and "priorDiagnostic" not in r for r in richer), richer)


def controls(args, db, path, commands):
    # Invalid masks cannot become successful, even when the server detects
    # a missing object or grantee first. Explicit inventories take priority.
    queries = ["GRANT USAGE ON FUNCTION priv_testfunc1(int) TO regress_priv_user3",
               "GRANT USAGE ON FUNCTION missing(int) TO regress_priv_user3",
               "GRANT USAGE ON FUNCTION priv_testfunc1(int) TO missing",
               "REVOKE GRANT OPTION FOR SET ON PARAMETER work_mem FROM regress_host_resource_admin"]
    forms, rows = paired(args.binary, path, EMPTY, queries)
    states = ["0LP01", "42883", "42704", "00000"]
    for query, form, state in zip(queries, forms, states, strict=True):
        require(native(db, query)[0] == native(db, form)[0] == state, query)
    if not args.baseline:
        require(all(code(r) == "extended_privilege.mask" and r["status"] == "invalid" for r in rows[:3]), rows[:3])
        require(rows[3]["staticContract"]["effect"]["operation"] == "clear-option", rows[3])
    for extra in (dict(rawModeVariables=["x"]), dict(extendedPrivilegeState={}), dict(routineDropState={})):
        for row in paired(args.binary, path, dict(EMPTY, **extra), queries)[1]:
            require("staticContract" not in row and row["status"] != "valid", row)

    # With the targets installed, explicit inventories reach the second OID.
    forms, rows = paired(args.binary, path, snapshot(db, commands), ABSENT_TARGET)
    for query, form, row, state in zip(ABSENT_TARGET, forms, rows, ("0LP01", "00000", "22P02"), strict=True):
        require(native(db, query)[0] == native(db, form)[0] == state, query)
        expected = ("valid", None) if state == "00000" else ("invalid", "postgresql." + state)
        require((row["status"], code(row)) == expected and "staticContract" not in row, row)

    # The direct-owner plan is conditional on the absence of delegated
    # paths. Cascading away an option affects the recipient's outgoing ACL.
    with db.transaction(force_rollback=True):
        db.execute("""GRANT EXECUTE ON FUNCTION priv_testfunc1(int) TO regress_priv_user2 WITH GRANT OPTION;
                      SET LOCAL ROLE regress_priv_user2;
                      GRANT EXECUTE ON FUNCTION priv_testfunc1(int) TO regress_priv_user3;
                      RESET ROLE""")
        statement = "REVOKE GRANT OPTION FOR EXECUTE ON FUNCTION priv_testfunc1(int) FROM regress_priv_user2 "
        requests = [statement + suffix for suffix in ("RESTRICT", "CASCADE")]
        forms, rows = paired(args.binary, path, snapshot(db, commands), requests)
        for query, form, row, state in zip(requests, forms, rows, ("2BP01", "00000"), strict=True):
            require(row["status"] == "unsupported" and code(row) == "extended_privilege.scope" and
                    "staticContract" not in row, row)
            require(native(db, query)[0] == native(db, form)[0] == state, query)


def main():
    from psycopg import sql
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    h = sha256(args.binary.read_bytes()).hexdigest()
    stages = {}
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        pairs, commands, reports = reviewed(args, path)
        stages["initial"] = replay(args, db, path, pairs, commands, reports, "initial")
        initial_controls(args, db, path)
        install(db, commands)
        stages["targets"] = replay(args, db, path, pairs, commands, reports, "targets")
        fixture = compile_parameter_fixture(args.local_bin, path)
        db.execute(sql.SQL("LOAD {}").format(sql.Literal(str(fixture))))
        db.execute("""DROP PROCEDURE priv_testproc1(int); CREATE FUNCTION priv_testproc1(int) RETURNS int RETURN 1;
                      GRANT EXECUTE ON FUNCTION testagg1(int2) TO regress_testrolx WITH GRANT OPTION;
                      GRANT SET,ALTER SYSTEM ON PARAMETER work_mem TO regress_host_resource_admin WITH GRANT OPTION;
                      GRANT SET ON PARAMETER none.such TO regress_role_joe;
                      GRANT UPDATE ON LARGE OBJECT 1005 TO regress_priv_user3 WITH GRANT OPTION;
                      GRANT SELECT ON LARGE OBJECT 1005 TO regress_priv_user2 WITH GRANT OPTION""")
        stages["alternate"] = replay(args, db, path, pairs, commands, reports, "alternate")
        controls(args, db, path, commands)
    require(sha256(args.binary.read_bytes()).hexdigest() == h, "parser changed during replay")
    counts = {s: Counter(r["sqlstate"] for r in rows) for s, rows in stages.items()}
    print("native", digest(stages), counts, flush=True)
    require(digest(stages) == NATIVE, "PostgreSQL outcomes or stored ACLs changed")
    records = []
    for j, ((i, text, form), row) in enumerate(zip(pairs, reports, strict=True)):
        native_results = {s: rows[j] for s, rows in stages.items()}
        outcomes = {r["sqlstate"] for r in native_results.values()}
        require(("00000" in outcomes) == (i not in REFUTED) and (i not in REFUTED or "0LP01" in outcomes),
                (i, outcomes))
        records.append(dict(index=i, sql=text, canonical=form, native=native_results, static=row))
    report = dict(baseline=args.baseline, parserSha256=h, postgres=160015, pairsSha256=PAIRS,
                  treesSha256=TREES, nativeSha256=NATIVE, stages=counts, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("125 extended privilege commands, source and canonical, three PostgreSQL 16.15 snapshots",
          dict(Counter(r["status"] for r in reports)))


if __name__ == "__main__":
    main()
