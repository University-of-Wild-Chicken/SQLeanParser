#!/usr/bin/env python3
"""Compare cast and transform registration, replacement and removal on PostgreSQL 16.15."""
from copy import deepcopy

from check_conversion_cli import normalized, snapshot_query
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay, typed


INDICES = [
    2980, 2981, 2982, 2983, 2984, 2985, 2986, 2987, 4271, 4272, 4273, 7521,
    7522, 7523, 7524, 7525, 7526, 8692, 8693, 8694, 8695, 8696, 8697, 8698,
    8699, 8700, 10196, 10197, 10198, 10199, 10200, 10201, 10202, 26153, 26154, 26155,
    26156, 26157, 26158, 26159, 26160, 26161, 26162, 26163, 26164, 26165, 26166, 26167,
]
GENERATED = [
    80, 93, 100, 291, 4140, 4141, 4142, 4143, 4144, 4145, 4146, 4147,
    4148, 4149, 4151, 4153, 4154, 4168, 4169, 4170, 4171, 4173, 4174, 4175,
    4176, 4179, 4180, 4181, 4182, 4183, 4184, 4185, 4186, 4187, 4188, 4189,
    4190, 4191, 4192, 4193, 4194, 4195, 4196, 4197, 4200, 4202, 4205, 4208,
    4211, 4214, 4217, 4219, 4220, 4221, 4222, 4223, 4224, 4225, 4226,
]
PINS = (
    "e34794ef7470ed9a7ab7203e666066a8f3649f9fb5728f69760c92e83f590f99",
    "67e984425699627550dbb2518e5913a658610bebfd28ac3e9b1d2adb2cc9b6f6",
    "8b814b68d4d988c4299976f1b46fb3fba61e176504931e15630768102a7ad50c",
    "31e58b7245c23c2ad80ba75dc8552ed1a18dea2502b4219fe13cf2d33c16ed88",
)


def changed():
    return changed_inputs(INDICES, {"42883": [2983, 2984, 7523], "42P17": [7525], "42704": [8695]})


def previous(row):
    return dict(assurance="declarative", diagnostic=dict(
        code="conversion.catalog", message="Supply closed named type, function and dependency inventories"),
        evidence="none", profile=row["profile"], staticContract=row["staticContract"], status="unsupported")


def endpoint(target):
    ty = target["named"]["type"]
    name = ty["base"]["name"]
    if isinstance(name, str):
        name = {"int": "int4", "bigInt": "int8", "real": "float4", "doublePrecision": "float8"}.get(name, name)
        schema = None
    else:
        schema, name = name["named"]["schema"], name["named"]["identifier"]
    return schema, name, bool(ty["arrayKeyword"] or ty["bounds"])


def base_type(db, name, layout, i):
    """Create a separate base type with the same physical representation."""
    from psycopg import sql
    alias = sql.Identifier("public", name)
    reader = sql.Identifier("public", f"_read_slot{i}")
    writer = sql.Identifier("public", f"_write_slot{i}")
    db.execute(sql.SQL("CREATE TYPE {}").format(alias))
    db.execute(sql.SQL("CREATE FUNCTION {}(cstring) RETURNS {} AS {} LANGUAGE internal IMMUTABLE STRICT")
               .format(reader, alias, sql.Literal(layout + "in")))
    db.execute(sql.SQL("CREATE FUNCTION {}({}) RETURNS cstring AS {} LANGUAGE internal IMMUTABLE STRICT")
               .format(writer, alias, sql.Literal(layout + "out")))
    db.execute(sql.SQL("CREATE TYPE {} (INPUT={}, OUTPUT={}, LIKE={})")
               .format(alias, reader, writer, sql.Identifier("pg_catalog", layout)))


def setup(db, ast):
    """Only the reviewed examples reach this setup. No cast or transform handler is invoked."""
    from psycopg import sql
    (action, cmd), = ast["conversionDDL"]["command"].items()
    transform = action.endswith("Transform")
    drop = action.startswith("drop")
    guarded = cmd.get("guarded", False)
    types = [endpoint(cmd[k]) for k in (["type"] if transform else ["source", "target"])]
    stock = {"int4", "int8", "date", "text", "float4", "float8"}
    names = list(dict.fromkeys(n for _, n, _ in types))
    schemas = list(dict.fromkeys(s for s, _, _ in types if s not in (None, "pg_catalog", "public")))
    for schema in schemas:
        db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(schema)))
    aliases = [] if guarded else [n for n in names if n not in stock]
    for i, n in enumerate(aliases):
        base_type(db, n, next((x for x in names if x in stock), "int4"), i)
    entries = [sql.Identifier("pg_catalog" if n in stock else "public", n)
               + sql.SQL("[]" if array else "") for _, n, array in types]
    routines = []
    local = []
    language = cmd.get("language")
    if transform:
        lang = sql.Identifier(language)
        if language != "sql":
            db.execute(sql.SQL("CREATE LANGUAGE {} HANDLER pg_catalog.plpgsql_call_handler").format(lang))
        for key, ret, source in [("fromSql", sql.SQL("internal"), "varchar_support"),
                                 ("toSql", entries[0], "int4recv")]:
            if cmd.get(key):
                name = cmd[key]["path"][-1]
                routines.append(name)
                if name in ("internal_in", "int4recv", "prsd_lextype", "varchar_support"):
                    continue
                local.append(name)
                db.execute(sql.SQL("CREATE FUNCTION {}(internal) RETURNS {} AS {} LANGUAGE internal IMMUTABLE STRICT")
                           .format(sql.Identifier("public", name), ret, sql.Literal(source)))
        if cmd.get("replace") or (drop and not guarded):
            routines.append("varchar_support")
            db.execute(sql.SQL("CREATE TRANSFORM FOR {} LANGUAGE {} "
                               "(FROM SQL WITH FUNCTION pg_catalog.varchar_support(internal))")
                       .format(entries[0], lang))
    elif isinstance(cmd.get("method"), dict):
        name = cmd["method"]["function"]["identity"]["path"][-1]
        local.append(name)
        routines.append(name)
        db.execute(sql.SQL("CREATE FUNCTION {}({}) RETURNS {} LANGUAGE SQL IMMUTABLE AS {}")
                   .format(sql.Identifier("public", name), *entries,
                           sql.Literal("SELECT NULL::" + entries[1].as_string(db))))
    elif drop and aliases and types[0] != types[1]:
        db.execute(sql.SQL("CREATE CAST ({} AS {}) WITH INOUT").format(*entries))
    names = sorted(set(names) | {"int4", "cstring", "internal"} | ({"_int4"} if "int4" in names else set()))
    return names, aliases, schemas, sorted(set(routines)), local, language


def snapshot(db, setup_info):
    names, aliases, schemas, routines, local, language = setup_info
    data = snapshot_query(lambda q: db.execute(q).fetchone()[0], names, routines or ["_absent_slot"])
    data["closedFunctions"] = routines
    data["languages"] = [l for l in data["languages"] if l["name"] == language]
    # Closed for these requests only. Unrelated stock casts between
    # support types (e.g. integer to bigint) are outside the projection.
    data["casts"] = [c for c in data["casts"] if not c["pinned"]]
    data["usableSchemas"] = [s for s in data["usableSchemas"] if s in schemas + ["public", "pg_catalog"]]
    # Relabel the observed application OIDs, preserving the identities of
    # all normal dependencies and leaving actual PostgreSQL stock OIDs intact.
    ids = {}
    for t in data["types"]:
        if t["name"] in aliases:
            i = aliases.index(t["name"])
            ids["pg_type", t["oid"]] = 32768+i
            ids["pg_type", t["arrayOid"]] = 32770+i
    for p in data["functions"]:
        if p["name"] in local:
            ids["pg_proc", p["oid"]] = 32800 + local.index(p["name"])
    for lang in data["languages"]:
        if not lang["pinned"]:
            ids["pg_language", lang["oid"]] = 32790

    def relabel(k, x):
        return ids.get((k, x), x)

    for t in data["types"]:
        for k in ("oid", "arrayOid"):
            t[k] = relabel("pg_type", t[k])
    for p in data["functions"]:
        p["oid"] = relabel("pg_proc", p["oid"])
        p["args"] = [relabel("pg_type", i) for i in p["args"]]
        p["result"] = relabel("pg_type", p["result"])
    for lang in data["languages"]:
        lang["oid"] = relabel("pg_language", lang["oid"])
    for row in data["casts"] + data["transforms"]:
        for field, catalog in [("source", "pg_type"), ("target", "pg_type"), ("function", "pg_proc"),
                               ("language", "pg_language"), ("type", "pg_type"),
                               ("fromSql", "pg_proc"), ("toSql", "pg_proc")]:
            if field in row:
                row[field] = relabel(catalog, row[field])
        for dep in row["dependencies"]:
            dep["oid"] = relabel(dep["catalog"], dep["oid"])
    return normalize(data)


def normalize(model):
    state = deepcopy(model)
    for key in ("closedTypes", "closedFunctions", "usableSchemas"):
        state[key].sort()
    for key in ("types", "functions"):
        state[key].sort(key=lambda row: row["oid"])
    for r in state["casts"] + state["transforms"]:
        r.pop("oid", None)
        r.pop("dependentCount", None)
    return normalized(state)


def observe(db, ast, query):
    with db.transaction(force_rollback=True):
        info = setup(db, ast)
        before = snapshot(db, info)
        def registered():
            return db.execute("SELECT oid FROM pg_transform UNION ALL SELECT oid FROM pg_cast WHERE oid>=16384").fetchall()
        original = registered()
        state = execute(db, query)
        after = snapshot(db, info)
        final = registered()
        if state != "00000":
            require(before == after and original == final, "failed command changed registration")
        if original and final:
            require(original == final, "replacement changed the conversion identity")
        return dict(state=state, before=before, after=after)


def inspect(row, native):
    action = row["conversionTransition"]
    require(action["sqlstate"] == (None if native["state"] == "00000" else native["state"]), action)
    require("outputConversionState" not in row, "projected state exposed as a supplied snapshot")
    for key in ("before", "after"):
        if key == "after" and native["state"] != "00000":
            require(action[key] is None, action)
            continue
        model = normalize(action[key])
        require(model == native[key], [(k, model[k], native[key].get(k)) for k in model
                                       if model[k] != native[key].get(k)])
    if native["state"] == "00000":
        require(row["catalogUnchanged"] == (native["before"] == native["after"]), action)


def controls(args, db, path):
    # The explicit inventory must give the same transition and must
    # take priority when its privileges or occupied addresses change.
    cases = ["CREATE CAST (text AS fresh_tag) WITHOUT FUNCTION",
             "CREATE CAST (integer AS date) WITH FUNCTION adapt(integer)",
             "CREATE TRANSFORM FOR int LANGUAGE sql (FROM SQL WITH FUNCTION prsd_lextype(internal))",
             "DROP TRANSFORM FOR int LANGUAGE local_lang",
             "DROP CAST (text AS text)"]
    if not args.baseline:
        for q, doc in zip(cases, typed(args.binary, path, cases, {"tables": []}), strict=True):
            row = doc["static"]
            cert = row["conversionTransition"]
            def specific(state):
                result, = typed(args.binary, path, [q], dict(tables=[], conversionState=state))
                require("conversionTransition" not in result["static"], result)
                return result["static"]
            observed = specific(cert["before"])
            require(observed["status"] == row["status"] and observed.get("outputConversionState") == cert["after"]
                    and observed.get("diagnostic", {}).get("code") == row.get("diagnostic", {}).get("code"), observed)
            if q.startswith("CREATE"):
                require(specific(cert["after"])["diagnostic"]["code"] == "postgresql.42710", q)
            if "WITHOUT FUNCTION" in q:
                denied = specific(dict(cert["before"], superuser=False))
                require(denied["diagnostic"]["code"] == "postgresql.42501", denied)
    for extra in [dict(unknown=True), dict(conversionState={}), dict(rawModeVariables=["x"])]:
        for r in typed(args.binary, path, cases, dict(tables=[], **extra)):
            require("conversionTransition" not in r["static"], r)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
