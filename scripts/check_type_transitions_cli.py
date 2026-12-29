#!/usr/bin/env python3
"""Compare independent composite layouts, storage transitions and range declarations on PostgreSQL 16.15."""
from check_domain_production_pairs_cli import digest, typed
from check_initial_administration_cli import created_type
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [
    2133, 2139, 2140, 2141, 2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161, 2162, 2163,
    2164, 2165, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2177, 2178, 2179, 2180, 7729,
    7732, 7734, 7744, 7745, 7747, 7766, 7767, 7788, 25930, 25931, 25932, 25933, 25965, 25966,
    25968, 25969, 28781, 28783, 28785, 28793, 28796, 28804, 28806, 28813, 28816, 28817, 28818, 28821,
    28826, 28835, 28836, 28837, 28838, 28839, 28840, 28841, 28842, 28843, 28845,
]
GENERATED = [
    38, 1158, 1160, 1161, 1162, 1164, 1165, 1167, 1168, 1169, 1170, 1171, 1172, 1173,
    1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1186, 1187, 6465,
    6466, 6467, 6468, 6469, 6470, 6471,
]
ERRORS = {
    "3F000": [28816],
    "42704": [2154, 2155, 2156, 2158, 7729, 7732, 7744, 7745, 7747, 7766, 7767, 25968, 25969, 28793, 28813, 28817, 28821, 28826, 28845],
    "42710": [28837],
    "42883": [28783],
    "42P16": [7788],
}
PINS = (
    "1122838cc08a0ff3ca0049373765a0909ac2de158c06f0f7c55fa51fc8c57823",
    "01b200b4b765e9323d60c4f28adf90c68f5d74ed120313d45691f7c1ca3768f6",
    "a9dd77c1cc7978bae46473a2006f617e69e776e664e9f92b91b9256758fa7fa3",
    "159bbe1ff39b91d8305bbf642c7443c8b4b87d3ef0e3da6bb9b34f264d16f6a9",
)


CONTROLS = [
    "ALTER TYPE entry ADD ATTRIBUTE neighbor text, ADD ATTRIBUTE enabled boolean",
    "ALTER TYPE entry ADD ATTRIBUTE neighbor text, ADD ATTRIBUTE neighbor text",
    "ALTER TYPE entry DROP ATTRIBUTE aa, ALTER ATTRIBUTE bb TYPE int, ADD ATTRIBUTE aa bigint",
    "ALTER TYPE entry ALTER ATTRIBUTE aa TYPE entry",
    "ALTER TYPE entry ADD ATTRIBUTE aa entry",
    "ALTER TYPE entry DROP ATTRIBUTE bb, ADD ATTRIBUTE bb text, DROP ATTRIBUTE IF EXISTS bb",
    "ALTER TYPE entry DROP ATTRIBUTE x, ADD ATTRIBUTE x int[]",
    "ALTER TYPE entry ALTER ATTRIBUTE x TYPE varchar, ALTER ATTRIBUTE y TYPE smallint",
    "ALTER TYPE entry ALTER ATTRIBUTE x TYPE varchar, ALTER ATTRIBUTE x TYPE int",
    "ALTER TYPE entry ADD ATTRIBUTE f int, ADD ATTRIBUTE g unresolved",
    "ALTER TYPE parcel SET (storage = external)",
    "ALTER TYPE parcel SET (storage = main)",
    "CREATE TYPE measure AS RANGE (subtype = numeric, subtype_opclass=numeric_ops)",
    "CREATE TYPE measure AS RANGE (subtype = json)",
    "CREATE TYPE measure AS RANGE (subtype = text, multirange_type_name = _measure)",
]
CONTROL_PINS = (
    "b4d773ae2321d96d820d58385c4efd1b365373967c7e9076ed6b143c4fa2d92a",
    "9c6aa71a23614ee18ee0c6afe8b22d468d674cd18e4df4316ec574841e2fde42",
    "137d47f2db41994dd66a4f796d928e01f440f590f42dca4c20b5e208c901e687",
)

def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if row["profile"] == "sqlean-pg16-type-definitions-v0.1":
        diagnostic = dict(code="type_definition.catalog", message="Supply the complete name, type and dependency inventory")
    else:
        diagnostic = dict(code="structured_type.coverage", message="Supply structuredTypeState")
    return dict(assurance="declarative", diagnostic=diagnostic, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def stock_report(result, expected, stored=None):
    """Check the compact answer against a separately determined bootstrap result."""
    plan = result["typeTransition"]
    require(result["externalConditions"] and result["staticContract"]["status"] == "unsupported"
            and result["status"] == ("valid" if expected == "00000" else "invalid")
            and (plan["sqlstate"] or "00000") == expected, result)
    if expected != "00000":
        require(result["diagnostic"]["code"] == "postgresql." + expected, result)
    elif stored:
        row = stored["range"] if "range" in stored else stored["composite"]
        require({k: v for k, v in plan.items() if k not in ("kind", "sqlstate")} == row, (row, plan))


def generated(i, row):
    plan = row["typeTransition"]
    require(i in GENERATED and row["status"] == "valid" and row["externalConditions"] and
            plan["kind"] == "alter" and plan["name"] == "witness_1" and plan["sqlstate"] is None and
            plan["before"] != plan["after"], (i, row))
    return previous(row)


def edits(ast):
    if "structuredType" in ast:
        c = ast["structuredType"]["command"].get("alterComposite")
        if c:
            return c["name"], [cmd["edit"] for cmd in c["commands"]]
    else:
        c = ast["typeDefinition"]["command"]
        if "alterComposite" in c["action"]:
            return [c["schema"] or "public", c["name"]], [c["action"]["alterComposite"]["action"]]
    return None


def layout(db, ns, name):
    cols, = db.execute("""
        SELECT coalesce((SELECT jsonb_agg(CASE WHEN a.attisdropped THEN null ELSE jsonb_build_object(
                   'name',a.attname,'oid',a.atttypid::int,'modifier',a.atttypmod,'collation',a.attcollation::int)
                   END ORDER BY a.attnum) FROM pg_attribute a WHERE a.attrelid=r.oid AND a.attnum>0), '[]')
        FROM pg_class r JOIN pg_type t ON t.typrelid=r.oid AND t.oid=r.reltype
        JOIN pg_type arr ON arr.oid=t.typarray AND arr.typelem=t.oid
        JOIN pg_namespace n ON t.typnamespace=n.oid AND r.relnamespace=n.oid AND arr.typnamespace=n.oid
        WHERE t.typtype='c' AND r.relkind='c' AND n.nspname=%s AND t.typname=%s
              AND pg_get_userbyid(t.typowner)=current_user""", (ns, name)).fetchone()
    return cols


def composite_edit(db, query, path, commands):
    from psycopg import sql
    ns, name = path if len(path) == 2 else ["public", path[0]]
    if ns != "public":
        db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(ns)))
    initial = []
    for cmd in commands:
        if "add" in cmd:
            continue
        entry = cmd.get("change") or cmd["drop"]
        col = entry.get("field", entry)["name"]
        if col not in initial:
            initial.append(col)
    fields = sql.SQL(", ").join(sql.SQL("{} smallint").format(sql.Identifier(n)) for n in initial)
    db.execute(sql.SQL("CREATE TYPE {} AS ({})").format(sql.Identifier(ns, name), fields))
    before = layout(db, ns, name)
    state = execute(db, query)
    return dict(state=state, schema=ns, name=name, before=before, after=layout(db, ns, name))


def storage(db, name):
    owner, size, value, clear = db.execute("""
        SELECT pg_get_userbyid(typowner),typlen,typstorage,
               NOT EXISTS (SELECT FROM pg_type d WHERE d.typbasetype=t.oid)
        FROM pg_type t WHERE typnamespace='public'::regnamespace AND typtype='b' AND typname=%s""",
        (name,)).fetchone()
    return dict(id=dict(schema="public", name=name), owner=owner, length=size, noDomains=clear,
                storage={"x": "extended", "p": "plain", "e": "external", "m": "main"}[value])


def observe(db, ast, query):
    from psycopg import sql
    with db.transaction(force_rollback=True):
        alteration = edits(ast)
        if alteration:
            return composite_edit(db, query, *alteration)
        cmd = ast.get("typeDefinition", {}).get("command", {})
        if "storage" in cmd.get("action", {}):
            name = cmd["name"]
            db.execute(sql.SQL("""
                CREATE TYPE {0};
                CREATE FUNCTION tin(cstring) RETURNS {0} LANGUAGE internal IMMUTABLE STRICT AS 'textin';
                CREATE FUNCTION tout({0}) RETURNS cstring LANGUAGE internal IMMUTABLE STRICT AS 'textout';
                CREATE TYPE {0} (input=tin,output=tout,internallength=variable,storage=plain);
                """).format(sql.Identifier(name)), prepare=False)
            before = storage(db, name)
            state = execute(db, query)
            return dict(state=state, before=before, after=storage(db, name))
        result = dict(state=execute(db, query))
        if result["state"] == "00000":
            if cmd:
                require(cmd["schema"] == "pg_temp", cmd)
                schema, = db.execute("SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()").fetchone()
                result["slots"] = layout(db, schema, cmd["name"])
                result["name"] = cmd["name"]
            else:
                result.update(created_type(db, "CreateRangeStmt")["range"])
        return result


def inspect(row, native):
    plan = row["typeTransition"]
    require((plan["sqlstate"] or "00000") == native["state"] and row["staticContract"]["status"] == "unsupported",
            (row, native))
    if "slots" in native:
        require(native["slots"] == [dict(name="a", oid=23, modifier=-1, collation=0)] and
                plan["composite"] == dict(id=dict(schema="pg_temp", name=native["name"]),
                    owner="sqlean_test", independent=True, slots=[dict(name="a",
                        type=dict(name="int4", modifier=-1, collation=None))]), (plan, native))
    else:
        require(all(plan[k] == v for k, v in native.items() if k != "state"), (plan, native))
    if native["state"] != "00000" and "before" in native:
        require(native["before"] == native["after"], native)


def controls(args, db, path):
    docs = typed(args.binary, path, CONTROLS, dict(tables=[]))
    forms = [d["canonical"] for d in docs]
    pairs = [(q, d["canonical"], d["ast"]) for q, d in zip(CONTROLS, docs, strict=True)]
    reports = [d["static"] if args.baseline else previous(d["static"]) for d in docs]
    require(digest(pairs) == CONTROL_PINS[0] and digest(reports) == CONTROL_PINS[1], "type control changed")
    rendered = typed(args.binary, path, forms, dict(tables=[], rawModeVariables=[]))
    outputs = []
    for (q, c, ast), a, b in zip(pairs, docs, rendered, strict=True):
        require(a["static"] == b["static"] and ast == b["ast"] and c == b["canonical"], q)
        native = observe(db, ast, q)
        require(native == observe(db, ast, c), ("type control drift", q))
        if not args.baseline:
            stock_report(a["static"], native["state"])
            inspect(a["static"], native)
        outputs.append(native)
    require(digest(outputs) == CONTROL_PINS[2], "changed PostgreSQL type controls")
    require(db.execute("SELECT count(*) FROM pg_type WHERE typnamespace='public'::regnamespace").fetchone() == (0,),
            "type creation escaped rollback")
    richer = dict(tables=[dict(name="different", columns=[dict(name="k", type="INTEGER", nullable=False)])])
    docs = typed(args.binary, path, ["ALTER TYPE demo ADD ATTRIBUTE value int",
                                     "CREATE TYPE r AS RANGE (subtype=int)"], richer)
    require(all(d["static"]["status"] == "unsupported" and "typeTransition" not in d["static"] for d in docs), docs)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
