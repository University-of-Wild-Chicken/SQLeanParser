#!/usr/bin/env python3
"""Compare conditional operator-family transitions, dependency edges and type identities on PostgreSQL 16.15."""
import json

from check_definition_prerequisites_cli import paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_operator_family_definitions_cli import physical_queries
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay

INDICES = [
    467, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491,
    492, 493, 501, 502, 503, 504, 506, 508, 509, 510, 511, 512, 513, 514, 4160, 4161, 4162, 4163, 4164,
    4165, 4166, 4167, 4168, 4169, 4170, 4171, 4172, 4173, 4174, 4175, 4176, 4177, 4178, 4179, 4180,
    4181, 4182, 4183, 4184, 4185, 9074, 9075, 9076, 9077, 9078, 9079, 9080, 9081, 9082, 9083, 9084,
    9085, 9086, 9087, 9088, 9089, 9090, 9091, 9092, 9093, 9094, 9095, 9096, 9097, 9098, 9099, 25335,
    25336, 25337, 25338, 25339, 25340, 26883, 26884, 26885, 26886, 26887, 26888, 26889, 26890, 26891,
    26892, 29474, 29475, 29476, 29477, 29479,
]
GENERATED = [
    68, 69, 94, 95, 304, 341, 342, 2802, 2803, 2804, 2805, 2806, 2807, 2808, 2809, 2813, 2814, 2828,
    2829, 2831, 2832, 2833, 2840, 2842, 2844, 2845, 2846, 2847, 2848, 2849, 2850, 2851, 2852, 2853,
    2854, 2855, 2856, 2857, 2858, 2859, 2860, 2861, 2862,
]
PAIRS = "f43c1f5fe8aead9ac0ee869403604d47990f18e42f7a3596c76ca4f68eaba560"
TREES = "9d9f1c9b97b69b3b0faf37295ab974a8b59d5106d4999e657ea9d035f6d7f1cb"
PRIOR = "5aacb3dd829d144749462cca9eabf493709a84430436554dc91c8641fcedd3a0"
ERRORS = {
    "42P17": [473, 476, 477, 478, 479, 480, 481, 483, 485, 489, 491, 502, 503, 504, 506],
    "42883": [492],
    "42704": [509, 9076, 9079, 9082, 9099],
    "42601": [512],
}
NATIVE = "7a17e75e63a2c93eb04005247bf2a9e190d536d4154a63c13d46c27ce2cf3416"


def previous(row):
    if row["profile"] == "sqlean-pg16-operator-classes-v0.1":
        message = (
            "Supply a closed inventory of names, access methods, operator family entries and dependencies"
        )
    else:
        message = "Supply operatorFamilyDefinitionState and conversionState"
    return dict(
        assurance="declarative",
        diagnostic=dict(code="opfamily.catalog", message=message),
        evidence="none",
        profile=row["profile"],
        staticContract=row["staticContract"],
        status="unsupported",
    )


def prerequisites(i, row):
    if int(i) not in GENERATED:
        require("familyTransition" not in row, (i, row))
        return row
    state = row["familyTransition"]["sqlstate"]
    require(
        row["externalConditions"]
        and row["status"] == ("invalid" if state else "valid")
        and row.get("diagnostic", {}).get("code") == ("postgresql." + state if state else None),
        (i, row),
    )
    return previous(row)


def changed():
    return changed_inputs(INDICES, ERRORS)


# The fixture defines catalog identities only. No index is built, and no
# support callback or operator implementation is executed.
ROUTINES = [
    ("fn_opf12", "integer,smallint", "bigint"),
    ("fn_opf13", "integer", "bigint"),
    ("fn_opf14", "integer", "bigint"),
    ("fn_opf15", "integer,smallint", "bigint"),
    ("test_opclass_options_func", "internal", "void"),
    ("my_cmp", "integer,integer", "integer"),
    ("my_op_cmp", "integer,integer", "integer"),
    ("my_int4_sort", "integer,integer", "integer"),
    ("at_test_sql_partop", "integer,integer", "integer"),
    ("part_hashint4_noop", "integer,bigint", "bigint"),
    ("part_hashtext_length", "text,bigint", "bigint"),
    ("dummy_hashint4", "integer,bigint", "bigint"),
    ("myinthash", "myint", "integer"),
    ("int8alias1cmp", "bigint,int8alias1", "integer"),
]
OPS = [("public", op, "integer", "integer") for op in ("<^", "=^", ">^", "===")] + [
    ("public", "=", "ctype", "ctype"),
    ("alter1", "=", "alter1.ctype", "alter1.ctype"),
    ("public", "=", "myint", "myint"),
    ("public", "<", "int8alias1", "int8alias1"),
    ("public", "=", "int8alias1", "int8alias1"),
    ("public", "=", "int8alias1", "int8alias2"),
    ("public", "=", "int8alias2", "int8alias2"),
    ("public", "=", "bigint", "int8alias1"),
]
BUILTINS = [
    "btint4cmp", "btint42cmp", "btint4sortsupport", "btequalimage", "gist_box_consistent",
    "gist_box_union", "gist_box_penalty", "gist_box_picksplit", "gist_box_same",
]
TYPES = [
    "int2", "int4", "int8", "internal", "void", "text", "_text", "oid", "bool", "macaddr", "uuid",
    "box", "ctype", "myint", "int8alias1", "int8alias2",
]
SYMBOLS = [
    "<<", "&<", "&&", "&>", ">>", "~=", "@>", "<@", "&<|", "<<|", "|>>", "|&>", "<^", "=^", ">^",
    "===", "<", "<=", "=", ">=", ">",
]


def install(db):
    db.execute(
        "CREATE SCHEMA alt_nsp6; CREATE SCHEMA alter1; CREATE ACCESS METHOD gist2 TYPE INDEX HANDLER gisthandler"
    )
    for t in ["myint", "ctype", "alter1.ctype"]:
        db.execute(f"CREATE TYPE {t} AS ENUM ('x','y')")
    for t in ["int8alias1", "int8alias2"]:
        db.execute(
            f"""CREATE TYPE {t};
   CREATE FUNCTION {t}in(cstring) RETURNS {t} STRICT IMMUTABLE LANGUAGE internal AS 'int8in';
   CREATE FUNCTION {t}out({t}) RETURNS cstring STRICT IMMUTABLE LANGUAGE internal AS 'int8out';
   CREATE TYPE {t} (INPUT={t}in, OUTPUT={t}out, LIKE=int8);"""
        )
    for name, args, result in ROUTINES:
        body = (
            "LANGUAGE internal AS 'btint4sortsupport'"
            if args == "internal"
            else f"LANGUAGE SQL AS 'SELECT NULL::{result}'"
        )
        db.execute(f"CREATE FUNCTION {name}({args}) RETURNS {result} IMMUTABLE {body}")
    for i, (schema, op, left, right) in enumerate(OPS):
        db.execute(
            f"""CREATE FUNCTION helper{i}({left},{right}) RETURNS boolean IMMUTABLE LANGUAGE SQL AS 'SELECT true';
    CREATE OPERATOR {schema}.{op} (FUNCTION=helper{i},LEFTARG={left},RIGHTARG={right})"""
        )


def catalog(db):
    """Use ordered identities for fixture OIDs and retain stock OIDs unchanged."""
    ids = {}

    def renum(rows):
        for r in rows:
            if r[0] >= 16384:
                ids[r[0]] = 20000 + len(ids)

    def norm(rows):
        return [
            [
                ids.get(v, v) if type(v) == int else [ids.get(x, x) for x in v] if type(v) == list else v
                for v in r
            ]
            for r in rows
        ]

    am = db.execute("select oid,amname,amtype from pg_am order by amname").fetchall()
    renum(am)
    ty = db.execute(
        """select oid,typnamespace::regnamespace::text,typname,typtype,typlen,typbyval,typalign,typarray
 from pg_type where typname=any(%s) order by typname,typnamespace::regnamespace::text""",
        (TYPES,),
    ).fetchall()
    renum(ty)
    f = db.execute(
        """select oid,pronamespace::regnamespace::text,proname,array(select unnest(proargtypes)),prorettype,provolatile
 from pg_proc where proname=any(%s) order by proname,proargtypes""",
        (BUILTINS + [t[0] for t in ROUTINES],),
    ).fetchall()
    renum(f)
    op = db.execute(
        """select oid,oprnamespace::regnamespace::text,oprname,oprleft,oprright,oprresult from pg_operator where oprname=any(%s)
 and oprleft=any(%s) and oprright=any(%s) order by oprname,oprleft,oprright""",
        (SYMBOLS, [t[0] for t in ty], [t[0] for t in ty]),
    ).fetchall()
    renum(op)
    for idx, t in enumerate(x for x in ty if x[0] >= 16384):
        ids[t[-1]] = 20100 + idx
    defaults = db.execute(
        """select amname,opcintype from pg_opclass join pg_am on opcmethod=pg_am.oid where opcdefault and opcintype=any(%s)order by amname,opcintype""",
        ([t[0] for t in ty],),
    ).fetchall()
    return ids, dict(methods=norm(am), types=norm(ty), procs=norm(f), ops=norm(op), defaults=norm(defaults))


def setup(db, ast):
    from psycopg import sql

    def path(x):
        if isinstance(x, list):
            return x
        return ([x["schema"]] if x["schema"] else []) + [x["name"]]

    cmd = next(iter(ast.values()))["command"]
    am = cmd["method"]
    name = path(cmd.get("object", cmd.get("name")))
    action = cmd.get("change", cmd.get("action"))
    if (
        am not in ["btree", "gist", "hash", "brin", "spgist", "gin", "gist2"]
        or (len(name) == 2 and name[0] not in ["public", "alt_nsp6", "alter1"])
        or name == ["integer_ops"]
    ):
        return
    if "createClass" in action and action["createClass"]["family"]:
        name = path(action["createClass"]["family"])
    elif "createClass" in action or "createFamily" in action:
        return
    obj = sql.Identifier(*name)
    method = sql.Identifier(am)
    if "drop" in action and action["drop"]["isClass"]:
        decl = {"btree": "OPERATOR 1 <", "hash": "OPERATOR 1 ="}.get(am, "STORAGE int")
        db.execute(sql.SQL("CREATE OPERATOR CLASS {} FOR TYPE int USING {} AS " + decl).format(obj, method))
        return
    db.execute(sql.SQL("CREATE OPERATOR FAMILY {} USING {}").format(obj, method))
    if "remove" in action or "drop" in action:
        clause = {
            "btree": """OPERATOR 1 < (int4,int2), OPERATOR 2 <= (int4,int2), OPERATOR 3 = (int4,int2),
  OPERATOR 4 >= (int4,int2), OPERATOR 5 > (int4,int2), OPERATOR 1 < (int4,int4),
  FUNCTION 1 btint42cmp(int4,int2), FUNCTION 2 (int4) btint4sortsupport(internal),
  FUNCTION 5 (int4) test_opclass_options_func(internal)""",
            "gist": "OPERATOR 1 < (int4,int4) FOR ORDER BY float_ops",
        }.get(am)
        if clause:
            db.execute(sql.SQL("ALTER OPERATOR FAMILY {} USING {} ADD " + clause).format(obj, method))


def canonical(rows):
    return {k: sorted(v, key=lambda x: json.dumps(x, sort_keys=True)) for k, v in rows.items()}


def project(db, ids, cat):
    rows = {k: db.execute(q).fetchone()[0] for k, q in physical_queries().items()}
    for k in ["families", "classes"]:
        rows[k] = [x for x in rows[k] if x["key"]["schema"] != "pg_catalog"]
    for c in rows["classes"]:
        for k in ["input", "storage"]:
            c[k] = ids.get(c[k], c[k])
    rows["members"] = [
        m for m in rows["members"] if m["family"]["schema"] != "pg_catalog" or m["object"] >= 16384
    ]
    for m in rows["members"]:
        m["object"] = ids.get(m["object"], m["object"])
        for k in ["left", "right"]:
            m["slot"][k] = ids.get(m["slot"][k], m["slot"][k])
    types = {t[0] for t in cat["types"]}
    rows["defaults"] = [[am, ids.get(oid, oid)] for am, oid in rows["defaults"] if ids.get(oid, oid) in types]
    return canonical(rows)


def references(cat, before, after):
    members = before["members"] + after["members"]
    classes = before["classes"] + after["classes"]
    routines = {m["object"] for m in members if m["slot"]["isFunction"]}
    symbols = {m["object"] for m in members if not m["slot"]["isFunction"]}
    functions = [
        dict(
            oid=oid,
            schema=ns,
            name=name,
            args=args,
            result=result,
            volatility=vol,
            kind="f",
            setResult=False,
            owned=True,
            executable=True,
            pinned=oid < 16384,
        )
        for oid, ns, name, args, result, vol in cat["procs"]
        if oid in routines
    ]
    operators = [
        dict(oid=oid, schema=ns, name=name, left=left, right=right, result=result)
        for oid, ns, name, left, right, result in cat["ops"]
        if oid in symbols
    ]
    require(len(operators) == len(symbols) and len(functions) == len(routines), members)
    dependencies = (
        {m["slot"][k] for m in members for k in ["left", "right"]}
        | {c[k] for c in classes for k in ["input", "storage"]}
        | {item["result"] for item in functions + operators}
        | {v for fn in functions for v in fn["args"]}
    ) - {0}
    types = [
        dict(
            oid=oid,
            schema=ns,
            name=name,
            kind=kind,
            length=size,
            byValue=value,
            alignment=alignment,
            arrayOid=arr or None,
            owned=True,
            defined=True,
            usage=True,
            pinned=oid < 16384,
            isArray=name == "_text",
        )
        for oid, ns, name, kind, size, value, alignment, arr in cat["types"]
        if oid in dependencies
    ]
    require(len(types) == len(dependencies), dependencies)
    return dict(types=types, functions=functions, operators=operators)


def observe(db, ast, query):
    with db.transaction(force_rollback=True):
        install(db)
        ids, cat = catalog(db)
        am = next(iter(ast.values()))["command"]["method"]
        method = next((m for m in cat["methods"] if m[1] == am), None)
        setup(db, ast)
        before = project(db, ids, cat)
        state = execute(db, query)
        after = project(db, ids, cat)
        require(state == "00000" or before == after, ("mutation after error", query))
        return dict(
            state=state,
            before=before,
            after=after,
            method=method,
            inventory=digest(cat),
            references=references(cat, before, after),
        )


def inspect(row, native):
    detail = row["familyTransition"]
    require(native["state"] == (detail["sqlstate"] or "00000"), (native["state"], detail["sqlstate"]))
    method = detail["method"]
    require((method and [method[k] for k in ["oid", "name", "kind"]]) == native["method"], method)
    require(detail["references"] == native["references"], (detail["references"], native["references"]))
    for phase in ["before", "after"]:
        require(canonical(detail[phase]) == native[phase], (phase, detail[phase], native[phase]))
    if not detail["sqlstate"]:
        require(row.get("catalogUnchanged", False) == (native["before"] == native["after"]), row)


def conditional_cases(args, path, pairs, indices, trees, overrides):
    """Repeat a pinned stock cohort under the prepared catalog, in a separate cluster."""
    docs = typed(args.binary, path, [q for q, _, _ in pairs], dict(tables=[]))
    require(digest([d["ast"] for d in docs]) == trees, "operator AST drift")
    results = {}
    with local_cluster(args.local_bin) as db:
        for i in sorted(indices):
            query, canonical_sql, state = pairs[i]
            ast = docs[i]["ast"]
            first = observe(db, ast, query)
            expected = overrides.get(i, state)
            require(first["state"] == expected and first == observe(db, ast, canonical_sql),
                    ("conditional family", query, expected, first))
            results[i] = first
    return results


def controls(args, db, path):
    # A class-bound member cannot be deleted from its family in isolation.
    with db.transaction(force_rollback=True):
        db.execute("CREATE OPERATOR CLASS linked FOR TYPE int USING btree AS OPERATOR 1 <")
        require(
            execute(db, "ALTER OPERATOR FAMILY linked USING btree DROP OPERATOR 1 (int,int)") == "2BP01",
            "class membership restriction",
        )
        db.execute("DROP OPERATOR FAMILY linked USING btree")
        require(execute(db, "DROP OPERATOR CLASS linked USING btree") == "42704", "class survived family drop")
    if args.baseline:
        return
    texts = [
        "CREATE OPERATOR CLASS fresh DEFAULT FOR TYPE int USING btree AS STORAGE int",
        "ALTER OPERATOR FAMILY fresh USING btree ADD OPERATOR 1 < (int,int)",
        "ALTER OPERATOR FAMILY fresh USING btree DROP OPERATOR 1 (int,int)",
        "ALTER OPERATOR FAMILY fresh USING btree DROP OPERATOR 2 (int,int)",
        "CREATE OPERATOR FAMILY missing.fresh USING absent",
        "DROP OPERATOR FAMILY IF EXISTS missing.fresh USING absent",
        "DROP OPERATOR CLASS IF EXISTS missing.fresh USING btree",
    ]
    _, compact = paired(args.binary, path, dict(tables=[]), texts)
    require(
        [r["familyTransition"]["sqlstate"] for r in compact]
        == ["42710", None, None, "42704", "3F000", "42704", None],
        compact,
    )
    for extra in [
        dict(operatorFamilyDefinitionState={}),
        dict(operatorFamilyAccess={}),
        dict(operatorFamilyState={}),
        dict(conversionState={}),
        dict(extra=True),
        dict(rawModeVariables=["x"]),
    ]:
        _, explicit = paired(args.binary, path, dict(tables=[], **extra), texts)
        require(all("familyTransition" not in row for row in explicit), extra)
    outside = [
        "ALTER OPERATOR FAMILY integer_ops USING btree ADD OPERATOR 1 < (int,int)",
        "CREATE OPERATOR CLASS fresh FOR TYPE unresolved USING hash AS STORAGE int",
        "ALTER OPERATOR FAMILY fresh USING btree ADD FUNCTION 1 unregistered(int,int)",
    ]
    _, skipped = paired(args.binary, path, dict(tables=[]), outside)
    require(all("familyTransition" not in row for row in skipped), skipped)


if __name__ == "__main__":
    replay(
        __doc__,
        INDICES,
        GENERATED,
        (PAIRS, TREES, PRIOR, NATIVE),
        previous,
        changed(),
        observe,
        inspect,
        controls,
    )
