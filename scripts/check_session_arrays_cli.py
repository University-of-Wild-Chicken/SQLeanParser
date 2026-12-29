#!/usr/bin/env python3
"""Compare session array constructors and operators at PostgreSQL Parse and Describe."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import random

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import observe, paired, PROFILE

OPERATORS = ("=", "<>", "<", ">", "<=", ">=", "@>", "<@", "&&")
TYPES = {16: 1000, 19: 1003, 20: 1016, 23: 1007, 25: 1009, 26: 1028}


def constructors():
    return [
        "ARRAY[current_user, 'a'::text]", "ARRAY['a'::text, current_user]", "ARRAY[current_database()]",
        "ARRAY[current_user]::text[]", "ARRAY['x'::text]::name[]", "ARRAY[1]::name[]",
        "ARRAY['x']::name[]", "ARRAY[true::name]", "ARRAY[1::bigint, 1]", "ARRAY[1, pg_my_temp_schema()]",
        "ARRAY[NULL]", "ARRAY[NULL]::name[]", "ARRAY[]::name[]", "ARRAY[true, false]", "ARRAY[1,2]",
        "ARRAY[ARRAY['a'::name]]", "current_schemas(true)::text[]", "current_schemas(true)::text",
        "pg_collation_for(current_schemas(true))", "COLLATION FOR (current_schemas(true))",
        "pg_collation_for(ARRAY[current_user::text])", "pg_collation_for(ARRAY['x'::text]::name[])",
        "pg_collation_for(ARRAY[true])", "ARRAY[current_setting('server_version')::name]",
    ]


def queries():
    inputs = [
        "$1", "$2", "$1::name[]", "$2::text[]", "current_schemas($1)", "current_schemas($2)",
        "'{postgres}'", "'malformed'", "NULL", "ARRAY[]", "ARRAY[]::name[]", "ARRAY[1,2]", "ARRAY[true]",
        "ARRAY[current_database()]", "ARRAY[current_user,'a'::text]", "ARRAY['a'::text,current_user]",
        "ARRAY['a',NULL]::name[]", "ARRAY['x'::name]", "ARRAY[$1]", "ARRAY[$2]",
        "ARRAY[$1,current_user]", "ARRAY[$2,current_user]", "ARRAY[current_user,$1::text]",
        "ARRAY[$1]::name[]", "ARRAY[$2]::name[]", "ARRAY[$1,1]", "ARRAY[$1,true]",
        "ARRAY[true,1]", "ARRAY[ARRAY['a'::name]]", "ARRAY[NULL]::name[]",
    ]
    queries = []
    for anchor in ("current_schemas($1)", "current_schemas($2)", "current_schemas(true)"):
        for expr in inputs:
            if "$" in anchor + expr:
                for op in OPERATORS:
                    queries.extend([f"SELECT {anchor} {op} {expr} AS v", f"SELECT {expr} {op} {anchor} AS v"])
    for expr in constructors():
        queries.append(f"SELECT current_schemas($1) AS s, {expr} AS v")
    for elem in ("boolean", "int", "bigint", "oid", "name", "text"):
        for op in OPERATORS:
            for arr in (f"ARRAY[$1]::{elem}[]", f"$1::{elem}[]"):
                queries.append(f"SELECT current_database(), {arr} {op} $2 AS v")
        for value in ("$1", "1", "true", "current_user", "'x'::text", "pg_my_temp_schema()"):
            queries.append(f"SELECT current_schemas($2), ARRAY[{value}]::{elem}[] AS v")
        queries.append(f"SELECT current_database(), ARRAY[$1]::{elem}[] AS v")
    for expr in ("current_schemas($1)", "current_setting($1)", "ARRAY[current_user,$1]", "ARRAY[$1]",
                 "ARRAY[$1,1]", "ARRAY[$1,true]", "$1", "$1::name", "$2", "$1::text[]"):
        queries.extend([f"SELECT pg_collation_for({expr})", f"SELECT COLLATION FOR ({expr})"])
    return list(dict.fromkeys(queries))


def nested_queries():
    """Exercise combinations of nested constructors, coercions and unresolved parameters."""
    rng = random.Random(919376)
    leaves = [
        "current_database()", "current_setting($1)", "current_schemas($1)", "current_user",
        "pg_my_temp_schema()", "true", "1", "'abc'", "NULL", "'2'", "$1", "$2", "$3", "$2::oid",
        "$1::int", "$1::name[]", "ARRAY[true]", "ARRAY[1]", "ARRAY['abcdef'::name]",
        "ARRAY[current_user]", "ARRAY[$1]",
    ]
    types = ["int", "bigint", "oid", "name", "text", "boolean"]

    def leaf():
        return rng.choice(leaves)

    def cast(q):
        return q + "::" + rng.choice(types) + rng.choice(["", "[]"])

    def constructor():
        a = "ARRAY[" + ", ".join(leaf() for _ in range(rng.randint(0, 3))) + "]"
        return rng.choice([a, a + "::" + rng.choice(types) + "[]"])

    def expression():
        k = rng.randrange(6)
        if k == 0:
            return leaf()
        if k == 1:
            return cast(leaf())
        if k == 2:
            return constructor()
        if k == 3:
            return "pg_collation_for(" + rng.choice([leaf(), cast(leaf()), constructor()]) + ")"
        if k == 4:
            return "current_setting(" + leaf() + ",true)"
        return rng.choice(["current_schemas($1)", "current_schemas($2)", "current_schemas(true)"])

    prefix = ["current_database(), ", "current_schemas($1), ", "pg_my_temp_schema(), "]
    rows = (f"SELECT {rng.choice(prefix)}{expression()} {rng.choice([*OPERATORS, ','])} {expression()} AS v"
            for _ in range(9500))
    return list(dict.fromkeys(q for q in rows if "$" in q))


def inventory(db):
    types = db.execute("""
        SELECT oid, typarray FROM pg_type WHERE oid IN (16,19,20,23,25,26)
    """).fetchall()
    require(dict(types) == TYPES, ("array types", types))
    operators = db.execute("""
        SELECT oid, oprname, oprresult FROM pg_operator
        WHERE oprleft = 2277 AND oprright = 2277 AND oprname IN ('=', '<>', '<', '>', '<=', '>=', '@>', '<@', '&&')
        ORDER BY oid
    """).fetchall()
    require(operators == [(1070, "=", 16), (1071, "<>", 16), (1072, "<", 16), (1073, ">", 16),
                          (1074, "<=", 16), (1075, ">=", 16), (2750, "&&", 16), (2751, "@>", 16),
                          (2752, "<@", 16)], ("anyarray operators", operators))
    functions = db.execute("""
        SELECT oid, proname, proargtypes::text, prorettype FROM pg_proc
        WHERE proname IN ('pg_collation_for','current_schemas') ORDER BY oid
    """).fetchall()
    require(functions == [(1403, "current_schemas", "16", 1003), (3162, "pg_collation_for", "2276", 25)],
            ("session signatures", functions))
    # RowDescription carries no collation. Obtain the descriptor without
    # evaluating the expressions, using a view of closed expressions only.
    columns = ", ".join(f"{expr} AS c{i}" for i, expr in enumerate(constructors()))
    db.execute("CREATE TEMP VIEW session_outputs AS SELECT " + columns)
    fields = db.execute("""
        SELECT atttypid, attcollation FROM pg_attribute
        WHERE attrelid='pg_temp.session_outputs'::regclass AND attnum>0 ORDER BY attnum
    """).fetchall()
    require(len(fields) == len(constructors()), "view descriptor drift")
    return dict(types=sorted(types), operators=operators, functions=functions, fields=fields)


def compare(report, native, sql):
    state, params, fields = native
    status = report["status"]
    if state == "00000":
        require(status == "valid" and report["catalogUnchanged"]
                and report["typePrecision"] == "exact" and report["evidence"] == "declarative-derivation",
                (sql, report, native))
    else:
        require(status == "invalid" and report["evidence"] == "none" and "outputColumns" not in report,
                (sql, report, native))
    if report["profile"] == PROFILE:
        expected = dict(parameterOids=params, suppliedOids=[], fields=[dict(name=n, typeOid=t) for n, t in fields])
        require(report["sessionParameters"] == expected, (sql, native, report))
        if status == "valid":
            labels = {16: "bool", 19: "name", 20: "bigint", 23: "int32", 25: "text", 26: "oid"}
            names = dict(labels)
            names.update({16: "boolean", 23: "integer"})
            for scalar, array in TYPES.items():
                labels[array] = names[array] = names[scalar] + "[]"
            require(report["inferredParameterTypes"] == [names[i] for i in params] and
                    report["sqlOutputTypes"] == [names[i] for _, i in fields] and
                    report["outputColumns"] == [dict(name=n, type=labels[t], nullable=True) for n, t in fields],
                    (sql, native, report))
            return "descriptor"
    require(status == "invalid", (sql, native, report))
    code = report["diagnostic"]["code"]
    if code == "postgresql." + state:
        return "sqlstate"
    # Earlier declarative errors preempt parameter inference. Check them
    # against their native classes and count them outside SQLSTATE matches.
    classes = {"array_constructor_type": {"42P18", "42804", "42846"}, "cast_signature": {"42846"},
               "array_constructor_cast": {"42846"}}
    require(report["profile"] != PROFILE and state in classes.get(code, set()), (sql, native, report))
    return "generic"


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    grid, stress = queries(), nested_queries()
    require(len(grid) == 1508 and len(stress) == 7491, "source population changed")
    inputs = grid + stress
    fresh = typed(binary, path, inputs, None)
    pairs = [(q, row["canonical"]) for q, row in zip(inputs, fresh, strict=True)]
    canonical = [s for _, s in pairs]
    rendered = typed(binary, path, canonical, None)
    records = [a["static"] for a in fresh]
    for q, a, b in zip(inputs, fresh, rendered, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and a["static"] == b["static"],
                ("roundtrip", q, a["canonical"]))
    del fresh, rendered
    with local_cluster(args.local_bin.resolve()) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        references = inventory(db)
        native = [observe(db, sql) for pair in pairs for sql in pair]
    require(native[::2] == native[1::2], "canonical server observations changed")
    schemas = {"fresh": records, "explicit": paired(binary, path, [s for pair in pairs for s in pair],
                                                   {"tables": []})[::2]}
    richer = paired(binary, path, [s for pair in pairs[:len(grid)] for s in pair],
                    {"tables": [], "rawModeVariables": ["v"]})
    rich = fingerprint(richer)
    require(rich == "c39d55372ac0186fb7dbc1624ed44a02969444d7b47e5b090b63bc05496fb191", "richer catalog drift")
    for i, (expr, (oid, collation)) in enumerate(zip(constructors(), references["fields"], strict=True)):
        pos = grid.index(f"SELECT current_schemas($1) AS s, {expr} AS v")
        for rows in schemas.values():
            require(rows[pos]["outputCollations"] == ["C", {0: None, 100: "default", 950: "C"}[collation]]
                    and rows[pos]["sessionParameters"]["fields"][1]["typeOid"] == oid, ("collation", i, rows[pos]))
    comparisons = {}
    for name, low, high, syntax, reference, expected in [
        ("operators", 0, len(grid), "12d656e9aa1ef96b30b5874d0548148496836136647b040f3214096587f09a12",
         "251185361d97e596fed1160847a3045c6d1d64ca0c816ce0a8555aee45923f3c",
         dict(descriptor=619, sqlstate=853, generic=36)),
        ("nested", len(grid), len(inputs), "d437a1c2c81cab5a884aa148e63ac223d450073f719fbaac69acb9c7e7a8440e",
         "6dca35f78e20237ce1e6d94ee570f23e6530f4de0fb574618bbde0dba4822773",
         dict(descriptor=796, sqlstate=6595, generic=100)),
    ]:
        observations = native[2 * low:2 * high]
        require(fingerprint(pairs[low:high]) == syntax and fingerprint(observations) == reference,
                ("population or native result changed", name))
        profiles = {}
        for mode, rows in schemas.items():
            counts = Counter(compare(rows[i], native[2*i], inputs[i]) for i in range(low, high))
            require(counts == expected, (name, mode, counts))
            profiles[mode] = dict(counts=counts, reportsSha256=fingerprint(rows[low:high]))
        comparisons[name] = dict(queries=high-low, profiles=profiles, pairsSha256=syntax, nativeSha256=reference,
                                 states=Counter(s for s, _, _ in observations[::2]))
    require(before == digest(binary), "parser changed during comparison")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), inventory=references,
                comparisons=comparisons, distinctSources=len(set(inputs)), nativeParseAttempts=len(native),
                richerReports=len(richer), richerSha256=rich)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as folder:
        result = run(opts, Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["distinctSources"], "session array queries,", result["nativeParseAttempts"], "Parse attempts")
