#!/usr/bin/env python3
"""Verify conditional domain changes, implicit arrays and constraint metadata on PostgreSQL 16.15."""
import json

from check_definition_prerequisites_cli import paired
from check_domain_definitions_cli import DOMAIN_ROWS, projection
from check_postgresql_grammar_cli import require
from check_type_definitions_cli import predicate
from transition_replay import changed_inputs, execute, replay


INDICES = [
    105, 106, 107, 108, 109, 110, 111, 3051, 3052, 3053, 3054, 3055, 3056, 3057, 3058, 3059, 3060, 3061,
    3062, 3063, 3064, 3065, 3066, 3067, 3068, 3069, 3070, 3071, 3072, 3073, 3074, 3075, 3076, 3077,
    3078, 3079, 3080, 3081, 3082, 3083, 3084, 3085, 3086, 3087, 3088, 3089, 3090, 3091, 3092, 3093,
    3094, 8265, 25237, 25238, 25239, 25240, 25241, 25242, 25243, 25244, 25245, 25246, 25247, 25248,
    25249, 25250, 25251, 25252, 25253, 25254, 25255, 25256, 25257, 25258, 25259, 25260, 25261, 25262,
    26174, 26175, 26176, 26177, 26178, 26179, 26180, 26181, 26182, 26183, 26184, 26185, 26186, 26187,
    26188, 26189, 26190, 26191, 26192, 26193, 26194, 26195, 26196, 26197, 26198, 26199, 26200, 26201,
    26202, 26203, 26204, 26205, 26206, 26207, 26208, 26209, 26210, 26211, 26212, 26213, 26214, 26215,
    26216, 26217, 26218, 26219, 26220, 26221, 26222, 26223, 26224, 26225, 26226, 26227, 26228, 26229,
    26230, 26231, 26232, 26233, 26234, 26235, 26236, 26237,
]
GENERATED = [
    20, 60, 143, 144, 146, 147, 148, 945, 1398, 1399, 1400, 1402, 1403, 1407, 1411, 1415, 1422, 1429,
    1495, 1496, 1497, 1498, 1499, 1500, 1501, 1502, 1503, 1504, 1505, 1506, 1507, 1508, 1509, 1510,
    1511, 1512, 1513, 1514, 1515, 1631, 4775, 4776, 4777, 4778, 4779, 4780, 4781, 4782, 4783, 4784,
    4786, 4787, 4788, 4789, 4790, 4791, 4792,
]
ERRORS = {
    "42704": [111, 3053, 3056, 3067, 3072, 3074, 3075, 3078, 3079, 3080, 3081, 3082, 3089, 3092, 25241,
              25242, 25246, 25252, 25256, 25262, 26175, 26178, 26179, 26180, 26186, 26187,
              26188, 26191, 26203, 26204, 26209, 26210, 26212, 26215, 26225],
    "42804": [3087, 3088, 25247, 25248],
    "42809": [106, 25243, 25244, 25245],
    "42883": [3059, 3060, 26206, 26220, 26221],
    "42P01": [26184],
}
PAIRS = "ce4e7560e6fd67429c1806be1ff343e2c1b8e55db32ce3bde76e19abe487f2f0"
TREES = "8de1ac69fe6ceb8e9375fc80790f674a89db5f72dd313fee331e0abaf908f68a"
PRIOR = "d54bc11bcb79a3958b2b5da2226c31bc7f0a0dd55a104f8e20b96f2065a79fc5"
NATIVE = "e545917b8be810acae57f2656e30d032fda1efe11237521e33534d7124bf293e"
DOMAIN_QUERY = DOMAIN_ROWS.replace("(n.nspname='public' OR n.oid=pg_my_temp_schema())",
                                   "n.nspname NOT IN ('information_schema','pg_catalog')")


def previous(row):
    if row["profile"] == "sqlean-pg16-type-definitions-v0.1":
        reason = dict(code="type_definition.catalog", message="Supply the complete name, type and dependency inventory")
    else:
        reason = dict(code="domain.catalog", message="Supply the domain type, schema, collation and value inventory")
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def prerequisites(i, row):
    """Check the decision and recover its original independent obligations."""
    if int(i) not in GENERATED:
        require("domainTransition" not in row, (i, row))
        return row
    state = row["domainTransition"]["sqlstate"]
    require(row["externalConditions"] and row["status"] == ("invalid" if state else "valid")
            and row.get("diagnostic", {}).get("code") == ("postgresql." + state if state else None), (i, row))
    return previous(row)


def changed():
    return changed_inputs(INDICES, ERRORS)


def domain_rows(db):
    rows, = db.execute(DOMAIN_QUERY).fetchone()
    for row in rows:
        if row["id"]["schema"].startswith("pg_temp_"):
            temp, = db.execute("SELECT nspname FROM pg_namespace WHERE oid=pg_my_temp_schema()").fetchone()
            for key in ("id", "array"):
                require(row[key]["schema"] == temp, row)
                row[key]["schema"] = "pg_temp"
    return rows


def observe(db, ast, query):
    from psycopg import sql
    if "writtenDomain" in ast:
        cmd = ast["writtenDomain"]["command"]
        creating = "create" in cmd["edit"]
        path = cmd["path"]
    else:
        cmd = ast["typeDefinition"]["command"]
        creating = "createDomain" in cmd["action"]
        path = [x for x in (cmd["schema"], cmd["name"]) if x is not None]
    schema = path[0] if len(path) == 2 else "public"
    with db.transaction(force_rollback=True):
        if schema not in ("public", "pg_temp"):
            db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(schema)))
        if not creating:
            require(execute(db, query) == "42704", ("missing domain", query))
            db.execute(sql.SQL("CREATE DOMAIN {} AS integer").format(sql.Identifier(*path)))
        before = domain_rows(db)
        state = execute(db, query)
        after = domain_rows(db)
        return dict(schema=schema, before=before, state=state, after=after)


def inspect(row, native):
    action = row["domainTransition"]
    require((action["sqlstate"] or "00000") == native["state"] and action["schema"] == native["schema"], action)
    for phase in ("before", "after"):
        data = action[phase]
        expected = projection(data)
        actual = json.loads(json.dumps(native[phase]))
        require(len(data["types"]) == 2 * len(expected) == 2 * len(actual), action)
        for entry, stored in zip(data["domains"], actual, strict=True):
            require(entry["values"] == [], entry)
            names = {c["name"] for c in entry["constraints"]}
            stored["checks"] = [(n, valid, predicate(expr) if n in names else expr)
                                for n, valid, expr in stored["checks"]]
            domain, array = data["types"]
            require(domain["kind"] == "d" and array["kind"] == "b" and domain["array"] == array["id"]
                    and domain["collation"] == array["collation"] == stored["collation"], data)
        require(actual == expected, (actual, expected))


def controls(args, db, path):
    # ALTER checks must change their answer when dependent values or a
    # visible function exist. Explicit catalog inputs retain priority.
    with db.transaction(force_rollback=True):
        db.execute("CREATE DOMAIN witness_1 AS integer")
        db.execute("CREATE TABLE cells(v witness_1)")
        db.execute("INSERT INTO cells VALUES (-1), (NULL)")
        statements = ["ALTER DOMAIN witness_1 SET NOT NULL",
                      "ALTER DOMAIN witness_1 ADD CONSTRAINT pos CHECK (VALUE > 0)",
                      "ALTER DOMAIN witness_1 ADD CONSTRAINT pos CHECK (VALUE > 0) NOT VALID"]
        for text, state in zip(statements, ("23502", "23514", "00000"), strict=True):
            require(execute(db, text) == state, text)
        require(execute(db, "ALTER DOMAIN witness_1 VALIDATE CONSTRAINT pos") == "23514", "dependent values")
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE pair AS (r integer, i integer)")
        db.execute("CREATE DOMAIN witness_1 AS pair")
        require(execute(db, "ALTER DOMAIN witness_1 ADD CONSTRAINT good CHECK ((VALUE).r > 0)") == "00000",
                "composite projection")
    if args.baseline:
        return
    texts = ["ALTER DOMAIN witness_1 ADD CHECK ((VALUE).r > 0)",
             "ALTER DOMAIN witness_1 ADD CHECK (VALUE[1] > 0)",
             "ALTER DOMAIN witness_1 ADD CHECK (VALUE > 0)",
             "CREATE DOMAIN k AS numeric(8,2)[]", "CREATE DOMAIN x AS int COLLATE \"POSIX\""]
    _, compact = paired(args.binary, path, dict(tables=[]), texts)
    require([r["domainTransition"]["sqlstate"] for r in compact] == ["42809","42804",None,None,"42804"], compact)
    _, richer = paired(args.binary, path, dict(tables=[], domainState={}), texts)
    require(all("domainTransition" not in r for r in richer), richer)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, (PAIRS, TREES, PRIOR, NATIVE), previous, changed(), observe, inspect, controls)
