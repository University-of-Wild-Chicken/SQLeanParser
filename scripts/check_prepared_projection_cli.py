#!/usr/bin/env python3
"""Replay prepared projections in a private PostgreSQL 16.15 cluster."""

from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [5205, 5294, 6721, 6723, 7050, 7464, 7465, 10549, 10552, 10556, 10558, 27864, 30435]
GENERATED = [365, 366, 4899, 4900, 4909, 4910, 4911, 4912, 4913, 4914, 4915, 4917, 4918, 4919, 4920, 4921, 4922, 4923, 4924, 4925, 4927, 4928]
PINS = (
    "d8ce8cb8dfd09d293e4e31636da22cae88a9c21078eab00c16091ef36d801241",
    "9270c1e198b9bfc063408c332c9e0632b8fb3586666ec8f968753e78603c386b",
    "ea9107a5fb67b4e5b4dd0b47eab661475fa30a36740fe167814b11902dceebc4",
    "4386ccccdc71888aeae199af42fa55a9c8b1203de76c84d982c6b8ce78d594af",
)


def changed():
    return changed_inputs(INDICES, {"42704": [7050]})


def previous(row):
    return dict(assurance="declarative", diagnostic=dict(
        code="execute_into.coverage",
        message="Supply the materialization catalog, effective tablespaces, access method and session namespace"),
        evidence="none", profile=row["profile"], staticContract=row["staticContract"], status="unsupported")


def observe(db, ast, query):
    from psycopg import sql
    cmd = ast.get("explainCommand", {}).get("child", ast)["executeInto"]["cmd"]
    name = cmd["target"]["name"]
    types = [{"int": "int4", "text": "text"}[next(iter(arg["value"]))] for arg in cmd["args"]]
    select = "SELECT " + (", ".join(f"${i} AS c{i}" for i in range(1, len(types)+1)) or "1 AS c1")
    params = "(" + ", ".join(types) + ")" if types else ""
    statement = sql.Identifier(cmd["prepared"])
    db.execute(sql.SQL("PREPARE {}" + params + " AS " + select).format(statement))
    try:
        with db.transaction(force_rollback=True):
            if cmd["target"]["schema"]:
                db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(cmd["target"]["schema"])))
            result = dict(projection=select, parameters=types, state=execute(db, query))
            relation = db.execute("""
                SELECT CASE WHEN n.oid=pg_my_temp_schema() THEN 'pg_temp_1' ELSE n.nspname END,
                    pg_get_userbyid(c.relowner), c.relpersistence, am.amname, c.reltablespace
                FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
                JOIN pg_am am ON am.oid=c.relam WHERE c.relname=%s AND c.relkind='r'""", (name,)).fetchall()
            if not relation:
                return result
            (schema, owner, persistence, method, ts), = relation
            ref = sql.Identifier("pg_temp" if schema == "pg_temp_1" else schema, name)
            cols = db.execute("""
                SELECT attname, upper(format_type(atttypid,atttypmod)), NOT attnotnull, collname
                FROM pg_attribute LEFT JOIN pg_collation ON attcollation=pg_collation.oid
                WHERE attrelid=%s::regclass AND attnum>0 AND NOT attisdropped ORDER BY attnum""",
                (ref.as_string(db),)).fetchall()
            values = db.execute(sql.SQL("TABLE {}").format(ref)).fetchall()
            result.update(owner=owner, columns=[dict(name=n, type=t, nullable=b, collation=c)
                                               for n, t, b, c in cols],
                          rows=[list(map(str, row)) for row in values],
                          placement=dict(schema=schema, name=name, persistence=persistence, tablespace=ts,
                                         accessMethod=method, options=[], onCommit=None))
            return result
    finally:
        db.execute(sql.SQL("DEALLOCATE {}").format(statement))


def inspect(row, native):
    cert = row["preparedProjection"]
    req = row["staticContract"]
    run = req["mode"] != "plan"
    require(cert["run"] == run and cert["parameters"] == native["parameters"] and
            cert["projection"] == native["projection"] and
            cert["sqlstate"] == (None if native["state"] == "00000" else native["state"]) and
            cert["placement"] == native.get("placement"), (cert, native))
    if native["state"] == "00000":
        require(row["catalogUnchanged"] != run and
                [c["name"] for c in row["outputColumns"]] == ([] if req["mode"] == "create" else ["QUERY PLAN"]), row)
    if "placement" in native:
        store, = cert["after"]["stores"]
        require(run and store["id"] == {k: native["placement"][k] for k in ("name", "schema")} and
                all(store[k] == native[k] for k in ("owner", "columns", "rows")), (store, native))
    else:
        require(cert["after"] is None and (not run or native["state"] != "00000"), cert)


def controls(args, db, path):
    from check_domain_production_pairs_cli import typed
    controls = ["CREATE TABLE dst AS EXECUTE src(DEFAULT)", "CREATE TABLE dst AS EXECUTE src(1+1)"]
    from check_schema_materialization_cli import check_decision
    for text, doc in zip(controls, typed(args.binary, path, controls, dict(tables=[])), strict=True):
        if args.baseline:
            require(doc["static"]["status"] == "unsupported", doc)
        else:
            for spelling in (text, doc["canonical"]):
                require(execute(db, spelling) == "26000", spelling)
            check_decision(doc["static"], "26000")
        require("preparedProjection" not in doc["static"], doc)
    require(not db.execute("SELECT 1 FROM pg_prepared_statements").fetchall(), "registry leak")


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
