#!/usr/bin/env python3
"""Check stock ranges, domain identities and query analysis on PostgreSQL 16.15."""
from check_call_actions_cli import describe
from check_catalog_projection_cli import attributes
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, corpus, previous as earlier_checked
from check_stock_call_inputs_cli import ids
from transition_replay import changed_inputs, execute, replay

INDICES = ids("""
    15352-15353 18763 18941 19079 19185 20901 21509 21554 21962-21963 21971-21972
    21987 21989 21992 21999 22014 22619-22620 22622-22631 23426 25150 25182
    27078-27079 34641 35316-35325 35332-35337 36263-36264 36386-36387 36471-36472
    36588-36589 36596 36602-36603 36870 36950 36961
""")
ERRORS = {
    "42883": [18941, 25150, 25182, 36386, 36387, 36471, 36472],
    "42P01": [21962, 21963, 21999, 36950],
    "42704": [21971, 21972, 27078, 27079],
}
PINS = (
    "63a0dbe33f2b4f552d76c7f822d9a1d0ebc0c1c7b00d2ea3caf18eaf7edc0a30",
    "e409d0fc71ade567d8eee42284cc6a12c5cfc10923b5975840c758b81abc9f1c",
    "f2c938c0882f625f91cdd2dba82f6c96618e1ddf36ad2647daafc03213542efc",
    "68a16246562c650c69504d943b78b449d08aec163c84fcbf6f52998d412d814f",
)
LIST_SYNTAX = (
    "47c0f02e934fff08a1efbd041bdb440e219a816db9022e85359939df97f41b36",
    "b260fff51a5bf516cc9331fecc02b31d01e10e149d4b952e137c4d59efe49ec8",
)
OIDS = {'"char"': 18, "aclitem": 1033, "bit(32)": 1560, "bool": 16, "name": 19,
        "oid": 26, "regclass": 2205, "regproc": 24, "regtype": 2206, "smallint": 21,
        "text": 25, "varchar": 1043, "varchar(3)": 1043}
DOMAINS = {"information_schema.character_data": 13327, "information_schema.sql_identifier": 13329,
           "information_schema.yes_or_no": 13337}
COLLATIONS = {None: 0, "C": 950, "default": 100}


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if "systemSource" not in row:
        return row
    code = row["systemSource"]["priorReason"]
    if code == "system_view_snapshot":
        message = "Supply a captured informationSchema catalog snapshot"
    elif row["profile"] == "sqlean-pg16-system-catalog-v0.1":
        message = ("Supply all stock system relation fields, effective visibility, "
                   "and an unshadowed pg_catalog function environment")
    else:
        message = "Grouping over system relations needs a system catalog snapshot"
    return dict(assurance="declarative", diagnostic=dict(code=code, message=message),
                evidence="none", profile=row["profile"], status="unsupported")


def both_tiers(binary, path, pairs, rows):
    if all(r["status"] == "unsupported" for r in rows):
        # Some older executable checks stopped at the expanded parser.
        earlier_checked(binary, path, pairs, rows, "7926f7d54bfed909d2257391f0b723ca01c930e71f361dfe02639449e761d1f4")
    else:
        direct(binary, path, pairs, rows)


def observe(db, ast, query):
    # PREPARE of utility SQL alone would miss the view transformation.
    if "view" in ast:
        with db.transaction(force_rollback=True):
            return dict(state=execute(db, query))
    state, info = describe(db, query)
    if state != "00000":
        return dict(state=state)
    return dict(state=state, columns=info, attributes=attributes(db, query, len(info)))


def inspect(row, native):
    contract = row["systemSource"]
    require((contract["sqlstate"] or "00000") == native["state"] and contract["relations"], contract)
    if native["state"] != "00000":
        require(contract["rule"] in ("regclass", "binding", "operand", "view-query") and
                "outputColumns" not in row and "sqlOutputTypes" not in row, row)
        return
    # Wire protocol exposes base types. A view over the same expression
    # independently checks its domain identity, typmod and collation.
    columns = row["outputColumns"]
    types = row.get("sqlOutputTypes", [c["type"] for c in columns])
    require(row["catalogUnchanged"] and columns and
            ("sqlOutputTypes" in row) == (contract["rule"] == "information-schema"), row)
    for c, typ, coll, desc, stored in zip(columns, types, row["outputCollations"], native["columns"],
                                          native["attributes"], strict=True):
        oid = OIDS[c["type"]]
        mod = {"bit(32)": 32, "varchar(3)": 7}.get(c["type"], -1)
        require(typ == c["type"] or typ in DOMAINS, (typ, c))
        require(desc == [c["name"], oid, mod] and
                tuple(stored) == (DOMAINS.get(typ, oid), -1 if typ in DOMAINS else mod, COLLATIONS[coll]),
                (c, desc, typ, stored, coll))


def descriptor(db, relation):
    rows = db.execute("""
        SELECT c.relkind, a.attname, a.atttypid, NOT a.attnotnull, a.attcollation
          FROM pg_catalog.pg_class c
          JOIN pg_catalog.pg_namespace n ON n.oid=c.relnamespace
          JOIN pg_catalog.pg_attribute a ON a.attrelid=c.oid
         WHERE n.nspname=%s AND c.relname=%s AND a.attnum>0 AND NOT a.attisdropped
         ORDER BY a.attnum
    """, (relation["schema"], relation["name"])).fetchall()
    require(rows and rows == [(relation["kind"], c["name"], c["oid"], c["nullable"],
                               COLLATIONS[c["collation"]]) for c in relation["columns"]], (relation, rows))


def controls(args, db, path):
    view = "SELECT is_identity FROM information_schema.columns WHERE table_name='x'"
    missing = "SELECT probe_missing(oid) FROM pg_class"
    queries = [view, missing]
    for context in (dict(EMPTY, informationSchema={}), dict(EMPTY, postgresSystemCatalog={}),
                    dict(EMPTY, rawModeVariables=["x"]), dict(tables=[dict(name="other", columns=[])])):
        for doc in typed(args.binary, path, queries, context):
            require("systemSource" not in doc["static"], doc)
    with db.transaction(force_rollback=True):
        db.execute("CREATE FUNCTION probe_missing(oid) RETURNS oid LANGUAGE SQL AS 'SELECT $1'")
        require(describe(db, missing) == ("00000", [["probe_missing", 26, -1]]), missing)
    if args.baseline:
        return
    inputs = corpus()
    seen = {}
    for doc in typed(args.binary, path, [inputs[i] for i in INDICES], EMPTY):
        for item in doc["static"]["systemSource"]["relations"]:
            key = item["schema"], item["name"]
            if key not in seen:
                descriptor(db, item)
            require(seen.setdefault(key, item) == item, key)
    require(len(seen) == 17, sorted(seen))
    valid, invalid = typed(args.binary, path, queries, EMPTY)
    for doc in (valid, invalid):
        native = observe(db, doc["ast"], doc["source"])
        require(doc["static"]["status"] == ("valid" if native["state"] == "00000" else "invalid"), doc)
        inspect(doc["static"], native)


if __name__ == "__main__":
    replay(__doc__, INDICES, [], PINS, previous, changed(), observe, inspect, controls, direct_check=both_tiers,
           list_syntax=LIST_SYNTAX)
