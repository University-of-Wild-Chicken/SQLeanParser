#!/usr/bin/env python3
"""Standalone cursor analysis, transaction precedence and portal descriptors on PostgreSQL 16.15."""
from copy import deepcopy

from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY
from transition_replay import changed_inputs, replay

INDICES = [8315, 8317, 8318, 8319, 8323, 8324, 8343, 29019, 29020, 29021, 29023, 29024, 29032]
GENERATED = [88, 5296, 5297, 5298, 5299, 5300, 5301, 5302, 5303, 5304, 5306, 5307, 5308, 5310, 5311, 5312, 5313, 5314, 5315, 5316, 5317, 5318, 5319, 5320, 5321, 5322, 5324, 5325, 5326, 5328]
PINS = (
    "b5d4770b1f6ae6aa4b8a4e0f8a283182ce25813a95edcd177b1b5c470d272290",
    "a48f1129fc7244a134ecc971b36e0366f396ffea089f51e790354ee6e9a757e0",
    "5c38e7a790a4f858dd41a4882fe758ce5427792a472a2a0936fc8dc09e025934",
    "49e95600d16d6401dadbe2c969fb5b81692e5fa9a65b81ddc835dfdacce8d5c5",
)
ERRORS = {'42883': [8315, 29019, 29023], '25P01': [8343, 29020, 29021, 29024, 29032]}

def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if "cursorDeclaration" not in row:
        return row
    keep = {k: row[k] for k in ("assurance", "profile", "staticContract") if k in row}
    old = dict(keep, status="unsupported", evidence="none", diagnostic=dict(code="cursor_environment",
                message="Supply cursorState with transaction phase and cursor registry"))
    return dict(sorted(old.items()))


def spelling(row, sql):
    result = deepcopy(row)
    if "outputCursorState" in result:
        portal, = result["outputCursorState"]["cursors"]
        portal["sql"] = sql
    return result


def restore(binary, path, texts, expected):
    """Bind every new declaration before replaying historical report pins."""
    forms, saved = [], []
    for env in (EMPTY, dict(EMPTY, rawModeVariables=[])):
        left = typed(binary, path, texts, env)
        right = typed(binary, path, [r["canonical"] for r in left], env)
        rows = [row["static"] for row in left]
        require(sum("cursorDeclaration" in r for r in rows) == expected, "cursor overlap changed")
        for a, b in zip(left, right, strict=True):
            require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                    and spelling(a["static"], b["source"]) == b["static"], a["source"])
        if not saved:
            forms, saved = [r["canonical"] for r in left], rows
        else:
            require(saved == rows, "cursor raw mode drift")
    return forms, [previous(row) for row in saved]


def spellings(binary, path, pairs, docs, baseline):
    for env in [EMPTY, dict(EMPTY, rawModeVariables=[])]:
        for n in [1, 2]:
            inputs = [p[n] for p in pairs]
            rows = typed(binary, path, inputs, env)
            for q, old, new in zip(inputs, docs, rows, strict=True):
                require(old["ast"] == new["ast"] and old["canonical"] == new["canonical"]
                        and spelling(old["static"], new["source"]) == new["static"], (env, q, new["static"]))


def tiers(binary, path, pairs, rows):
    for n in [1, 2]:
        direct(binary, path, [(p[0], p[n], p[n]) for p in pairs],
               [spelling(row, p[n]) for row, p in zip(rows, pairs, strict=True)])


def observe(db, ast, query):
    import psycopg
    from psycopg import sql
    decl = ast["cursor"]["command"]["declare"]["definition"]
    name = decl["name"]
    require(db.autocommit and not db.execute("SELECT name FROM pg_cursors").fetchall(), name)
    try:
        db.execute(query)
    except psycopg.Error as error:
        require(not db.execute("SELECT name FROM pg_cursors").fetchall(), query)
        return dict(state=error.sqlstate, hold=bool(decl["hold"]), name=name)
    try:
        row, = db.execute("SELECT name, is_holdable, is_binary, is_scrollable FROM pg_cursors").fetchall()
        require(row[0] == name and row[1] == decl["hold"] is True, row)
        cur = db.execute(sql.SQL("FETCH FORWARD 0 FROM {}").format(sql.Identifier(name)))
        output = [[c.name, c.type_code] for c in cur.description or []]
        return dict(state="00000", name=name, hold=True, binary=row[2], scrollable=row[3], output=output)
    finally:
        db.execute(sql.SQL("CLOSE {}").format(sql.Identifier(name)))


def inspect(row, native):
    opened = native["state"] == "00000"
    require(row["cursorDeclaration"] == dict(name=native["name"], hold=native["hold"],
                initialPhase="idle", opened=opened), (row, native))
    if opened:
        state = row["outputCursorState"]
        portal, = state["cursors"]
        require(state["transaction"] == "idle" and portal["committed"] and portal["position"] == "before"
                and (portal["scrollable"] is None or portal["scrollable"] == native["scrollable"])
                and [[c["name"], {"int32": 23}[c["type"]]] for c in portal["outputColumns"]] == native["output"],
                (native, state))
    else:
        require("outputCursorState" not in row, row)


def controls(args, db, path):
    query = "DECLARE cur CURSOR FOR SELECT 7"
    active = dict(EMPTY, cursorState=dict(transaction="active", readOnly=False, cursors=[]))
    doc, = typed(args.binary, path, [query], active)
    require(doc["static"]["status"] == "valid" and "cursorDeclaration" not in doc["static"], doc)
    with db.transaction(force_rollback=True):
        db.execute(query)
        require(db.execute("FETCH cur").fetchall() == [(7,)], query)
    if not args.baseline:
        for no_hold in ["", "WITHOUT HOLD", "WITH HOLD"]:
            query = f"DECLARE probe CURSOR {no_hold} FOR SELECT unavailable_cursor_function()"
            doc, = typed(args.binary, path, [query], EMPTY)
            require(observe(db, doc["ast"], query)["state"] == "42883"
                    and doc["static"]["diagnostic"]["code"] == "postgresql.42883", doc)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls,
           direct_check=tiers, spelling_check=spellings)
