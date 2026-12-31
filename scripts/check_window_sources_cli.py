#!/usr/bin/env python3
"""Parse and describe conditional EXPLAIN and window queries without running them."""
from check_call_actions_cli import describe
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, previous as earlier_checked
from check_stock_call_inputs_cli import ids
from transition_replay import changed_inputs, replay


INDICES = ids("""
    10583-10616 10643-10644 10732-10734 10743 11041 11044-11045 11146-11147 11173 11211-11213
    15330-15331 15336-15338 25073 30056 30060 30080 30100 30103-30104 30109 30119-30120 30134 30343
    30357 30364-30365 30371 30420 30423 30734 30738 30758-30759 30765-30766 30768 30779 30809-30811
    30818 30850-30851 30864 30868 30871 30886 30914-30916 30938 30980 35179 35181
""")
ERRORS = {
    "42P01": ids("""
        10583-10616 10643-10644 10732-10734 10743 11041 11044-11045 30056 30080 30100 30109 30119-30120
        30134 30343 30357 30364-30365 30371 30423 30768 30779 30818 30864 30886 30915-30916
    """),
    "42883": ids("""
        11146-11147 11211-11213 15330-15331 15336-15338 25073 30060 30103-30104 30738 30765-30766
        30809-30811 30850-30851 30871 30914 30980 35179 35181
    """),
    "3F000": ids("11173"),
    "42704": ids("30420 30734"),
}
MESSAGES = {
    "aggregate": "Independent aggregate and grouped-query rules are not implemented yet",
    "aggregate_query": "Expected aggregate or grouped input-column projections in a SELECT with FROM and WHERE",
    "aggregate_representation": "Query fields must have an exact PostgreSQL representation",
    "cast_type": "Cast target is outside the concrete PostgreSQL scalar profile",
    "function_signature": "User-defined functions and other built-ins require a separate signature profile",
    "lateral_source": "Independent correlated LATERAL source rules are not implemented yet",
    "relation_source": "A derived alias or sampling method needs its source descriptor",
    "set_returning_select": "Expected direct unnest targets in a plain SELECT",
    "table_function_descriptor": "Require a resolved positional table function and concrete result descriptor",
    "window.declarations": "window aggregate or callable signature",
    "window_query": "This profile supports direct window-function projections in a plain SELECT with FROM and WHERE",
}
PINS = (
    "e9ab1569a23608525518dbe7cb2b3de96d6f8d70bcd0a91b7df5ea610ca49bc6",
    "e723d9d5e4dd0e2edef0e3c57d6281d7b9bb158af26599c50df448f6f7ade8ae",
    "0512683fd17db543107675a21fdab9ded46eb6411545c29a9e56e0395e6c2372",
    "163d21b78c48b7895cf963a9df782f61c622e69685d6d823ecef1d17bd8a1348",
)
LIST_SYNTAX = (
    "51fa31e99bc542e7e3a74d17f7987640e98f13ce1d70ebe975af8cf80047aef6",
    "b20caaa36f25847be034fd6eb15c8da414645cec4d7db4c40b9eda320a3f7310",
)
CHECKED = "de9507e9c15c222eee430e41617c3c211724ae49656be3ad8079c6f12dca0516"


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if "querySource" not in row:
        return row
    code = row["querySource"]["priorReason"]
    return dict(assurance="declarative", diagnostic=dict(code=code, message=MESSAGES[code]),
                evidence="none", profile=row["profile"], status="unsupported")


# Other compact SELECT replays cover subsets of the same eight queries.
# Verify the new lookup before comparing their preceding full reports.
AGGREGATES = {
    15330: "logging_agg_strict", 15331: "logging_agg_strict", 15336: "logging_agg_strict",
    15337: "logging_agg_nonstrict", 15338: "logging_agg_nonstrict", 25073: "sum_int_randomrestart",
    35179: "first_el_agg_any", 35181: "first_el_agg_f8",
}


def restore_windows(indexed, count):
    shared = [(i, row) for i, row in indexed if i in AGGREGATES]
    require(len(shared) == count, ("window coverage changed", count))
    for i, row in shared:
        reason = "window_query" if i == 25073 else "window.declarations"
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql.42883" and
                row["querySource"] == dict(priorReason=reason, sqlstate="42883", lookup="routine-or-type",
                                           name=AGGREGATES[i]) and row["externalConditions"], (i, row))
    return [(i, previous(row) if i in AGGREGATES else row) for i, row in indexed]


def both_tiers(binary, path, pairs, rows):
    if all(r["status"] == "unsupported" for r in rows):
        # The legacy checked path for EXPLAIN stopped at the expanded checker.
        earlier_checked(binary, path, pairs, rows, CHECKED)
    else:
        direct(binary, path, pairs, rows)


def observe(db, ast, query):
    state, info = describe(db, query)
    return dict(state=state, columns=info if state == "00000" else [], message=None if state == "00000" else info)


def inspect(row, native):
    action = row["querySource"]
    require((action["sqlstate"] or "00000") == native["state"], (action, native))
    if native["state"] == "00000":
        require(action["rule"] in {"table-function", "with-query"} and
                native["columns"] == [["QUERY PLAN", 25, -1]] and
                row["outputColumns"] == [dict(name="QUERY PLAN", type="text", nullable=False)] and
                row["outputCollations"] == ["default"] and
                row["catalogUnchanged"], (row, native))
    elif action.get("rule") == "lateral":
        require(native["state"] in ("42P01", "42883"), native)
    else:
        require(action["lookup"] == {"42P01": "relation", "42883": "routine-or-type",
                                    "3F000": "schema", "42704": "type"}[native["state"]] and
                action["name"] and action["name"] in native["message"], (row, native))


def controls(args, db, path):
    missing = ("EXPLAIN (COSTS OFF) SELECT * FROM (SELECT x, row_number() OVER (ORDER BY x) rn "
               "FROM window_input) w WHERE rn < 3")
    unknown = "SELECT probe_agg(i) OVER (ORDER BY i) FROM generate_series(1, 3) i"
    queries = [missing, unknown]
    for doc, sql, state in zip(typed(args.binary, path, queries, EMPTY), queries, ["42P01", "42883"], strict=True):
        native = observe(db, None, sql)
        require(native["state"] == state, (sql, native))
        if not args.baseline:
            inspect(doc["static"], native)
    # Change one inventory at a time. A stocked table or custom aggregate
    # makes the corresponding lookup succeed. No statement runs the query.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE window_input(x int)")
        db.execute("CREATE AGGREGATE probe_agg(int) (sfunc=int4pl, stype=int)")
        require(all(describe(db, q)[0] == "00000" for q in queries), "stock assumption did not matter")
    schema = dict(tables=[dict(name="window_input", columns=[dict(name="x", type="INTEGER")])])
    for env in (schema, dict(EMPTY, application="external")):
        for doc in typed(args.binary, path, queries, env):
            require("querySource" not in doc["static"], doc)
    valid = ["SELECT row_number() OVER (ORDER BY i) FROM generate_series(1, 3) i",
             "EXPLAIN SELECT row_number() OVER (ORDER BY i) FROM generate_series(1, 3) i"]
    for doc in typed(args.binary, path, valid, EMPTY):
        require(doc["static"]["status"] == "valid" and "querySource" not in doc["static"], doc)


if __name__ == "__main__":
    replay(__doc__, INDICES, [], PINS, previous, changed(), observe, inspect, controls, direct_check=both_tiers,
           list_syntax=LIST_SYNTAX)
