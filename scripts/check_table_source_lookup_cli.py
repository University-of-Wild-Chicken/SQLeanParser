#!/usr/bin/env python3
"""Compare stock range lookups, enclosing utility commands and SQL body validation."""
import re

from check_call_actions_cli import describe
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, previous as prior_reports
from check_stock_call_inputs_cli import ids
from transition_replay import changed_inputs, replay


INDICES = ids("""
    3732 8233-8250 17166 17227 17474 17478 17539 17598 17635 17744 17797-17817 17821 18353 18892-18893
    19174 21000 25171 28558 28569-28570 28574 28956-28957 32447 32451-32452 32454 32463-32464 32566
    33048 33099 33112-33114 33117 33121-33124 33126-33132 33278 33439 34246 34291 34448-34450 34721
    36065 36839 36995 37236-37237 37254-37255 37258 37265-37266
""")
ERRORS = {
    "42883": ids("""
    3732 8233-8250 17166 17227 17474 17478 17598 17635 17744 17797-17817 17821 18353 18892-18893 21000
    28558 28569-28570 28574 28956-28957 32447 32451-32452 32454 32463-32464 32566 33099 33112-33114
    33117 33121-33124 33126-33132 33278 34246 34448-34450 34721 36065 36839 36995 37236-37237
    37254-37255 37258 37265-37266
"""),
    "3F000": [17539],
    "42804": [33048],
    "42601": [33439],
    "42704": [34291],
}
PINS = (
    "b2d25da823392750a852dafb3793dee3eea17fec72493dbf66078cbbe7073d35",
    "af80fd912ac37df994e33932c34413cc524297f8ec41956ab9bc7f335e67e170",
    "a88c8104fe0522b09f665759dccbf864c7e6f20881c54ce05ef2d3952ba8149f",
    "47bd8ebdc84ef1aaa557816c72f523cda18e9e635050265af41f68e1a4d6ae7a",
)
LIST_SYNTAX = (
    "f80650ed416640bada8623c8c72eeffa91d8dae4c851c158a2ad91ad04aa61f3",
    "da207521baaa56215b16fb526ef834e31a69d03e509cd25229ff7a45ce7449a1",
)
CHECKED = "4f8c1454cc12e8cefe6ac8f84722ad54d89a8a72bb4559528b181996ab3c6cbe"


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if "tableSourceLookup" not in row:
        return row
    reason = row["tableSourceLookup"]["priorReason"]
    extra = {k: row[k] for k in ["staticContract"] if k in row}
    if reason == "table_function_descriptor":
        message = "Require a resolved positional table function and concrete result descriptor"
    elif extra:
        message = "Named table arguments require a resolved signature"
    else:
        message = "Require a resolved function signature or a scalar SQL function expression"
    return dict(assurance="declarative", diagnostic=dict(code=reason, message=message),
                evidence="none", profile=row["profile"], **extra, status="unsupported")


def restore_sources(indexed, ranges, systems=0):
    """Check overlapping compact evidence before restoring prior obligations."""
    from check_system_sources_cli import INDICES as system_ids, ERRORS as system_errors, previous as old_system
    data = list(indexed)
    for field, ids, errors, prior, count in [
        ("tableSourceLookup", INDICES, ERRORS, previous, ranges),
        ("systemSource", system_ids, system_errors, old_system, systems),
    ]:
        invalid = {i: "postgresql." + code for code, items in errors.items() for i in items}
        overlap = [(i, row) for i, row in data if i in ids]
        require(len(overlap) == count, (field, count, len(overlap)))
        for i, row in overlap:
            state = invalid.get(i)
            require(field in row and row["externalConditions"] and
                    row["status"] == ("invalid" if state else "valid") and
                    row.get("diagnostic", {}).get("code") == state, (i, row))
            if state is None:
                require(row["outputColumns"] and len(row["outputColumns"]) == len(row["outputCollations"]), row)
        data = [(i, prior(row) if i in ids else row) for i, row in data]
    return data


def both_tiers(binary, path, pairs, rows):
    if all(row["status"] == "unsupported" for row in rows):
        prior_reports(binary, path, pairs, rows, CHECKED)
    else:
        direct(binary, path, pairs, rows)


def project(db, text, fields):
    with db.transaction(force_rollback=True):
        # Persist a descriptor only. Neither query is evaluated.
        db.execute("CREATE VIEW source_projection AS " + text)
        rows = db.execute("""
            SELECT attname, atttypid, atttypmod, attcollation
            FROM pg_attribute WHERE attrelid='source_projection'::regclass
            AND attnum>0 AND NOT attisdropped ORDER BY attnum
        """).fetchall()
        require([list(entry[:3]) for entry in rows] == fields, (fields, rows))
    return [list(r) for r in rows]


def observe(db, ast, query):
    import psycopg
    if "query" in ast:
        state, detail = describe(db, query)
        if state == "00000":
            return dict(state=state, columns=project(db, query, detail))
    else:
        require(set(ast) in ({"view"}, {"prepared"}, {"routine"}), ast)
        # PostgreSQL defers utility transformation until execution.
        # The selected commands fail before any user action can run.
        try:
            with db.transaction(force_rollback=True):
                db.execute(query)
        except psycopg.Error as exc:
            state, detail = exc.sqlstate, exc.diag.message_primary
        else:
            raise AssertionError(query)
    if state == "42883":
        name = re.match(r'function ([a-z_0-9]+)\(', detail)
        require(name is not None, detail)
        n = name.group(1)
        require(db.execute("""
            SELECT NOT EXISTS (SELECT FROM pg_proc WHERE proname=%s AND pg_function_is_visible(oid))
               AND NOT EXISTS (SELECT FROM pg_type WHERE typname=%s AND pg_type_is_visible(oid))
            """, (n, n)).fetchone() == (True,), detail)
        return dict(state=state, missing=n)
    return dict(state=state, detail=detail)


def inspect(row, native):
    action = row["tableSourceLookup"]
    require((action["sqlstate"] or "00000") == native["state"], (action, native))
    if native["state"] == "00000":
        label = {16: "bool", 23: "int32", 25: "text", 2205: "regclass"}
        coll = {0: None, 100: "default", 950: "C"}
        cols, ids = [], []
        for name, oid, mod, collation in native["columns"]:
            require(mod == -1, (name, mod))
            cols.append(dict(name=name, type=label[oid], nullable=True))
            ids.append(coll[collation])
        require(action["rule"] in ("catalog-columns", "checked-inputs") and
                row["catalogUnchanged"] and row["outputColumns"] == cols and
                row["outputCollations"] == ids, (row, native))
    elif action["rule"] in ("range-call", "child-range", "sql-body"):
        require(action["name"] == native["missing"], (action, native))
    elif action["rule"] == "namespace":
        require(action["name"] == "pg_temp" and native["state"] == "3F000", action)
    else:
        require(action["rule"] == "descriptor" and action["name"] is None, action)


def fields(binary, db, path):
    # A field of an anonymous row takes precedence over absent routines.
    # An untyped string or NULL retains the unknown type inside the ROW.
    tests = [
        ("SELECT * FROM f1(ROW(1, 2))", "00000", "f1", 23),
        ("SELECT * FROM f2(ROW(1, true))", "00000", "f2", 16),
        ("SELECT * FROM f3(ROW(1, true, 2147483648))", "00000", "f3", 20),
        ("SELECT * FROM f1(ROW('hello', 2))", "42804", None, None),
        ("SELECT * FROM f2(ROW(1, NULL))", "42804", None, None),
        ("SELECT * FROM f3(ROW(1, 2))", "42883", None, None),
    ]
    queries = [t[0] for t in tests]
    for env in (None, EMPTY, dict(EMPTY, rawModeVariables=[])):
        docs = typed(binary, path, queries, env)
        forms = [d["canonical"] for d in docs]
        rendered = typed(binary, path, forms, env)
        for (text, state, name, oid), doc, again in zip(tests, docs, rendered, strict=True):
            row = doc["static"]
            require(row == again["static"] and doc["ast"] == again["ast"], text)
            actual = describe(db, text)
            require(actual == describe(db, doc["canonical"]) and actual[0] == state, (text, actual))
            if env is not None:
                action = row["tableSourceLookup"]
                require((action["sqlstate"] or "00000") == state and
                        action["rule"] == ("range-call" if state == "42883" else "descriptor"), row)
            if state == "00000":
                label = {16: "bool", 20: "bigint", 23: "int32"}[oid]
                require(actual[1] == [[name, oid, -1]] and row["status"] == "valid" and
                        row["outputColumns"] == [dict(name=name, type=label, nullable=True)] and
                        row["outputCollations"] == [None], (text, row, actual))
            else:
                require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + state, row)
        if env == EMPTY:
            pairs = list(zip(range(len(tests)), queries, forms, strict=True))
            direct(binary, path, pairs, [d["static"] for d in docs])


def controls(args, db, path):
    missing = "SELECT * FROM absent_range(a := 7)"
    require(describe(db, missing)[0] == "42883", missing)
    with db.transaction(force_rollback=True):
        db.execute("CREATE FUNCTION absent_range(a int) RETURNS SETOF int LANGUAGE SQL AS 'SELECT a'")
        require(describe(db, missing) == ("00000", [["absent_range", 23, -1]]), missing)
    for env in (dict(tables=[], extra=[]), dict(tables=[dict(name="t", columns=[])])):
        doc, = typed(args.binary, path, [missing], env)
        require("tableSourceLookup" not in doc["static"], (doc, env))
    if args.baseline:
        return
    fields(args.binary, db, path)
    tests = [
        (missing, "42883"),
        ("SELECT * FROM absent_range(VARIADIC ARRAY[1, 2])", "42883"),
        ("SELECT * FROM absent_range(a := 7, a := 8)", "42601"),
        ("SELECT * FROM absent_range('bad'::integer)", "22P02"),
        ("SELECT * FROM generate_series(1, 3)", "00000"),
    ]
    docs = typed(args.binary, path, [q for q, _ in tests], EMPTY)
    for (query, state), doc in zip(tests, docs, strict=True):
        result = doc["static"].get("tableSourceLookup")
        require(describe(db, query)[0] == state, query)
        if state == "42883":
            require(result and result["sqlstate"] == state, (query, doc))
        else:
            require(not result, (query, doc))


if __name__ == "__main__":
    replay(__doc__, INDICES, [], PINS, previous, changed(), observe, inspect, controls,
           direct_check=both_tiers, list_syntax=LIST_SYNTAX)
