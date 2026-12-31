#!/usr/bin/env python3
"""Check PostgreSQL 16.15 scalar operand judgments without executing the target queries."""
from contextlib import contextmanager
import json

from check_assurance_cli import ROOT
from check_call_actions_cli import describe
from check_call_bindings_cli import LABELS, snapshot
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY, previous as earlier_checked
from check_stock_call_inputs_cli import ids
from transition_replay import changed_inputs, replay, verdict

INDICES = ids("""
    8257 8263-8264 15390 15392 15943 16388 16398 16404-16406 16409 16466-16475 16479 16486
    18084 18808 23633-23634 23700-23701 23704 23710-23711 23713-23714 23718 23724 23726 23728
    25079-25080 27071-27076 32580-32581 34401 34471-34477 34479-34481 34483-34484 35207
    35210 36136-36137 36152-36154 36692 37133
""")
ERRORS = {"2200N": [15943, 23633], "0A000": [34401], "42P10": [34472, 34475, 34476, 34480], "42883": [35207]}
PINS = (
    "f844d22c13ce19f461407ba51bef07c9b08e5b833503e07df3ea977242206c15",
    "22b3684c9aa833d7180cb0d2d6e6ce3ded8adb97633891ed42d717e3c3da3cb4",
    "16138a1d858e67126576a011b9af69a20bb4e2751636ab3f009d5b324a2e4893",
    "9361b0205aa5b573ef750f4dd06a79ea096999f92d45960a38fa66b3b92f45f3",
)
LIST_SYNTAX = (
    "db24b79c9d2554097dbdd4448285b39402a4e28e3ebd0b9ce7763b020863675a",
    "c0c784f88928032c272432359b44e37eecc429b0c964c10f9416a10eceefc86f",
)


def direct_check(binary, path, pairs, rows):
    if all(row["status"] == "unsupported" for row in rows):
        # Legacy checked SELECT used the expanded checker, including
        # independent refusals for VALUES, XML and variadic calls.
        earlier_checked(binary, path, pairs, rows, "c5745812e997bd1c1a88b66471c39a647cd546659cf26ddeef66a299318923f8")
    else:
        require(digest(list(zip(INDICES, rows, strict=True))) ==
                "a52ec9d4113275b3c02aed2efd85c9a2019e9bb9fa3977ad4287d4a619e44d34",
                "scalar operand derivations drifted")
        direct(binary, path, pairs, rows)


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if "scalarOperands" not in row:
        return row
    return dict(assurance="declarative",
                diagnostic=dict(code="pg_scalar_operands",
                                message="Additional PostgreSQL type or literal conversion evidence is required"),
                evidence="none", profile=row["profile"], status="unsupported")


def restore(indexed, count, pin):
    """Verify the exact shared scalar plans before replaying a historical comparison."""
    shared = sorted((i, row) for i, row in indexed if i in INDICES)
    require(len(shared) == count and digest(shared) == pin, ("shared operand plans changed", digest(shared)))
    return [(i, previous(row) if i in INDICES else row) for i, row in indexed]


@contextmanager
def private(bins):
    with local_cluster(bins) as db:
        # Reuse the independently checked aggregate and extension declarations.
        types, _ = snapshot(db, False)
        db.execute("""
            CREATE EXTENSION intarray;
            CREATE FUNCTION vari(variadic int[]) RETURNS void LANGUAGE plpgsql AS 'BEGIN NULL; END';
            CREATE FUNCTION myleast(variadic anyarray) RETURNS anyelement LANGUAGE sql AS 'SELECT $1[1]';
            CREATE FUNCTION formarray(anyelement, variadic anyarray) RETURNS anyarray LANGUAGE sql AS 'SELECT $2';
            CREATE OPERATOR @#@ (rightarg=int8,procedure=factorial);
            CREATE OPERATOR !=- (rightarg=int8,procedure=factorial)""")
        require(db.execute("SELECT extversion FROM pg_extension WHERE extname='intarray'").fetchone()
                == ("1.5",), "intarray version")
        funcs = db.execute("""
            SELECT proname,proargtypes::text,provariadic,prorettype FROM pg_proc
            WHERE proname IN ('vari','myleast','formarray') AND pronamespace='public'::regnamespace
            ORDER BY proname""").fetchall()
        require(funcs == [("formarray", "2283 2277", 2283, 2277), ("myleast", "2277", 2283, 2283),
                          ("vari", "1007", 23, 2278)], funcs)
        ops = db.execute("""
            SELECT oprname,l.typname,r.typname,t.typname,oprkind FROM pg_operator o
            LEFT JOIN pg_type l ON l.oid=oprleft JOIN pg_type r ON r.oid=oprright
            JOIN pg_type t ON t.oid=oprresult WHERE oprnamespace='public'::regnamespace
            AND oprname IN ('<@>','%%','%#','#','|','&','@#@','!=-') ORDER BY oprname,oprleft,oprright""")
        entries = []
        for name, left, right, result, kind in ops:
            require(kind == ("b" if left else "l"), (name, kind))
            args = json.dumps([left, right] if left else [right], separators=(",", ":"))
            entries.append(f'  ("{name}",{args},"{result}")')
        spec = ROOT / "SQLean/SelectContract/ScalarOperands.lean"
        require("def operators : List Operator := [\n" + ",\n".join(entries) + "]" in spec.read_text(), entries)
        yield db, types


def label(typ, mod):
    if typ == "numeric" and mod >= 4:
        return f"numeric({(mod-4)>>16},{(mod-4)&2047})"
    if typ == "bpchar" and mod >= 5:
        return f"char({mod-4})"
    require(mod == -1, (typ, mod))
    return "numeric[]" if typ == "_numeric" else LABELS.get(typ, typ)


def observe(cluster, ast, query):
    db, types = cluster
    state, fields = describe(db, query)
    if state != "00000":
        return dict(state=state, columns=[], view=None)
    view = None
    with db.transaction(force_rollback=True):
        # Read the stored descriptor only. A void target cannot be a view column.
        if "view" in ast:
            cmd = ast["view"]["command"]
            view = (cmd["create"] if "create" in cmd else cmd["define"]["definition"])["name"]
            require(not fields, fields)
            db.execute(query)
            target = "public." + view
        elif any(types[oid][0] == "void" for _, oid, _ in fields):
            target = None
            attrs = [(n, oid, mod, types[oid][1]) for n, oid, mod in fields]
        else:
            db.execute("CREATE TEMP VIEW scalar_probe AS " + query)
            target = "pg_temp.scalar_probe"
        if target:
            attrs = db.execute("""
                SELECT attname,atttypid,atttypmod,attcollation FROM pg_attribute
                WHERE attrelid=%s::regclass AND attnum>0 ORDER BY attnum""", (target,)).fetchall()
        require(view or [list(a[:3]) for a in attrs] == fields, (query, attrs, fields))
        columns = []
        for name, oid, mod, collation in attrs:
            typ, default, _ = types[oid]
            require(collation == default and collation in (0, 100), (query, typ, collation))
            columns.append([name, label(typ, mod), "default" if collation else None])
        return dict(state=state, columns=columns, view=view)


def inspect(row, native):
    p = row["scalarOperands"]
    require((p["sqlstate"] or "00000") == native["state"] and p["view"] == native["view"], (p, native))
    actual = [[f["name"], f["type"], c] for f, c in zip(p["fields"], p["collations"], strict=True)]
    require(actual == native["columns"], (p, native))
    if p["sqlstate"]:
        require("outputColumns" not in row and "outputCollations" not in row and row["evidence"] == "none", row)
    else:
        require(row.get("catalogUnchanged") == (True if p["view"] is None else None) and row["typePrecision"] == "exact" and
                row["outputColumns"] == ([] if p["view"] else p["fields"]) and
                row["outputCollations"] == ([] if p["view"] else p["collations"]), row)


def controls(args, cluster, path):
    samples = [
        "SELECT ('{4,2}'::integer[] & '{2}') AS common_values",
        "SELECT formarray(10, VARIADIC ARRAY[9,11]) AS xs",
        "SELECT formarray(10, VARIADIC ARRAY[9.5,11.2]) AS xs",
        "SELECT aggfns(DISTINCT x,y,z ORDER BY y DESC) AS ordered FROM (VALUES (3,4,'a')) v(x,y,z)",
        "SELECT aggfns(DISTINCT x,y,z ORDER BY x+3) FROM (VALUES (3,4,'a')) v(x,y,z)",
        "SELECT row_to_json(g.*) AS data FROM generate_series(5,11) WITH ORDINALITY g",
    ]
    docs = typed(args.binary, path, samples, EMPTY)
    for q, doc in zip(samples, docs, strict=True):
        row = doc["static"]
        result = observe(cluster, doc["ast"], q)
        if not args.baseline:
            require(verdict(result["state"]) == (row["status"], row.get("diagnostic", {}).get("code")), (q, row))
            inspect(row, result)
    boundary = ["SELECT formarray('unresolved', VARIADIC ARRAY[1])", "SELECT # '{2147483648}'::integer[]",
                "SELECT missing_func(VARIADIC ARRAY[1,2])"]
    for doc in typed(args.binary, path, boundary, EMPTY) + typed(args.binary, path, samples, dict(EMPTY, roles=[])):
        require("scalarOperands" not in doc["static"], doc["static"])


if __name__ == "__main__":
    replay(__doc__, INDICES, [], PINS, previous, changed(), observe, inspect, controls,
           cluster=private, direct_check=direct_check, list_syntax=LIST_SYNTAX)
