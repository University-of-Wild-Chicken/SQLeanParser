#!/usr/bin/env python3
"""Named, mixed and positional calls to overloaded routines in SQL-language projections."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_sql_callee_paths_cli import NORMAL, snapshot, stub
from check_sql_signature_obligations_cli import creation


def fn(args, result="integer", schema="alt"):
    return stub(schema, "invoke_fn", args, result)


# An unambiguous qualified call can still miss an overload that has
# the right types but incompatible parameter labels.
REVERSED = fn("b text,a int")
ORDINARY = fn("a int,b text", "boolean", "public")
PLAIN = fn("a integer")
PUBLIC = fn("a integer", schema="public")
GAP = fn("a integer,b integer DEFAULT 1,c text DEFAULT NULL")
WIDE = fn("a bigint")
PROC = "CREATE PROCEDURE alt.invoke_fn(a int) LANGUAGE SQL AS 'SELECT 1'"
VOID = "CREATE FUNCTION alt.invoke_fn(a int) RETURNS void LANGUAGE SQL AS 'SELECT 1'"


def cases():
    # Each entry gives the call, expected SQLSTATE, and the declaration
    # position (zero based) of every supplied argument when selected.
    # The caller supplies only a table list. Argument expression errors
    # precede size checks, which in turn precede notation and name lookup.
    yield None, [], [
        ("invoke_fn(a=>x,a=>x)", "42601", None),
        ("abs(a=>x,y)", "42601", None),
        ("missing_schema.invoke_fn(a=>x,y)", "42601", None),
        ("invoke_fn(a=>x,b=>DEFAULT)", "42601", None),
        ("invoke_fn(x,a=>z,b=>$3)", "42703", None),
        ("invoke_fn(x,a=>$3,b=>z)", "42P02", None),
        ("invoke_fn(a=>x,a=>x,b=>z)", "42703", None),
        ("invoke_fn(a=>x,a=>x,b=>$3)", "42P02", None),
        ("invoke_fn(" + "a=>1," * 100 + "a=>1)", "54023", None),
        ("invoke_fn(" + "a=>1," * 100 + "a=>z)", "42703", None),
    ]
    yield NORMAL, [REVERSED, ORDINARY], [
        ("invoke_fn(a=>$1,b=>$2)", "00000", [1, 0]),
        ("invoke_fn(b:=y,a:=x)", "00000", [0, 1]),
        ("invoke_fn($1,b:=y)", "42P13", [0, 1]),
        ("invoke_fn(y,a=>$1)", "00000", [0, 1]),
        ("public.invoke_fn(b=>y,a=>x)", "42P13", [1, 0]),
        ("alt.invoke_fn(a=>x,b=>y)", "00000", [1, 0]),
        ("public.invoke_fn($2,a=>$1)", "42883", None),
        ("invoke_fn(a=>x)", "42883", None),
        ("invoke_fn(b=>y,z=>x)", "42883", None),
        ("invoke_fn(a=>x,a=>y)", "42601", None),
        ("invoke_fn(b=>y,x)", "42601", None),
    ]
    yield NORMAL[::-1], [REVERSED, ORDINARY], [
        ("invoke_fn(a=>x,b=>y)", "42P13", [0, 1]),
        ("invoke_fn(b:=y,a=>$1)", "42P13", [1, 0]),
        ("alt.invoke_fn(a=>x,b=>y)", "00000", [1, 0]),
    ]
    yield NORMAL, [ORDINARY, REVERSED], [
        ("invoke_fn(a=>x,b=>y)", "00000", [1, 0]),
    ]
    yield NORMAL, [GAP, PUBLIC], [
        ("invoke_fn(x,c=>y)", "00000", [0, 2]),
        ("invoke_fn(c=>y,a=>$1)", "00000", [2, 0]),
        ("invoke_fn(c:=NULL,b=>x,a=>1)", "00000", [2, 1, 0]),
        ("invoke_fn(c=>y)", "42883", None),
        ("invoke_fn(x,a=>$1)", "42883", None),
        ("invoke_fn(a=>x)", "00000", [0]),
        ("invoke_fn(a=>x,b=>NULL::integer)", "00000", [0, 1]),
        ("invoke_fn(a=>x,b=>true)", "42883", None),
    ]
    yield NORMAL, [GAP, PLAIN], [
        ("invoke_fn(a=>x)", "42725", None),
        ("invoke_fn(1)", "42725", None),
        ("invoke_fn(NULL)", "42725", None),
        ("invoke_fn(NULL::integer)", "42725", None),
        ("invoke_fn(1,2)", "00000", [0, 1]),
        ("invoke_fn(x,2,y)", "00000", [0, 1, 2]),
        ("invoke_fn(x,true)", "42883", None),
        ("invoke_fn(1,2,3)", "42883", None),
        ("alt.invoke_fn(x)", "42725", None),
        ("invoke_fn(x,b=>1)", "00000", [0, 1]),
    ]
    yield NORMAL, [fn("z int"), PUBLIC], [
        ("invoke_fn(a=>x)", "00000", [0]),
        ("invoke_fn(z=>x)", "00000", [0]),
    ]
    yield NORMAL, [WIDE, PUBLIC], [
        ("invoke_fn(a=>x)", "00000", [0]),
        ("invoke_fn(a=>NULL::bigint)", "00000", [0]),
        ("invoke_fn(a=>NULL)", "42725", None),
        ("invoke_fn(NULL)", "42725", None),
    ]
    yield NORMAL, [WIDE, fn("a double precision", schema="public")], [
        ("invoke_fn(a=>x)", "00000", [0]),
    ]
    yield NORMAL, [PLAIN, fn("a text", schema="public")], [
        ("invoke_fn(a=>'bad')", "00000", [0]),
        ("invoke_fn(a=>NULL)", "00000", [0]),
        ("invoke_fn(a=>1)", "00000", [0]),
    ]
    yield ["public"], [PUBLIC], [
        ("invoke_fn(a=>'bad')", "22P02", None),
        ("invoke_fn(a=>'2147483648')", "22003", None),
        ("invoke_fn(a=>'10')", "00000", [0]),
    ]
    yield NORMAL, [PROC, PUBLIC], [
        ("invoke_fn(a=>x)", "42809", [0]),
        ("invoke_fn(a=>'bad')", "42809", [0]),
        ("public.invoke_fn(a=>x)", "00000", [0]),
    ]
    yield NORMAL, [VOID, PUBLIC], [
        ("invoke_fn(a=>x)", "42P13", [0]),
    ]
    yield NORMAL, [], [
        ("invoke_fn(a=>x)", "42883", None),
        ("invoke_fn(a=>x,a=>x)", "42601", None),
    ]


def bodies(expr):
    header = "CREATE FUNCTION wrap_fn(x integer,y text) RETURNS integer LANGUAGE SQL "
    return [header + body for body in [
        "AS 'SELECT " + expr.replace("'", "''") + "'",
        "RETURN " + expr,
        "BEGIN ATOMIC SELECT " + expr + "; END",
        "BEGIN ATOMIC RETURN " + expr + "; END",
    ]]


def selection(db, expr, state):
    # Quoted SQL does not store body dependencies. A SQL-standard body
    # returning text records the selected OID even when the original
    # integer result rejected assignment. No routine is invoked.
    if state == "42809":
        # The 42809 result identifies a procedure. Require the only one
        # in the inventory and read the installed signature directly.
        result, = db.execute("""SELECT n.nspname, ARRAY(
                SELECT format_type(t,NULL) FROM unnest(p.proargtypes) t), p.proargnames
            FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
            WHERE p.proname='invoke_fn' AND p.prokind='p'""").fetchall()
        return result
    with db.transaction(force_rollback=True):
        db.execute("CREATE FUNCTION inspect_fn(x integer,y text) RETURNS text LANGUAGE SQL RETURN " + expr)
        result, = db.execute("""SELECT n.nspname, ARRAY(
                SELECT format_type(t,NULL) FROM unnest(p.proargtypes) t), p.proargnames
            FROM pg_depend d JOIN pg_proc p ON p.oid=d.refobjid
            JOIN pg_namespace n ON n.oid=p.pronamespace
            WHERE d.classid='pg_proc'::regclass AND d.refclassid='pg_proc'::regclass
              AND d.objid='inspect_fn(integer,text)'::regprocedure AND p.proname='invoke_fn'""").fetchall()
        return result


def compare(doc, path, state, positions, winner):
    assert doc["status"] == ("valid" if state == "00000" else "invalid"), (state, doc)
    if state != "00000":
        assert doc["diagnostic"]["code"] == "postgresql." + state, (state, doc)
    assert doc["stage"] == "sql-body" and doc["externalConditions"]
    if state in {"42601", "42P02", "42703", "54023"}:
        assert doc["refutation"] == "before-callee-lookup" and "sqlCallee" not in doc
        return
    lookup = doc["sqlCallee"]
    assert lookup["site"] == "projection" and lookup["searchPath"] == path
    assert lookup["callee"] == "invoke_fn" and lookup["assignment"] == "integer"
    if winner is None:
        assert lookup["selectedSchema"] is None and lookup["selectedInputs"] is None
        assert "positions" not in lookup and "defaults" not in lookup
        return
    namespace, signature, names = winner
    assert (lookup["selectedSchema"], lookup["selectedInputs"]) == (namespace, signature), (winner, doc)
    if "argumentNames" not in lookup:
        assert positions == list(range(len(lookup["arguments"])))
        assert len(signature) - len(positions) == lookup.get("omittedDefaults", 0)
        return
    assert positions == lookup["positions"]
    assert positions == [i if name is None else names.index(name)
                         for i, name in enumerate(lookup["argumentNames"])]
    assert lookup["defaults"] == [i for i in range(len(signature)) if i not in positions]


def controls(binary, file):
    text = bodies("invoke_fn(c=>y,a=>x)")[1]
    row, = typed(binary, file, [text], {"tables": []})
    doc = row["static"]
    assert doc["status"] == "unsupported"
    claim = doc["staticContract"]
    assert claim["kind"] == "sql-callee" and claim["lookup"]["argumentNames"] == ["c", "a"]
    assert claim["lookup"]["arguments"] == ["text", "integer"]
    partial = [
        snapshot([], []),
        snapshot(["pg_catalog", "public"], [PUBLIC]),
        snapshot(["alt", "alt"], [PLAIN]),
        snapshot(["public"], [GAP]),
        snapshot(NORMAL, [fn("VARIADIC a integer[]")]),
        dict(snapshot(NORMAL, [GAP]), unrelated=True),
    ]
    for schema in partial:
        row, = typed(binary, file, [text], schema)
        assert row["static"]["status"] == "unsupported" and "sqlCallee" not in row["static"], row
    for expr in ("invoke_fn(a=>other_fn(),b=>$3)", "abs(a=>x)", "wrap_fn(a=>x)",
                 "other.invoke_fn(a=>x)", "invoke_fn(a=>x) + invoke_fn(a=>x)"):
        row, = typed(binary, file, [bodies(expr)[1]], snapshot(NORMAL, [PLAIN]))
        assert "sqlCallee" not in row["static"] and "refutation" not in row["static"], row


def run(args, db, file):
    counts = Counter()
    db.execute("CREATE SCHEMA alt")
    for path, definitions, trials in cases():
        with db.transaction(force_rollback=True):
            if path:
                db.execute("SELECT set_config('search_path',%s,true)", (",".join(path),))
                assert db.execute("SELECT current_schemas(true)").fetchone()[0] == ["pg_catalog", *path]
            for declaration in definitions:
                db.execute(declaration)
            sources = [sql for expr, *_ in trials for sql in bodies(expr)]
            catalog = snapshot(path, definitions) if path else {"tables": []}
            original = typed(args.binary, file, sources, catalog)
            printed = typed(args.binary, file, [item["canonical"] for item in original], catalog)
            for i, (expr, state, positions) in enumerate(trials):
                winner = selection(db, expr, state) if positions else None
                for j in range(i*4, i*4+4):
                    a, b = original[j], printed[j]
                    assert a["ast"] == b["ast"] and a["static"] == b["static"], (expr, a, b)
                    for sql in (sources[j], a["canonical"]):
                        creation(db, sql, state)
                        if not args.baseline:
                            checked_report(args.binary, file, sql, a["static"])
                    if args.baseline:
                        assert a["static"]["status"] == "unsupported", (expr, a["static"])
                        if "=>" in expr or ":=" in expr:
                            assert a["static"]["diagnostic"]["code"] == "named_function_signature"
                        else:
                            assert a["static"]["diagnostic"]["code"] in {
                                "call_overload", "function_binding", "function_signature"}
                    else:
                        compare(a["static"], path, state, positions, winner)
                    counts[state] += 1
    assert counts == Counter({"00000": 96, "42P13": 20, "42883": 36, "42725": 28,
                              "22P02": 4, "22003": 4, "42809": 8, "42601": 28,
                              "42703": 12, "42P02": 8, "54023": 4}), counts
    if not args.baseline:
        controls(args.binary, file)
    print("SQL projection overloads", "prior unsupported" if args.baseline else "decisions",
          sum(counts.values()), "source/canonical pairs", dict(counts))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as folder:
        run(args, db, Path(folder) / "schema.json")


if __name__ == "__main__":
    main()
