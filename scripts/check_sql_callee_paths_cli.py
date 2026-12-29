#!/usr/bin/env python3
"""Compare SQL-language body lookup on explicit application schema paths."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_sql_signature_obligations_cli import CALLEES, body_request, creation, pinned, table_request

PIN = "5eeeb1c2130ce826f4a4b72427298118bd4d515944397200571ff94f786e9d97"
NORMAL = ["alt", "public"]
STOCK = {name: (args, result) for name, args, result, _ in CALLEES.values()}
OTHER = {**STOCK, "setter": ("", "integer"), "sepgsql_setcon": ("text", "integer"),
         "functest_is_4a": ("", "boolean"), "recurse": ("float8", "boolean")}


def scenarios():
    # The same signatures and different return types switch the result
    # check when the effective path is reversed. public.setter is qualified.
    yield "absent", NORMAL, {}, {k: "42883" for k in CALLEES}
    yield "alternate", NORMAL, {"alt": STOCK}, {2: "42883"}
    both = {"public": STOCK, "alt": OTHER}
    yield "shadow", NORMAL, both, {16: "42P13", 103: "42804", 204: "42P13"}
    yield "reverse", NORMAL[::-1], both, {}
    # A differently typed candidate in the first schema must not hide
    # a later exact match, even if it accepts an implicit widening.
    yield "widen", ["alt", "other", "public"], {
        "alt": {"voidtest1": ("bigint", "integer")}, "public": STOCK}, {}

    mismatched = {name: (("boolean,boolean" if name == "setenv" else "boolean"), result)
                  for name, (_, result) in STOCK.items() if name not in {"setter", "sepgsql_getcon"}}
    yield "incompatible", NORMAL, {"public": {**STOCK, **mismatched}}, {
        k: "42883" for k, (name, *_) in CALLEES.items() if name in mismatched}


def additional():
    # Widening and preferred-type ranking cannot be tested by an exact
    # regprocedure lookup. A view records the chosen function by OID.
    widen = {"alt": {"voidtest1": ("bigint", "integer")}}
    yield 114, widen, "00000", ("alt", ["bigint"])
    yield 114, {**widen, "public": {"voidtest1": ("double precision", "integer")}}, "00000", (
        "public", ["double precision"])
    yield 432, {"alt": {"setenv": ("bigint,text", "integer")},
                "public": {"setenv": ("integer,text", "integer")}}, "42725", (None, None)


def view_binding(db):
    db.execute("CREATE VIEW public.sql_callee_probe AS SELECT voidtest1(1) AS output")
    row, = db.execute("""SELECT n.nspname, ARRAY(SELECT format_type(t,NULL) FROM unnest(p.proargtypes) t)
        FROM pg_rewrite r JOIN pg_depend d ON d.classid='pg_rewrite'::regclass AND d.objid=r.oid
        JOIN pg_proc p ON d.refclassid='pg_proc'::regclass AND p.oid=d.refobjid
        JOIN pg_namespace n ON n.oid=p.pronamespace
        WHERE r.ev_class='public.sql_callee_probe'::regclass AND p.proname='voidtest1'""").fetchall()
    return row


def snapshot(path, definitions):
    return dict(tables=[], routineRegistry=dict(searchPath=path, definitions=definitions))


def stub(namespace, name, args, result):
    return (f"CREATE FUNCTION {namespace}.{name}({args}) RETURNS {result} "
            f"LANGUAGE SQL AS 'SELECT NULL::{result}'")


def registry(db, path, catalogs):
    # The path lists only effective, usable application schemas after
    # implicit pg_catalog. No handler or source function is invoked.
    db.execute("SELECT set_config('search_path',%s,true)", (",".join(path),))
    actual, = db.execute("SELECT current_schemas(true)").fetchone()
    assert actual == ["pg_catalog", *path]
    definitions = []
    for namespace, functions in catalogs.items():
        for name, (args, result) in functions.items():
            text = stub(namespace, name, args, result)
            db.execute(text)
            definitions.append(text)
    return snapshot(path, definitions)


def lookup(db, k):
    # These fixtures all have an exact match or no matching signature.
    # PostgreSQL resolves a qualified reference independently of path order.
    name, args, _, _ = CALLEES[k]
    reference = ("public." if k == 2 else "") + name + "(" + args + ")"
    row = db.execute("""SELECT n.nspname, ARRAY(SELECT format_type(t,NULL) FROM unnest(p.proargtypes) t)
        FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace WHERE p.oid=to_regprocedure(%s)""",
                     (reference,)).fetchone()
    return row or (None, None)


def compare(k, doc, path, expected, winner, incompatible=False):
    name, _, _, site = CALLEES[k]
    assert "staticContract" not in doc, (k, doc)
    assert doc["status"] == ("valid" if expected == "00000" else "invalid"), (k, expected, doc)
    if expected != "00000":
        assert doc["diagnostic"]["code"] == "postgresql." + expected, (k, expected, doc)
    if incompatible and k in {16, 114, 204, 432}:
        # The existing ranker can disprove implicit conversion before
        # the body lookup rule needs to inspect an assignment.
        assert expected == "42883" and "sqlCallee" not in doc, (k, doc)
        return
    assert doc["externalConditions"], (k, doc)
    # Previously accepted scalar projections still use the ordinary
    # routine checker. Only the fallback emits a lookup certificate.
    if expected == "00000" and k in {2, 13, 14, 15, 16, 204}:
        assert "sqlCallee" not in doc and doc["outputColumns"] == [], (k, doc)
        return
    assert doc["stage"] == "sql-body"
    info = doc["sqlCallee"]
    assert info["searchPath"] == path and info["site"] == site and info["callee"] == name, (k, info)
    assert (info["selectedSchema"], info["selectedInputs"]) == winner, (k, winner, info)
    assert info["schema"] == ("public" if k == 2 else None), (k, info)


def controls():
    # Incomplete namespaces, unresolved path variables and objects from
    # outside the asserted path cannot certify an absent overload.
    for path in [[], ["pg_catalog", "public"], ["alt", "pg_temp"], ["$user", "public"],
                 ["information_schema", "public"], ["alt", "alt"]]:
        yield 16, snapshot(path, [])
    yield 2, snapshot(["alt", "other"], [])
    yield 16, snapshot(NORMAL, [stub("other", "sepgsql_setcon", "text", "boolean")])
    yield 16, dict(snapshot(NORMAL, []), unrelated=[])
    yield 16, dict(snapshot(NORMAL, []), rawModeVariables=["x"])
    # The supplied optional parameter is now checked against PostgreSQL in
    # check_sql_default_paths_cli.py. Variadic ranking still needs more facts.
    yield 16, snapshot(NORMAL, [stub("alt", "sepgsql_setcon", "VARIADIC text[]", "boolean")])
    yield 56, snapshot(NORMAL, [stub("alt", "array_agg", "text", "text")])


def run(db, file):
    ids, queries = pinned()
    sources = {k: text for k, text in zip(ids, queries, strict=True) if k in CALLEES}
    assert len(sources) == len(CALLEES) == 12
    base = typed(EXE, file, list(sources.values()), {"tables": []})
    pairs = [(k, text, row["canonical"]) for (k, text), row in zip(sources.items(), base, strict=True)]
    assert digest(pairs) == PIN
    for (k, _, _), row in zip(pairs, base, strict=True):
        # Check the stock lookup before specializing the same SQL in each registry.
        doc = table_request(row["static"]) if k == 418 else body_request(k, row["static"])
        assert doc["status"] == "unsupported" and doc["staticContract"]["kind"] == "sql-callee", (k, doc)
    forms = {k: (s, c) for k, s, c in pairs}
    for k, partial in controls():
        a, b = typed(EXE, file, list(forms[k]), partial)
        doc = a["static"]
        assert a["ast"] == b["ast"] and doc == b["static"]
        assert doc["status"] == "unsupported" and "sqlCallee" not in doc, (k, partial, doc)
    wrong = snapshot(NORMAL, ["CREATE PROCEDURE alt.sepgsql_setcon(text) LANGUAGE SQL AS 'SELECT 1'"])
    db.execute("CREATE SCHEMA alt; CREATE SCHEMA other; CREATE SCHEMA s")
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path = alt,public")
        db.execute(wrong["routineRegistry"]["definitions"][0])
        for text, row in zip(forms[16], typed(EXE, file, list(forms[16]), wrong), strict=True):
            creation(db, text, "42809")
            assert row["static"]["diagnostic"]["code"] == "postgresql.42809"
            checked_report(EXE, file, text, row["static"])
    for mode, path, catalogs, failures in scenarios():
        with db.transaction(force_rollback=True):
            state = registry(db, path, catalogs)
            if mode == "reverse":
                state["rawModeVariables"] = []
            first = typed(EXE, file, [q for _, q, _ in pairs], state)
            second = typed(EXE, file, [q for _, _, q in pairs], state)
            for (k, source, printed), a, b, old in zip(pairs, first, second, base, strict=True):
                assert a["ast"] == b["ast"] == old["ast"] and a["static"] == b["static"], (mode, k)
                expected = failures.get(k, "00000")
                winner = lookup(db, k)
                assert (winner[0] is None) == (expected == "42883")
                compare(k, a["static"], path, expected, winner, mode == "incompatible")
                for text in (source, printed):
                    creation(db, text, expected)
                    checked_report(EXE, file, text, a["static"])
        print("SQL callee", mode, len(pairs), "pairs", len(failures), "rejected")

    for k, catalogs, expected, winner in additional():
        with db.transaction(force_rollback=True):
            state = registry(db, NORMAL, catalogs)
            if k == 114:
                assert view_binding(db) == winner
            docs = typed(EXE, file, list(forms[k]), state)
            assert docs[0]["ast"] == docs[1]["ast"] and docs[0]["static"] == docs[1]["static"]
            for text, row in zip(forms[k], docs, strict=True):
                creation(db, text, expected)
                compare(k, row["static"], NORMAL, expected, winner)
                checked_report(EXE, file, text, row["static"])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as folder:
        run(db, Path(folder) / "schema.json")


if __name__ == "__main__":
    main()
