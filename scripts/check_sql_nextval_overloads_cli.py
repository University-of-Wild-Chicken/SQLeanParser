#!/usr/bin/env python3
"""Check nextval overloads in SQL parameter defaults and direct RETURN bodies."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_language_routines_cli import SNAPSHOT_SQL
from check_postgresql_grammar_cli import require
from check_sql_relation_inputs_cli import DEPENDENCIES
from check_sql_signature_obligations_cli import pinned


# pg_catalog.nextval(regclass) participates in every lookup. A conflicting
# category without a string candidate cannot select a preferred type.
ORDINARY = {21: "smallint", 23: "integer", 20: "bigint", 1700: "numeric", 700: "real"}
A = ["alt", "public"]
P = A[::-1]


def profile(db):
    stock = db.execute("""SELECT p.prokind, p.proargtypes[0], p.prorettype, p.pronargs
        FROM pg_proc p WHERE pronamespace='pg_catalog'::regnamespace AND proname='nextval'""").fetchall()
    require(stock == [("f", 2205, 20, 1)], stock)
    types = db.execute("""SELECT oid,typcategory,typispreferred FROM pg_type WHERE oid=ANY(%s::oid[])""",
                       ([25, 1043, 16, 2205, 701, *ORDINARY],)).fetchall()
    expected = {25: ("S", True), 1043: ("S", False), 16: ("B", True), 701: ("N", True),
                **{t: ("N", False) for t in [2205, *ORDINARY]}}
    require({oid: (cat, pref) for oid, cat, pref in types} == expected, types)


def definition(row):
    ns, arg, output = row
    if output is None:
        return f"CREATE PROCEDURE {ns}.nextval({arg}) LANGUAGE SQL AS 'SELECT 1'"
    return f"CREATE FUNCTION {ns}.nextval({arg}) RETURNS {output} LANGUAGE SQL RETURN NULL::{output}"


def scenarios():
    # Each row gives the effective path, all application definitions and the
    # index of the winner, or None when no unique signature remains.
    good = ("public", "text", "integer")
    bad = ("public", "text", "boolean")
    proc = ("alt", "text", None)
    wide = ("alt", "text", "bigint")
    var = ("alt", "varchar", "integer")
    incompatible = ("public", "varchar", "text")
    yield ["public"], [good], 0
    yield ["public"], [bad], 0
    yield A, [proc], 0
    for path, selected in [(A, 1), (P, 0)]:
        yield path, [bad, wide], selected
        yield path, [good, proc], selected
        yield path, [incompatible, var], selected
    yield A, [var, bad], 1
    yield A, [("alt", "varchar", "text"), good], 1
    yield A, [("alt", "boolean", "text"), good], 1
    yield A, [("public", "integer", "integer"), proc], 1
    yield P, [("public", "integer", "text"), var], 1
    yield A, [var], 0
    yield A, [incompatible], 0
    for arg in [*ORDINARY.values(), "boolean"]:
        yield A, [("public", arg, "bigint")], None
    yield P, [("alt", "integer", "integer"), ("public", "boolean", "text")], None
    yield P, [("alt", "integer", "integer"), ("public", "integer", "text")], None
    # Procedure kind checks follow candidate selection and precede input conversion.
    for arg in [*ORDINARY.values(), "boolean"]:
        yield A, [("public", arg, None)], None
    fp = ("public", "double precision", "integer")
    yield A, [fp], 0
    yield A, [("public", "double precision", "text")], 0
    yield A, [("public", "double precision", None)], 0
    yield A, [("alt", "integer", "text"), fp], 1
    yield A, [("alt", "boolean", "integer"), fp], None
    yield A, [fp, var], 1
    yield P, [fp, wide], 1


def call_state(db, path, definitions):
    db.execute("SELECT set_config('search_path', %s, true)", (",".join(path),))
    for text in definitions:
        db.execute(text)
    s = db.execute(SNAPSHOT_SQL.format(existing="p.proname='nextval'")).fetchone()[0]
    require(s["searchPath"] == ["pg_catalog", *path], s["searchPath"])
    s.update(closedRoutines=["nextval"], closedLanguages=["sql"], registerSql=False,
             absentInternal=[], absentLibraries=[], libraries=s["libraries"] or [])
    return dict(tables=[], languageRoutineState=s, routineRegistry=dict(searchPath=path, definitions=definitions))


def install(db, source, name, expected, winner):
    try:
        with db.transaction(force_rollback=True):
            db.execute(source)
            oid, = db.execute("SELECT oid FROM pg_proc WHERE proname=%s", (name,)).fetchone()
            # The expression must depend on the chosen overload and have no
            # regclass dependency, even when a same-named sequence exists.
            require(not db.execute(DEPENDENCIES, (oid,)).fetchall(), source)
            selected = db.execute("""SELECT n.nspname,p.proargtypes[0]
                FROM pg_depend d JOIN pg_proc p ON d.refobjid=p.oid
                JOIN pg_namespace n ON p.pronamespace=n.oid
                WHERE d.classid='pg_proc'::regclass AND d.objid=%s::oid
                AND d.refclassid='pg_proc'::regclass AND p.proname='nextval'""", (oid,)).fetchall()
            require(expected == "00000" and selected == [winner], (source, selected, expected, winner))
    except psycopg.Error as error:
        require(error.sqlstate == expected, (source, expected, error.sqlstate, str(error)))


def check(binary, path, schema, k, forms, code, winner, literal="functest1"):
    a, b = typed(binary, path, forms, schema)
    doc = a["static"]
    require(doc == b["static"] and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], k)
    if code is None:
        require(doc["status"] == "unsupported" and "nextvalOverload" not in doc, (k, doc))
    else:
        require(doc["status"] == ("valid" if code == "00000" else "invalid"), (k, code, doc))
        if code != "00000":
            require(doc["diagnostic"]["code"] == "postgresql." + code, (k, doc))
        # The ordinary resolver can already bind some direct RETURN calls.
        if k == 104 or code != "00000" or "nextvalOverload" in doc:
            selected = winner or (None, None)
            require(doc["stage"] == "sql-body" and doc["externalConditions"] and "boundRelationSchema" not in doc,
                    (k, doc))
            require(doc["nextvalOverload"] == dict(literal=literal, default=k == 104,
                    searchPath=schema["routineRegistry"]["searchPath"], selectedSchema=selected[0],
                    selectedInputOid=selected[1]), (k, winner, doc))
    for sql in forms:
        checked_report(binary, path, sql, doc)


def controls(schema):
    reg, lang = schema["routineRegistry"], schema["languageRoutineState"]
    for changes in [dict(closedRoutines=[]), dict(existing=[]), dict(checkFunctionBodies=False),
                    dict(searchPath=["pg_catalog", "alt", "public"])]:
        yield dict(schema, languageRoutineState={**lang, **changes})
    for changes in [dict(searchPath=["$user", "public"]), dict(searchPath=["pg_temp", "public"]),
                    dict(searchPath=["pg_catalog", "public"]), dict(definitions=[])]:
        yield dict(tables=[], routineRegistry={**reg, **changes})
    yield dict(schema, rawModeVariables=["x"])
    yield dict(schema, unrelated=True)
    yield dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[
        "CREATE FUNCTION public.nextval(text DEFAULT NULL) RETURNS integer LANGUAGE SQL RETURN 1"]))
    yield dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=[
        definition(("public", "bytea", "integer"))]))


def floating_inputs(db, binary, path, originals):
    # Nonfinite inputs reach result checking. The selected float8 overload
    # rejects under_score before checking the default or RETURN type.
    for output in ("integer", "text"):
        with db.transaction(force_rollback=True):
            schema = call_state(db, A, [definition(("public", "double precision", output))])
            schema["languageRoutineState"]["visibleRelations"] = None
            for literal in ("nan", "inf", "infinity", "under_score"):
                for k, original in originals.items():
                    source = original.replace("functest1", literal)
                    parsed, = typed(binary, path, [source], dict(tables=[]))
                    forms = [source, parsed["canonical"]]
                    state = "00000" if output == "integer" else ("42804" if k == 104 else "42P13")
                    expected = "22P02" if literal == "under_score" else state
                    for form in forms:
                        install(db, form, "functest_is_5" if k == 104 else "functest_is_6",
                                expected, ("public", 701))
                    check(binary, path, schema, k, forms, expected, ("public", 701), literal)


def run(db, binary, path):
    profile(db)
    db.execute("CREATE SCHEMA alt")
    ids, raw = pinned()
    originals = {k: raw[ids.index(k)] for k in (104, 105)}
    pairs = {}
    for k, source in originals.items():
        doc, = typed(binary, path, [source], dict(tables=[]))
        require(doc["static"]["staticContract"]["kind"] == "regclass-input", k)
        pairs[k] = [source, doc["canonical"]]
    counts = Counter()
    for i, (search, rows, idx) in enumerate(scenarios()):
        with db.transaction(force_rollback=True):
            if i % 2:
                db.execute("CREATE SEQUENCE public.functest1")
            schema = call_state(db, search, [definition(r) for r in rows])
            winner = None
            if idx is not None:
                ns, arg, output = rows[idx]
                winner = (ns, {"text": 25, "varchar": 1043, "double precision": 701}[arg])
            for k, forms in pairs.items():
                if idx is None:
                    code = "42725"
                elif output is None:
                    code = "42809"
                elif arg == "double precision":
                    code = "22P02"
                elif output in {"text", "boolean"}:
                    code = "42804" if k == 104 else "42P13"
                else:
                    code = "00000"
                for form in forms:
                    install(db, form, "functest_is_5" if k == 104 else "functest_is_6", code, winner)
                check(binary, path, schema, k, forms, code, winner)
                check(binary, path, dict(tables=[], routineRegistry=schema["routineRegistry"]), k, forms, code, winner)
                counts[code] += 1
            if i == 0:
                for partial in controls(schema):
                    check(binary, path, partial, 104, pairs[104], None, None)
    require(counts == {"00000": 20, "42804": 5, "42P13": 5, "42809": 8, "42725": 30, "22P02": 6}, counts)
    floating_inputs(db, binary, path, originals)
    print("SQL nextval overloads", sum(counts.values()), "pairs with both inventories and registry alone", dict(counts))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as folder:
        run(db, args.binary, Path(folder) / "snapshot.json")


if __name__ == "__main__":
    main()
