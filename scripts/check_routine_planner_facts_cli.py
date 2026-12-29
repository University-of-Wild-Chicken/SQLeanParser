#!/usr/bin/env python3
"""Compare PostgreSQL 16.15 planner attributes, support links and precise routine lookup."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_object_owner_cli import catalog_row
from check_partial_privileges_cli import images
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired
from check_routine_property_owners_cli import HIDDEN, INPUTS, guard_images, owners
from check_routine_property_pairs_cli import (
    ATTRS, EXE, SCENARIOS, checked_report, digest, local_cluster, observe, projection,
)
from check_routine_property_projection_cli import pairs, replay

PIN = "2eea7b317945a6068443b2b471d46421126d8ac96614ce5ce42755cd12c37972"
ROWS = {3797, 3798, 3800, 4071}
SUPPORT = HIDDEN - ROWS
OUT = ["ALTER PROCEDURE witness_1(integer) SECURITY DEFINER",
       "ALTER ROUTINE witness_1(integer) SECURITY DEFINER",
       "ALTER PROCEDURE witness_1(text) SECURITY DEFINER"]


def facts(db, *, rows=False, support=False, pinned=False):
    result = dict(returnsSet=[], returnTypes=[])
    if rows:
        result["returnsSet"] = [list(row) for row in db.execute("""
            SELECT oid::int, proretset FROM pg_proc WHERE pronamespace='public'::regnamespace
            AND proname='authorization' ORDER BY oid""")]
    if support:
        result["returnTypes"] = [list(row) for row in db.execute("""
            SELECT oid::int, prorettype::int FROM pg_proc
            WHERE (proname='witness_1' OR (%s AND proname='text_starts_with_support'))
            AND proargtypes='2281'::oidvector ORDER BY oid""", (pinned,))]
    return result


def evidence(owner, extra):
    return [(tag, dict(snapshot, routinePlannerFacts=extra)) for tag, snapshot in images(owner, True)]


def signed(db, owner):
    signatures = db.execute("""
        SELECT json_agg(json_build_object('oid',oid::int,'allArgs',
          coalesce(proallargtypes,proargtypes::oid[])::bigint[]) ORDER BY oid)
        FROM pg_proc WHERE proname='witness_1'""").fetchone()[0]
    for tag, snapshot in images(owner):
        inventory = snapshot.get("renameState") or snapshot["catalogObjects"]["inventory"]
        inventory["signatures"] = signatures
        yield tag, snapshot


def apply_patch(before, patch):
    state = deepcopy(before)
    for write in patch["writes"]:
        row, = [r for r in state if r["oid"] == patch["oid"]]
        if "support" in write:
            require(set(write) == {"support", "supportDependency"}, write)
            row.update(write)
        elif "rows" in write:
            require(set(write) == {"rows"}, write)
            row["rows"] = write["rows"]
        else:
            state = replay(state, dict(oid=patch["oid"], writes=[write]))
    return state


def normalize(rows):
    return [{k: (v is not None if k in ("support", "supportDependency") else v)
             for k, v in row.items() if k != "oid"} for row in (rows or [])]


def native(db, text):
    with db.transaction(force_rollback=True):
        try:
            db.execute(text)
        except psycopg.Error as error:
            return error.sqlstate, None
        rows = db.execute(projection(ATTRS)).fetchone()[0] or []
        # Search the entire support-function dependency slice. Testing
        # prosupport alone would miss an edge left by a previous write.
        edges = db.execute("""
            SELECT d.objid::int, d.refobjid::int FROM pg_depend d
              JOIN pg_proc f ON d.refobjid=f.oid
            WHERE d.classid='pg_proc'::regclass AND d.refclassid='pg_proc'::regclass
              AND d.deptype='n' AND f.proargtypes='2281'::oidvector
              AND d.objid=ANY(%s::oid[]) ORDER BY d.objid,d.refobjid
        """, ([r["oid"] for r in rows],)).fetchall()
        require(edges == [(r["oid"], r["supportDependency"]) for r in rows if r["supportDependency"]],
                (text, rows, edges))
        return "00000", rows


def check(args, db, path, observed, label, snapshots, cases, withheld=()):
    before = db.execute(projection(ATTRS)).fetchone()[0] or []
    for tag, snapshot in snapshots:
        queries = list(cases.values())
        forms, reports = paired(args.binary, path, snapshot, queries)
        for (i, query), form, doc in zip(cases.items(), forms, reports, strict=True):
            for text in (query, form):
                checked_report(args.binary, path, text, doc)
            result = native(db, query)
            require(result == native(db, form), (query, form, result))
            code, after = result
            held = i in withheld
            observed.append((label, tag, i, query, form, normalize(after), code, held))
            require("catalogUnchanged" not in doc and "outputRoutinePropertyState" not in doc, doc)
            if args.baseline or held:
                require(doc["status"] == "unsupported" and "routinePropertyUpdate" not in doc, (label, query, doc))
            elif code != "00000":
                require(doc["status"] == "invalid" and "routinePropertyUpdate" not in doc and
                        doc["diagnostic"]["code"] == "postgresql." + code, (label, query, result, doc))
            else:
                require(doc["status"] == "valid" and doc.get("routinePropertyUpdate"), (label, query, doc))
                applied = apply_patch(before, doc["routinePropertyUpdate"])
                require(applied == after, (label, query, doc, applied, after))


def owner_shape(state):
    # The two rolled-back creations allocate fresh OIDs. Preserve every
    # other field and the identity ordering of their pg_proc entries.
    result = deepcopy(state)
    result["objects"].sort(key=lambda r: r["oid"])
    for i, row in enumerate(result["objects"]):
        row["oid"] = i
    return result


def previous(args, db, path, observed, cases):
    indistinguishable = []
    for label in ("scalar", "rows"):
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL search_path=pg_catalog,public")
            db.execute(SCENARIOS[label])
            state = owners(db)
            check(args, db, path, observed, label, images(state, True), cases, ROWS)
            indistinguishable.append((owner_shape(state), observe(db, cases[3797])[0]))
    require(indistinguishable[0][0] == indistinguishable[1][0] and
            [code for _, code in indistinguishable] == ["22023", "00000"], "retset counterexample")
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path=pg_catalog,public")
        for t in INPUTS:
            db.execute(f"CREATE FUNCTION public.witness_1({t}) RETURNS int RETURN 1")
        db.execute("ALTER FUNCTION public.witness_1(integer) SET work_mem='4MB'")
        query = "ALTER FUNCTION public.witness_1(integer) STRICT COST 0.1"
        check(args, db, path, observed, "guard", guard_images(owners(db, True)), {0: query}, {0})
        db.execute("CREATE TYPE public.text AS ENUM ('local')")
        db.execute("SET LOCAL search_path=public,pg_catalog")
        check(args, db, path, observed, "shadow", images(owners(db, True), True),
              {0: "ALTER FUNCTION public.witness_1(text) STRICT COST 0.1"})
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path=pg_catalog,public")
        db.execute("CREATE PROCEDURE public.witness_1(OUT val int) LANGUAGE sql AS 'SELECT 1'")
        check(args, db, path, observed, "OUT", images(owners(db, True), True), dict(enumerate(OUT)), {0, 1, 2})
    require(len(observed) == 61, "changed prior owner deferrals")


def estimates(args, db, path, observed, cases):
    for label in ("scalar", "rows"):
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL search_path=pg_catalog,public")
            db.execute(SCENARIOS[label])
            state, flags = owners(db), facts(db, rows=True)
            check(args, db, path, observed, label + "Flags", evidence(state, flags),
                  {k: q for k, q in cases.items() if k in ROWS})
            if label == "rows":
                check(args, db, path, observed, "edits", evidence(state, flags), {
                    0: "ALTER FUNCTION AUTHORIZATION COST 0.1 ROWS 1e-45 STABLE",
                    1: "ALTER FUNCTION AUTHORIZATION PARALLEL SAFE ROWS 0.1 SECURITY DEFINER",
                    2: "ALTER ROUTINE AUTHORIZATION ROWS 3 STRICT",
                    3: "ALTER FUNCTION AUTHORIZATION ROWS 1e-46",
                    4: "ALTER FUNCTION AUTHORIZATION ROWS 3 ROWS 4",
                })
                invalid = [dict(flags, returnsSet=flags["returnsSet"] * 2),
                           dict(flags, returnsSet=[[1, True]]), dict(flags, unknown=[]),
                           dict(flags, returnTypes=[[flags["returnsSet"][0][0], 0]])]
                check(args, db, path, observed, "damaged", [
                    (i, dict(tables=[], objectOwners=state, routinePlannerFacts=v)) for i, v in enumerate(invalid)
                ], {3797: cases[3797]}, {3797})


def supports(args, db, path, observed, cases):
    controls = []
    for valid in (False, True):
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL search_path=pg_catalog,public")
            db.execute(SCENARIOS["rows"])
            db.execute("CREATE SCHEMA witness_1")
            ret = "internal LANGUAGE internal AS 'text_starts_with_support'" if valid else (
                "integer LANGUAGE internal AS 'int4um'")
            for ns in ("public", "witness_1"):
                db.execute(f"CREATE FUNCTION {ns}.witness_1(internal) RETURNS " + ret)
            state = owners(db)
            controls.append((owner_shape(state), observe(db, cases[3801])[0]))
            label = "correct" if valid else "wrong"
            check(args, db, path, observed, label + "Unknown", images(state, True), {3801: cases[3801]}, {3801})
            only = {k: q for k, q in cases.items() if k in SUPPORT}
            check(args, db, path, observed, label, evidence(state, facts(db, support=True)), only)
            db.execute("CREATE ROLE editor; GRANT USAGE ON SCHEMA witness_1 TO editor; ALTER FUNCTION public.authorization() OWNER TO editor")
            db.execute("SET LOCAL ROLE editor")
            check(args, db, path, observed, label + "Owner", evidence(owners(db), facts(db, support=True)), only)
            db.execute("RESET ROLE")
            if valid:
                query = catalog_row("pg_proc", "proname", "proowner", "proname='text_starts_with_support'",
                                    ns="pronamespace", kind="prokind", args="proargtypes::oid[]")
                state = owners(db)
                state["objects"].append(db.execute(query).fetchone()[0])
                state["closedNames"].append(["pg_proc", "text_starts_with_support"])
                extra = facts(db, support=True, rows=True, pinned=True)
                for previous_support, requested in (
                    ("witness_1", "pg_catalog.text_starts_with_support"),
                    ("pg_catalog.text_starts_with_support", "witness_1"),
                ):
                    db.execute("ALTER FUNCTION AUTHORIZATION SUPPORT " + previous_support)
                    check(args, db, path, observed, "replace", evidence(state, extra), {
                        0: f"ALTER FUNCTION AUTHORIZATION SUPPORT {requested} STRICT ROWS 2.5 COST 1.25",
                        1: f"ALTER FUNCTION AUTHORIZATION SUPPORT {requested} ROWS 0",
                    })
    require(controls[0][0] == controls[1][0] and [code for _, code in controls] == ["42P17", "00000"],
            "support return type counterexample")


def modes(args, db, path, observed):
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path=pg_catalog,public")
        db.execute("CREATE PROCEDURE public.witness_1(OUT val int) LANGUAGE sql AS 'SELECT 1'")
        state = owners(db, True)
        check(args, db, path, observed, "allArgs", signed(db, state), dict(enumerate(OUT)), {0, 1})
        # IN is erased by the existing property identity AST. The two
        # spellings disagree in PostgreSQL. Both must stay unsupported.
        for _, snapshot in signed(db, state):
            explicit = OUT[0].replace("(integer)", "(IN integer)")
            forms, reports = paired(args.binary, path, snapshot, [explicit, OUT[0]])
            require(forms[0] == forms[1] and reports[0] == reports[1] and reports[0]["status"] == "unsupported",
                    (forms, reports))
            for query in (explicit, OUT[0]):
                checked_report(args.binary, path, query, reports[0])
            require((observe(db, explicit)[0], observe(db, OUT[0])[0]) == ("42883", "00000"), explicit)
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path=pg_catalog,public")
        db.execute("CREATE PROCEDURE public.witness_1(OUT val text) LANGUAGE sql AS $$ SELECT 'abc'::text $$")
        db.execute("CREATE PROCEDURE public.witness_1(IN val int) LANGUAGE sql AS 'SELECT 1'")
        check(args, db, path, observed, "overloads", signed(db, owners(db, True)), dict(enumerate(OUT[:2])))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    observed = []
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.execute("SHOW server_version_num").fetchone()[0] == "160015", "expected PG16.15")
        path = Path(tmp) / "schema.json"
        cases = {i: q for i, q, _ in pairs(args.binary, path) if i in HIDDEN}
        require(len(cases) == 7, "generated planner commands changed")
        previous(args, db, path, observed, cases)
        estimates(args, db, path, observed, cases)
        supports(args, db, path, observed, cases)
        modes(args, db, path, observed)
    result = digest(observed)
    counts = Counter("held" if held else "valid" if code == "00000" else "invalid"
                     for *_, code, held in observed)
    print("Routine planner facts", len(observed), counts, result)
    require(result == PIN, "changed native observations")


if __name__ == "__main__":
    main()
