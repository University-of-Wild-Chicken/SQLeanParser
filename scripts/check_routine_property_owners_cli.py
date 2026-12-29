#!/usr/bin/env python3
"""ALTER routine properties from closed PostgreSQL 16.15 owner inventories."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_object_owner_cli import catalog_row, ROLES
from check_partial_privileges_cli import images
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired
from check_routine_property_pairs_cli import (
    ATTRS, EXE, EXCLUDED, SCENARIOS, checked_report, digest, local_cluster, observe, projection,
)
from check_routine_property_projection_cli import pairs, replay

PIN = "dd46a4af7da8769309a6e6a79c6e57066abc0a9bde67576361cdb7139a0e1f0a"
TYPES = ("int2", "int4", "int8", "bool", "varchar", "numeric", "text", "uuid")
INPUTS = ("smallint", "integer", "bigint", "boolean", "character varying", "numeric", "text", "uuid")
NAMES = ("authorization", "witness_1")
HIDDEN = {3797, 3798, 3800, 3801, 3802, 4071, 4072}


def owners(db, with_types=False):
    actor, session, database, path, usable = db.execute("""
        SELECT current_user, session_user, current_database(), current_schemas(true),
          ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE'))
    """).fetchone()
    keys = [["pg_proc", n] for n in NAMES]
    rows = [catalog_row("pg_proc", "proname", "proowner", f"proname IN {NAMES}",
                        ns="pronamespace", kind="prokind", args="proargtypes::oid[]")]
    if with_types:
        rows.append(catalog_row("pg_type", "typname", "typowner", f"typname IN {TYPES}",
                                ns="typnamespace", kind="typtype"))
        keys.extend(["pg_type", n] for n in TYPES)
    objects = db.execute("SELECT coalesce(json_agg(obj),'[]') FROM (" +
                         " UNION ALL ".join(rows) + ") q").fetchone()[0]
    names = sorted({actor, session, *(r["owner"] for r in objects)})
    roles = db.execute(ROLES.replace("ACTOR", "current_user") + " WHERE rolname = ANY(%s)", (names,)).fetchone()[0]
    return dict(database=database, actor=actor, sessionUser=session, roles=roles, searchPath=path,
                usableSchemas=usable, objects=objects, closedNames=keys)


def pending_now(label, i, withheld):
    # Preserve the original native digest, including its historical
    # withholding mask. Some of these facts now determine a refusal.
    return withheld and label != "shadow" and not (
        label in ("scalar", "rows") and i in (3801, 3802, 4072))


def compare(args, db, path, observations, label, cases, snapshots, withheld=()):
    before = db.execute(projection(ATTRS)).fetchone()[0] or []
    for image, data in snapshots:
        sql = [query for _, query in cases]
        forms, docs = paired(args.binary, path, data, sql)
        for (i, query), form, doc in zip(cases, forms, docs, strict=True):
            for text in (query, form):
                checked_report(args.binary, path, text, doc)
            result = observe(db, query)
            require(result == observe(db, form), (label, query, form, result))
            code, after = result
            pending = i in withheld
            # OIDs depend on bootstrap allocation. Preserve native attribute order.
            normalized = [{k: v for k, v in r.items() if k != "oid"} for r in (after or [])]
            observations.append((label, image, i, query, form, normalized, code, pending))
            require("outputRoutinePropertyState" not in doc and "catalogUnchanged" not in doc, doc)
            if pending_now(label, i, pending) or args.baseline:
                require(doc["status"] == "unsupported" and "routinePropertyUpdate" not in doc, (label, query, doc))
            elif code != "00000":
                require(doc["status"] == "invalid" and "routinePropertyUpdate" not in doc and
                        doc["diagnostic"]["code"] == "postgresql." + code, (label, result, query, doc))
            else:
                require(doc["status"] == "valid" and doc.get("routinePropertyUpdate"), (label, query, doc))
                require(replay(before, doc["routinePropertyUpdate"]) == after, (label, query, doc, after))


def guard_images(state):
    guards = []
    for label in ("open", "incompleteType", "mixed", "badOid", "unknownKind", "unusable", "missingActor"):
        o = deepcopy(state)
        snapshot = dict(tables=[], objectOwners=o)
        if label == "open":
            o["closedNames"].remove(["pg_proc", "witness_1"])
        elif label == "incompleteType":
            o["closedNames"].remove(["pg_type", "int4"])
        elif label == "mixed":
            snapshot["renameState"] = dict(owners=o, relations=[], members=[], signatures=[])
        elif label == "badOid":
            next(r for r in o["objects"] if r["catalog"] == "pg_proc" and r["args"] != [23])["args"] = [99999]
        elif label == "unknownKind":
            next(r for r in o["objects"] if r["catalog"] == "pg_proc" and r["args"] != [23])["kind"] = "w"
        elif label == "unusable":
            o["usableSchemas"].remove("public")
            o["searchPath"].remove("public")
        else:
            o["roles"] = []
        guards.append((label, snapshot))
    return guards


def controls(args, db, path, observations):
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path=pg_catalog,public")
        for t in INPUTS:
            db.execute(f"CREATE FUNCTION public.witness_1({t}) RETURNS int RETURN 1")
        db.execute("ALTER FUNCTION public.witness_1(integer) SET work_mem='4MB'")
        state = owners(db, True)
        queries = [f"ALTER FUNCTION public.witness_1({t}) STRICT COST 0.1" for t in INPUTS]
        queries += ["ALTER FUNCTION witness_1(integer) RESET work_mem SET enable_hashjoin TO on",
                    "ALTER FUNCTION witness_1(integer,text) STRICT", "ALTER FUNCTION witness_1() STRICT",
                    "ALTER FUNCTION witness_1 STABLE"]
        compare(args, db, path, observations, "signatures", list(enumerate(queries)), images(state, True))
        guards = guard_images(state)
        compare(args, db, path, observations, "guard", [(0, queries[1])], guards, {0})
        db.execute("CREATE TYPE public.text AS ENUM ('local')")
        db.execute("SET LOCAL search_path=public,pg_catalog")
        compare(args, db, path, observations, "shadow", [(0, queries[6])], images(owners(db, True), True), {0})
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path=pg_catalog,public")
        db.execute(SCENARIOS["scalar"])
        db.execute("CREATE ROLE keeper; CREATE ROLE editor; GRANT keeper TO editor WITH INHERIT TRUE")
        db.execute("ALTER FUNCTION public.witness_1() OWNER TO keeper")
        db.execute("SET LOCAL ROLE editor")
        queries = ["ALTER FUNCTION witness_1() SECURITY DEFINER", "ALTER ROUTINE witness_1 STRICT",
                   "ALTER FUNCTION witness_1 LEAKPROOF", "ALTER FUNCTION AUTHORIZATION STRICT",
                   "ALTER FUNCTION AUTHORIZATION STRICT STRICT"]
        compare(args, db, path, observations, "ownership", list(enumerate(queries)), images(owners(db), True))
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path=pg_catalog,public")
        db.execute(SCENARIOS["procedure"])
        queries = ["ALTER PROCEDURE witness_1() SECURITY DEFINER", "ALTER PROCEDURE witness_1 STRICT",
                   "ALTER ROUTINE witness_1() SECURITY INVOKER", "ALTER FUNCTION witness_1() STRICT"]
        compare(args, db, path, observations, "procedureKind", list(enumerate(queries)), images(owners(db), True))

    for direction, withheld in (("IN", set()), ("OUT", {0, 1, 2})):
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL search_path=pg_catalog,public")
            db.execute(f"CREATE PROCEDURE public.witness_1({direction} val int) LANGUAGE sql AS 'SELECT 1'")
            queries = ["ALTER PROCEDURE witness_1(integer) SECURITY DEFINER",
                       "ALTER ROUTINE witness_1(integer) SECURITY DEFINER",
                       "ALTER PROCEDURE witness_1(text) SECURITY DEFINER",
                       "ALTER FUNCTION witness_1(integer) STRICT",
                       "ALTER PROCEDURE witness_1() SECURITY DEFINER"]
            compare(args, db, path, observations, direction, list(enumerate(queries)),
                    images(owners(db, True), True), withheld)
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA app; SET LOCAL search_path=pg_catalog,app,public")
        db.execute("CREATE PROCEDURE app.witness_1(IN val int) LANGUAGE sql AS 'SELECT 1'")
        db.execute("CREATE FUNCTION public.witness_1(int) RETURNS int RETURN 1")
        queries = ["ALTER FUNCTION witness_1 STRICT", "ALTER FUNCTION witness_1(integer) STRICT",
                   "ALTER FUNCTION public.witness_1(integer) STRICT"]
        compare(args, db, path, observations, "mask", list(enumerate(queries)), images(owners(db, True), True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    observations = []
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.execute("SHOW server_version_num").fetchone()[0] == "160015", "expected PG16.15")
        path = Path(tmp) / "schema.json"
        cases = [(i, q) for i, q, _ in pairs(args.binary, path) if i not in EXCLUDED]
        require(len(cases) == 48, "changed routine property subset")
        for label, setup in SCENARIOS.items():
            with db.transaction(force_rollback=True):
                db.execute("SET LOCAL search_path=pg_catalog,public")
                if setup:
                    db.execute(setup)
                hidden = HIDDEN if label in ("scalar", "rows") else set()
                compare(args, db, path, observations, label, cases, images(owners(db), True), hidden)
        controls(args, db, path, observations)
    result = digest(observations)
    counts = Counter("held" if pending_now(label, i, held) else "valid" if code == "00000" else "invalid"
                     for label, _, i, *_, code, held in observations)
    print("Routine property owners", len(observations), counts, result)
    require(result == PIN, "changed native observations")


if __name__ == "__main__":
    main()
