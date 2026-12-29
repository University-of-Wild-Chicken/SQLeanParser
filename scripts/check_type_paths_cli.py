#!/usr/bin/env python3
"""Replay type fragments and ALTER OWNER against separate name and object inventories."""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_address_production_pairs_cli import checked_report, read
from check_assurance_cli import EXE
from check_initial_raw_types_cli import BRIDGE, INPUTS, lookup_plan, outcome
from check_object_owner_cli import ROLES
from check_owner_type_names_cli import inventory, native
from check_partial_privileges_cli import images, issue, normalized
from check_postgresql_cli import connection, sql_literal
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_role_prerequisites_cli import paired
from check_typed_production_incidence_cli import EMPTY, server_headers
from check_typed_raw_modes_cli import typed
from table_creation_catalog import NAMESPACE_SQL


def snapshot(db, keys):
    owner = inventory(db, keys)
    owner["roles"] = read(db, ROLES.replace("ACTOR", "current_user"))
    owner["closedNames"] = []
    return dict(EMPTY, tableNamespace=read(db, NAMESPACE_SQL), objectOwners=owner)


def fragment(args, path, db, ctx, text):
    path.write_text(json.dumps(ctx))
    a = typed(args.binary, "type-name", text, "--schema", path)
    b = typed(args.binary, "type-name", a["canonical"], "--schema", path)
    require(a["static"] == b["static"] and a["node"] == b["node"] and a["canonical"] == b["canonical"], text)
    doc = a["static"]
    observed = native(db, text)
    require(observed == native(db, a["canonical"]), (text, a["canonical"]))
    if args.baseline:
        require(doc["status"] == "unsupported" and "result" not in doc, (text, doc))
    else:
        require(doc.get("profile") == "sqlean-pg16-scoped-typename-v0.1" and doc["externalConditions"]
                and outcome(doc) == observed, (text, doc, observed))
        if doc["status"] == "valid":
            desc = doc["result"]
            row = db.execute("""
                SELECT nspname,typname FROM pg_type JOIN pg_namespace ON typnamespace=pg_namespace.oid
                WHERE pg_type.oid=%s AND typisdefined""", (desc["typeOid"],)).fetchone()
            require(row == (desc["schema"], desc["name"]), (text, row, desc))
    return "00000" if "/" in observed else observed


def generated(args, path, db):
    cases = [(p["mode"], p["sql"]) for p in probes() + probes(True)
             if p["mode"] == "type-name" or p["mode"].startswith("plpgsql-assign")]
    require(hashlib.sha256(json.dumps(cases, separators=(",", ":")).encode()).hexdigest() == INPUTS, "type inputs")
    empty = path.with_name("empty.json")
    # Select the original open plans before testing the supplied inventory.
    empty.write_text(json.dumps(dict(EMPTY, rawModeInitialTypes=False)))
    absent, present = Counter(), Counter()
    for mode, text in cases:
        if mode != "type-name":
            continue
        doc = typed(args.binary, mode, text, "--schema", empty)
        if doc["static"]["status"] != "unsupported":
            continue
        plan = lookup_plan(doc)
        name, ns = plan["name"], plan["schema"] or "public"
        with db.transaction(force_rollback=True):
            if ns != "public":
                db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(ns)))
            spaces = list(dict.fromkeys(["public", ns, "pg_catalog"]))
            db.execute(sql.SQL("SET LOCAL search_path={}").format(sql.SQL(",").join(map(sql.Identifier, spaces))))
            absent[fragment(args, path, db, snapshot(db, [name]), text)] += 1
            create = ["CREATE TYPE {} AS ENUM ('x')", "CREATE TYPE {} AS (n integer)",
                      "CREATE DOMAIN {} AS pg_catalog.int4", "CREATE TABLE {}(n integer)"][sum(present.values()) % 4]
            db.execute(sql.SQL(create).format(sql.Identifier(ns, name)))
            present[fragment(args, path, db, snapshot(db, [name]), text)] += 1
    require(absent == {"42704": 346, "00000": 3} and present == {"00000": 349}, (absent, present))
    print("Type paths", dict(sorted(absent.items())), dict(present), flush=True)


KEYS = ["d", "e", "t", "c", "absent", "r", "x"]


def apply(db, q):
    try:
        with db.transaction(force_rollback=True):
            db.execute(q, prepare=False)
            return "00000", sorted(normalized(inventory(db, KEYS)["objects"]), key=lambda r: r["oid"])
    except psycopg.Error as exc:
        return exc.sqlstate, None


def owners(args, path, db):
    db.execute("""
        CREATE ROLE receiver; CREATE ROLE reader;
        CREATE SCHEMA app; GRANT USAGE ON SCHEMA app TO PUBLIC;
        GRANT CREATE ON SCHEMA app, public TO receiver;
        CREATE DOMAIN app._d AS integer;
        CREATE DOMAIN app.d AS integer;
        CREATE TYPE public.d AS ENUM ('p');
        CREATE TYPE app.e AS ENUM ('a');
        CREATE TABLE app.t (n integer);
        CREATE TYPE app.c AS (n integer);
        CREATE TYPE app.r AS RANGE (SUBTYPE=integer);
        CREATE DOMAIN public.x AS integer;
        REVOKE ALL ON TYPE app.d FROM PUBLIC;
        GRANT USAGE ON TYPE app.d TO receiver;
        SET search_path=app,public,pg_catalog
    """)
    counts = Counter()
    deferred = 0
    targets = ["d", "app.d", "public.d", "e", "t", "c", "r", "x", "absent", "app.x"]
    queries = [f"ALTER {kind} {name} OWNER TO {who}" for name in targets for kind in ("TYPE", "DOMAIN")
               for who in ("CURRENT_ROLE", "receiver")]
    for actor in ("sqlean_test", "reader"):
        with db.transaction(force_rollback=True):
            db.execute(sql.SQL("SET LOCAL ROLE {}").format(sql.Identifier(actor)))
            ctx = snapshot(db, KEYS)
            before = sorted(normalized(ctx["objectOwners"]["objects"]), key=lambda r: r["oid"])
            results = [apply(db, q) for q in queries]
            for key, env in images(ctx["objectOwners"], direct=True):
                env["tableNamespace"] = ctx["tableNamespace"]
                forms, reports = paired(args.binary, path, env, queries)
                seen = set()
                for q, form, report, (state, after) in zip(queries, forms, reports, results, strict=True):
                    require(apply(db, form) == (state, after), (actor, q, form))
                    counts[state] += 1
                    if args.baseline:
                        require(report["status"] == "unsupported", (actor, key, q, report))
                        continue
                    # Changing a range or composite owner also touches an unregistered
                    # multirange or backing relation. Preserve that uncertainty.
                    if q in ("ALTER TYPE c OWNER TO receiver", "ALTER TYPE r OWNER TO receiver") and actor == "sqlean_test":
                        require(issue(report) == "deferred" and state == "00000", (q, report))
                        deferred += 1
                        continue
                    require(issue(report) == state, (actor, key, q, state, report))
                    if state == "00000":
                        require(sorted(normalized(report["outputObjectOwners"]), key=lambda r: r["oid"]) == after
                                and report.get("catalogUnchanged", False) == (before == after), (actor, key, q, "owner"))
                    if (state, before == after) not in seen:
                        for text in (q, form):
                            checked_report(args.binary, path, text, report)
                        seen.add((state, before == after))
    require(counts == {"00000": 60, "42501": 60, "42704": 48, "42809": 72}, counts)
    require(deferred == (0 if args.baseline else 6), deferred)
    print("Type ownership", sum(counts.values()), dict(sorted(counts.items())), flush=True)
    return snapshot(db, KEYS)


def observe_comment(db, q):
    with db.transaction(force_rollback=True):
        try:
            db.execute(q, prepare=False)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        changed = db.execute("""SELECT objoid, description FROM pg_description
            WHERE classoid='pg_type'::regclass AND objsubid=0 AND description='tag'""").fetchall()
        return "00000", changed


def comments(args, path, db):
    counts = Counter()
    targets = ["d", "app.d", "d[]", "public.d", "public.d[]", "e", "t", "c", "r", "x", "absent", "app.x"]
    queries = [f"COMMENT ON {kind} {name} IS 'tag'" for name in targets for kind in ("TYPE", "DOMAIN")]
    for actor in ("sqlean_test", "reader"):
        with db.transaction(force_rollback=True):
            db.execute(sql.SQL("SET LOCAL ROLE {}").format(sql.Identifier(actor)))
            ctx = snapshot(db, KEYS)
            results = [observe_comment(db, q) for q in queries]
            for key, env in images(ctx["objectOwners"], direct=True):
                if key == "catalogObjects":
                    continue  # A complete description inventory uses a different successor.
                env["tableNamespace"] = ctx["tableNamespace"]
                forms, reports = paired(args.binary, path, env, queries)
                seen = set()
                for q, form, doc, (state, patch) in zip(queries, forms, reports, results, strict=True):
                    require(observe_comment(db, form) == (state, patch), (q, form))
                    counts[state] += 1
                    if args.baseline:
                        require(doc["status"] == "unsupported", (actor, key, q, doc))
                        continue
                    require(issue(doc) == state, (actor, key, q, state, doc))
                    if state == "00000":
                        address = doc["commentAddress"]
                        require(address["catalog"] == "pg_type" and address["subId"] == 0
                                and doc["commentCatalog"] == "pg_description"
                                and patch == [(address["oid"], doc["descriptionChange"])]
                                and "outputDescriptions" not in doc, (q, doc, patch))
                    if state not in seen:
                        for text in (q, form):
                            checked_report(args.binary, path, text, doc)
                        seen.add(state)
    require(counts == {"00000": 26, "42501": 26, "42704": 16, "42809": 28}, counts)
    print("Type comments", sum(counts.values()), dict(sorted(counts.items())), flush=True)


def guards(args, path, db, ctx):
    owners = ctx["objectOwners"]
    # A shadowed object can be omitted, but the visible one cannot.
    for schema, target in (("public", "d"), ("app", "public.d")):
        smaller = deepcopy(ctx)
        smaller["objectOwners"]["objects"] = [o for o in owners["objects"] if o["schema"] != schema]
        for text in (target, target + "[]"):
            require(fragment(args, path, db, smaller, text) == "00000", text)
    missing = deepcopy(ctx)
    missing["objectOwners"]["objects"] = [o for o in owners["objects"] if o["schema"] != "app"]
    different = deepcopy(ctx)
    different["objectOwners"]["searchPath"].reverse()
    outside = deepcopy(ctx)
    outside["other"] = True
    duplicate = deepcopy(ctx)
    duplicate["objectOwners"]["objects"].append(deepcopy(owners["objects"][0]))
    for env in [missing, different, outside, duplicate]:
        path.write_text(json.dumps(env))
        doc = typed(args.binary, "type-name", "d", "--schema", path)["static"]
        require(doc["status"] == "unsupported", doc)
    no_array = deepcopy(ctx)
    no_array["objectOwners"]["objects"] = [o for o in owners["objects"] if not o["implicitArray"]]
    path.write_text(json.dumps(no_array))
    require(typed(args.binary, "type-name", "d[]", "--schema", path)["static"]["status"] == "unsupported",
            "an array name alone cannot supply the array OID")
    for env in [missing, different, outside, no_array]:
        _, docs = paired(args.binary, path, env, ["ALTER DOMAIN d OWNER TO receiver"])
        require(issue(docs[0]) == "deferred", docs[0])
    for text in ("app.d", "SETOF d ARRAY[3]", "d[][]", "witness_1.app.e", "public.x", "x[]", "app.r[]"):
        require(fragment(args, path, db, ctx, text) == "00000", text)
    closed = deepcopy(ctx)
    closed["objectOwners"]["closedNames"] = [["pg_type", "d"]]
    require(fragment(args, path, db, closed, "d[]") == "00000", "already closed name")
    print("Type path controls passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as temp, connection(args) as pg:
        library = Path(temp) / "type-path.so"
        subprocess.run(["cc", "-fPIC", "-shared", "-I", server_headers(args.local_bin), BRIDGE,
                        "-o", library], check=True)
        kwargs = dict(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], autocommit=True)
        with psycopg.connect(dbname="postgres", **kwargs) as setup:
            setup.execute("CREATE DATABASE witness_1")
        with psycopg.connect(dbname="witness_1", **kwargs) as db:
            require(db.info.server_version == 160015, db.info.server_version)
            db.execute("CREATE FUNCTION public.sqlean_lookup(text) RETURNS text AS "
                       + sql_literal(str(library)) + ",'sqlean_type_lookup' LANGUAGE C STRICT")
            path = Path(temp) / "schema.json"
            ctx = owners(args, path, db)
            guards(args, path, db, ctx)
            comments(args, path, db)
            # The generated replay uses an independent namespace with no earlier user types.
            db.execute("RESET search_path; DROP SCHEMA app CASCADE; DROP TYPE public.d; DROP DOMAIN public.x")
            generated(args, path, db)


if __name__ == "__main__":
    main()
