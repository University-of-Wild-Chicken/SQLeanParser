#!/usr/bin/env python3
"""Compare raw type names against the closed pg_type rows used by ownership commands."""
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

from check_address_production_pairs_cli import ACTORS, catalog_row, read
from check_assurance_cli import EXE
from check_initial_raw_types_cli import BRIDGE, INPUTS, lookup_plan, outcome
from check_postgresql_cli import connection, sql_literal
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_typed_production_incidence_cli import EMPTY, server_headers
from check_typed_raw_modes_cli import typed
from table_creation_catalog import NAMESPACE_SQL

PROFILE = "sqlean-pg16-owner-typename-v0.1"
TYPE_ROWS = catalog_row("pg_type", "typname", "typowner",
                        "typname=ANY(%s) OR oid IN (SELECT typarray FROM pg_type WHERE typname=ANY(%s))",
                        ns="typnamespace", kind="typtype", acl="typacl", array_oid="nullif(typarray,0)",
                        implicit="typsubscript='array_subscript_handler'::regproc",
                        row_type="EXISTS (SELECT FROM pg_class c WHERE c.oid=o.typrelid AND c.relkind<>'c')")


def inventory(conn, names, absent=()):
    db, user, session, path, schemas = conn.execute("""
        SELECT current_database(),current_user,session_user,current_schemas(true),
          ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE'))""").fetchone()
    require(not (set(schemas) & set(absent)), absent)
    objects = [r for r, in conn.execute(TYPE_ROWS, (names, names))]
    types = [["pg_type", n] for n in names]
    spaces = [["pg_namespace", n] for n in absent]
    return dict(database=db, actor=user, sessionUser=session, roles=read(conn, ACTORS),
                searchPath=path, usableSchemas=schemas, objects=objects, closedNames=types + spaces)


def native(conn, spelling):
    try:
        with conn.transaction(force_rollback=True):
            return conn.execute("SELECT public.sqlean_lookup(%s)", (spelling,)).fetchone()[0]
    except psycopg.Error as e:
        return e.sqlstate


def compare(binary, path, conn, snapshot, source, canonical=None):
    path.write_text(json.dumps(snapshot))
    a = typed(binary, "type-name", source, "--schema", path)
    b = typed(binary, "type-name", a["canonical"], "--schema", path)
    require((canonical is None or a["canonical"] == canonical) and a["canonical"] == b["canonical"]
            and a["node"] == b["node"] and a["static"] == b["static"], ("canonical", source))
    report = a["static"]
    profile = "sqlean-pg16-namespace-typename-v0.1" if "tableNamespace" in snapshot else PROFILE
    require(report.get("profile") == profile and report["externalConditions"], (source, report))
    result = outcome(report)
    for spelling in (source, a["canonical"]):
        observed = native(conn, spelling)
        require(result == observed, (spelling, result, observed))
    if report["status"] == "valid":
        desc = report["result"]
        row = conn.execute("""
            SELECT n.nspname, t.typname FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
            WHERE t.oid=%s AND t.typisdefined""", (desc["typeOid"],)).fetchone()
        require(row == (desc["schema"], desc["name"]), (source, desc, row))
        return "valid"
    return result


def generated(binary, path, conn):
    cases = [(p["mode"], p["sql"]) for p in probes() + probes(True)
             if p["mode"] == "type-name" or p["mode"].startswith("plpgsql-assign")]
    require(hashlib.sha256(json.dumps(cases, separators=(",", ":")).encode()).hexdigest() == INPUTS,
            "unreviewed type fragments")
    empty = path.with_name("empty.json")
    # Select the original open plans before testing the supplied inventory.
    empty.write_text(json.dumps(dict(EMPTY, rawModeInitialTypes=False)))
    before, after = Counter(), Counter()
    for mode, source in cases:
        if mode != "type-name":
            continue
        prior = typed(binary, mode, source, "--schema", empty)
        if prior["static"]["status"] != "unsupported":
            continue
        plan = lookup_plan(prior)
        name, ns = plan["name"], plan["schema"] or "public"
        require(not plan["modifierCount"] and plan["database"] in (None, "witness_1")
                and ns in ("public", "abort", "authorization", "witness_1"), plan)
        with conn.transaction(force_rollback=True):
            if ns != "public":
                conn.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(ns)))
            conn.execute("SET LOCAL search_path=public,pg_catalog")
            vacant = inventory(conn, [name])
            before[compare(binary, path, conn, dict(EMPTY, objectOwners=vacant), source, prior["canonical"])] += 1
            create = ["CREATE TYPE {} AS ENUM ('label')", "CREATE TYPE {} AS (i integer)",
                      "CREATE DOMAIN {} AS pg_catalog.int4", "CREATE TABLE {}(i integer)"][sum(after.values()) % 4]
            conn.execute(sql.SQL(create).format(sql.Identifier(ns, name)))
            present = inventory(conn, [name])
            after[compare(binary, path, conn, dict(EMPTY, objectOwners=present), source, prior["canonical"])] += 1
    require(before == {"42704": 346, "valid": 3} and after == {"valid": 349}, (before, after))
    print("Raw type-name ownership lookup", before, after)


def controls(binary, path, conn):
    conn.execute("CREATE SCHEMA first; CREATE DOMAIN public.x AS integer; CREATE TYPE first.x AS ENUM ('a')")
    conn.execute("CREATE DOMAIN public._t AS integer; CREATE DOMAIN public.t AS integer")
    conn.execute("CREATE TYPE first.r AS RANGE (subtype=integer,multirange_type_name=first.m)")
    conn.execute("CREATE TYPE first.c AS (i int); CREATE TABLE public.tab (v integer)")
    conn.execute("CREATE DOMAIN public.text AS integer; SET search_path=first, public, pg_catalog")
    arr, = conn.execute("SELECT typarray FROM pg_type WHERE oid='public.t'::regtype").fetchone()
    generated, = conn.execute("SELECT typname FROM pg_type WHERE oid=%s", (arr,)).fetchone()
    require(generated != "_t", "expected the domain to force another array name")
    owners = inventory(conn, ["x", "_x", "t", generated, "r", "m", "c", "tab", "text", "absent"], ["gone"])
    variants = [
        dict(EMPTY, objectOwners=owners),
        dict(tables=[], renameState=dict(owners=owners, relations=[], members=[], signatures=[])),
    ]
    variants.append(dict(EMPTY, catalogObjects=dict(
        inventory=variants[1]["renameState"], closedNames=owners["closedNames"],
        casts=[], transforms=[], loCompatPrivileges=False, descriptions=[], membership=[])))
    for snapshot in variants:
        for text in ["x", "public.x", "first.x[]", "SETOF t ARRAY[1]", generated, "r", "m[]", "c",
                     "tab[]", "text", "text[]", "pg_catalog.text", "witness_1.public.t[]"]:
            require(compare(binary, path, conn, snapshot, text) == "valid", text)
        for text, state in [("absent", "42704"), (generated + "[]", "42704"), ("gone.t", "3F000"),
                            ("other.gone.t", "0A000"), ("x(3)", "42601"), ("tab(DEFAULT)", "42601")]:
            require(compare(binary, path, conn, snapshot, text) == state, text)
    not_closed = {**owners, "closedNames": []}
    missing_array = {**owners, "objects": [o for o in owners["objects"] if o["oid"] != arr]}
    for snapshot, text in [(not_closed, "x"), (not_closed, "absent"), (not_closed, "text"),
                           (missing_array, "t[]"), (owners, "unregistered"), (owners, "unknown_schema.x"),
                           (owners, "pg_temp.x")]:
        path.write_text(json.dumps(dict(EMPTY, objectOwners=snapshot)))
        doc = typed(binary, "type-name", text, "--schema", path)["static"]
        require(doc["status"] == "unsupported" and "result" not in doc, (text, doc))
    bad = deepcopy(owners)
    bad["objects"].append(bad["objects"][0])
    for snapshot in [dict(EMPTY, objectOwners=bad), dict(EMPTY, objectOwners=owners, extra=True),
                     {**variants[1], "objectOwners": owners}]:
        path.write_text(json.dumps(snapshot))
        doc = typed(binary, "type-name", "x", "--schema", path)["static"]
        require(doc["status"] == "unsupported" and doc.get("profile") != PROFILE, doc)
    names = dict(EMPTY, tableNamespace=read(conn, NAMESPACE_SQL))
    for text in ["vacant_name", "SETOF vacant_name", "vacant_name[]", "first.vacant_name",
                 "public.vacant_name ARRAY[3]", "first.t", "first.tab", "vacant_name(2)"]:
        require(compare(binary, path, conn, names, text) == "42704", text)
    path.write_text(json.dumps(names))
    for text in ["text", "x", "public.t[]", "unknown_schema.x", "witness_1.public.vacant_name"]:
        doc = typed(binary, "type-name", text, "--schema", path)["static"]
        require(doc["status"] == "unsupported" and "result" not in doc, (text, doc))
    print("57 owner controls, eight table namespace refusals and 15 guards")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as temp, connection(args) as pg:
        library = Path(temp) / "lookup.so"
        subprocess.run(["cc", "-fPIC", "-shared", "-I", server_headers(args.local_bin), BRIDGE,
                        "-o", library], check=True)
        kwargs = dict(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], autocommit=True)
        with psycopg.connect(dbname="postgres", **kwargs) as setup:
            setup.execute("CREATE DATABASE witness_1")
        with psycopg.connect(dbname="witness_1", **kwargs) as db:
            require(db.info.server_version == 160015, db.info.server_version)
            db.execute("CREATE FUNCTION public.sqlean_lookup(text) RETURNS text AS "
                       + sql_literal(str(library)) + ",'sqlean_type_lookup' LANGUAGE C STRICT")
            generated(args.binary, Path(temp) / "schema.json", db)
            controls(args.binary, Path(temp) / "schema.json", db)


if __name__ == "__main__":
    main()
