#!/usr/bin/env python3
"""Check user-defined type and array lookup against the PostgreSQL TypeName entry."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_assurance_cli import EXE
from check_initial_raw_types_cli import BRIDGE, INPUTS, lookup_plan, outcome
from check_postgresql_cli import connection, sql_literal
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_typed_production_incidence_cli import EMPTY, server_headers
from check_typed_raw_modes_cli import typed

PROFILE = "sqlean-pg16-bound-typename-v0.1"


def snapshot(conn, namespaces):
    # Obtain array identities by following typarray, even when the default
    # underscored name was already taken. Include unrelated shadowing types.
    types, pairs, relations = [], [], []
    for ns, name, kind, oid, array_oid, array_name, supported in conn.execute("""
        SELECT n.nspname, t.typname, t.typtype::pg_catalog.text, t.oid, a.oid, a.typname,
               t.typisdefined AND t.typmodin=0 AND a.typisdefined AND a.typmodin=0
               AND a.typelem=t.oid AND t.typnamespace=a.typnamespace
        FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
        LEFT JOIN pg_type a ON a.oid=t.typarray
        WHERE n.nspname=ANY(%s) AND n.nspname<>'pg_catalog' ORDER BY t.oid
        """, (namespaces,)):
        identity = dict(schema=ns, name=name)
        types.append(identity)
        if kind == "c":
            relations.append(identity)
        if kind in ("c", "d", "r", "m") and supported:
            pairs.append(dict(identity, oid=oid, kind=kind, arrayOid=array_oid, arrayName=array_name))
    path, = conn.execute("SELECT current_schemas(true)").fetchone()
    require(path == namespaces, (path, namespaces))
    catalog = dict(database="witness_1", searchPath=path, closedNamespaces=path,
                   enums=[], relations=relations, otherTypes=types)
    return dict(EMPTY, typeCatalog=catalog, rawModeTypeBindings=pairs)


def pair(binary, path, conn, source, expected, form=None):
    a = typed(binary, "type-name", source, "--schema", path)
    b = typed(binary, "type-name", a["canonical"], "--schema", path)
    require(a["node"] == b["node"] and a["static"] == b["static"] and a["canonical"] == b["canonical"],
            ("noncanonical", source, a, b))
    if form is not None:
        require(a["canonical"] == form, ("rendering changed", source, form))
    doc = a["static"]
    require(doc.get("profile") == PROFILE and doc["externalConditions"], (source, doc))
    if expected == "valid":
        desc = doc["result"]
        ns, name = conn.execute("""
            SELECT n.nspname, t.typname FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
            WHERE t.oid=%s""", (desc["typeOid"],)).fetchone()
        require(doc["status"] == "valid" and (desc["schema"], desc["name"]) == (ns, name), (source, doc))
    else:
        require(outcome(doc) == expected, (source, doc))
    for spelling in (source, a["canonical"]):
        try:
            with conn.transaction(force_rollback=True):
                observed, = conn.execute("SELECT public.sqlean_lookup(%s)", (spelling,)).fetchone()
        except psycopg.Error as exc:
            observed = exc.sqlstate
        require(outcome(doc) == observed, (spelling, doc, observed))


def generated(binary, path, conn):
    cases = [(p["mode"], p["sql"]) for p in probes() + probes(True)
             if p["mode"] == "type-name" or p["mode"].startswith("plpgsql-assign")]
    require(hashlib.sha256(json.dumps(cases, separators=(",", ":")).encode()).hexdigest() == INPUTS,
            "unreviewed type inputs")
    empty = path.with_name("empty.json")
    empty.write_text(json.dumps(EMPTY))
    counts = Counter()
    for mode, source in cases:
        if mode != "type-name":
            continue
        earlier = typed(binary, mode, source, "--schema", empty)
        if earlier["static"].get("staticContract", {}).get("kind") != "type-lookup":
            continue
        plan = lookup_plan(earlier)
        ns, name = plan["schema"] or "public", plan["name"]
        require(plan["database"] in (None, "witness_1") and ns in ("public", "witness_1", "abort", "authorization"),
                (source, plan))
        with conn.transaction(force_rollback=True):
            if ns != "public":
                conn.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(ns)))
            conn.execute(sql.SQL("CREATE DOMAIN {} AS numeric(7,2)").format(sql.Identifier(ns, name)))
            spaces = list(dict.fromkeys(["public", "pg_catalog", ns]))
            conn.execute(sql.SQL("SET LOCAL search_path = {}").format(
                sql.SQL(",").join(map(sql.Identifier, spaces))))
            data = snapshot(conn, spaces)
            require(len(data["rawModeTypeBindings"]) == 1, source)
            path.write_text(json.dumps(data))
            expected = "42601" if plan["modifierCount"] else "valid"
            pair(binary, path, conn, source, expected, earlier["canonical"])
            counts[expected] += 1
    require(counts == {"valid": 349, "42601": 3}, counts)
    print("Domain lookup", counts)


def controls(binary, path, conn):
    conn.execute("CREATE SCHEMA first; CREATE TABLE first.t (v int); CREATE DOMAIN public.t AS integer")
    conn.execute("CREATE TYPE public.r AS RANGE (subtype=integer); CREATE TYPE public.record_t AS (n int)")
    conn.execute("CREATE DOMAIN public._x AS int; CREATE DOMAIN public.x AS int")
    conn.execute("CREATE DOMAIN public.xml AS int; CREATE TYPE first.x AS ENUM ('a')")
    conn.execute("SET search_path = first, public, pg_catalog")
    data = snapshot(conn, ["first", "public", "pg_catalog"])
    path.write_text(json.dumps(data))
    for source in ["t", "t[]", "public.t", "SETOF t ARRAY[2]", "public.r", "r[]", "r_multirange[]",
                   "record_t[][]", "public._x", "public.x[]", "public.__x", "xml", "witness_1.public.t"]:
        pair(binary, path, conn, source, "valid")
    for source in ["t(1)", "public.r(DEFAULT)", "record_t(7)[]", "public.__x(1)"]:
        pair(binary, path, conn, source, "42601")
    pair(binary, path, conn, "public.__x[]", "42704")
    # first.x is deliberately opaque. Missing evidence about earlier objects
    # or an incomplete schema cannot be replaced by a match farther down the path.
    later = [r for r in data["rawModeTypeBindings"] if r["schema"] == "public"]
    for text, schema in [("x", data), ("t", dict(data, rawModeTypeBindings=later)),
                         ("t", dict(data, rawModeTypeBindings=[])),
                         ("xml", dict(data, rawModeTypeBindings=later,
                                      typeCatalog=dict(data["typeCatalog"], closedNamespaces=["public", "pg_catalog"])))]:
        path.write_text(json.dumps(schema))
        doc = typed(binary, "type-name", text, "--schema", path)["static"]
        require(doc["status"] == "unsupported", (text, doc))
    row = later[0]
    for rows in [[row, row], [dict(row, arrayOid=row["oid"])], [dict(row, oid=23)],
                 [dict(row, arrayName="missing")], [dict(row, kind="b")], [dict(row, stale=True)]]:
        path.write_text(json.dumps(dict(data, rawModeTypeBindings=rows)))
        bad = subprocess.run([binary, "--postgres-typed", "--mode", "type-name", "--schema", path],
                             input="t", text=True, capture_output=True)
        require(bad.returncode and "rawModeTypeBindings" in bad.stdout + bad.stderr, (rows, bad))
    print("18 paired composite, domain and range controls, four partial catalogs and six malformed inventories")


def shadowed_scalars(binary, path, conn):
    # These unqualified spellings are GenericType nodes in PostgreSQL.
    # Even a familiar scalar name can denote a user-defined domain.
    names = ["text", "date", "uuid", "name", "json", "jsonb", "bytea", "int4"]
    for name in names:
        conn.execute(sql.SQL("CREATE DOMAIN public.{} AS pg_catalog.int4").format(sql.Identifier(name)))
    conn.execute('CREATE SCHEMA "Quoted"; CREATE DOMAIN "Quoted"."Text" AS pg_catalog.int4')
    conn.execute('SET search_path = first, public, pg_catalog, "Quoted"')
    data = snapshot(conn, ["first", "public", "pg_catalog", "Quoted"])
    path.write_text(json.dumps(data))
    for source in names + ['"text"', 'text[]', 'SETOF text ARRAY[3]', '"Quoted"."Text"', 'public.text[]']:
        pair(binary, path, conn, source, "valid")
    for source in ["text(3)", "text(DEFAULT)", "SETOF text(2)[]", '"Quoted"."Text"(2)']:
        pair(binary, path, conn, source, "42601")
    # The SQL-standard spelling bypasses namespace search, unlike int4.
    result = typed(binary, "type-name", "integer", "--schema", path)["static"]
    require(outcome(result) == "23/-1/0", result)
    partial = dict(data, typeCatalog=dict(data["typeCatalog"], closedNamespaces=["public", "pg_catalog", "Quoted"]),
                   rawModeTypeBindings=[r for r in data["rawModeTypeBindings"] if r["schema"] != "first"])
    opaque = dict(data, rawModeTypeBindings=[r for r in data["rawModeTypeBindings"]
                                            if r["name"] not in ("text", "int4")])
    for state in [partial, opaque]:
        path.write_text(json.dumps(state))
        for source in ["text", "text(3)", "text(DEFAULT)", "text[]", "int4"]:
            result = typed(binary, "type-name", source, "--schema", path)["static"]
            require(result["status"] == "unsupported", (source, result))
    print("17 paired cases for shadowed names, one SQL-standard type and ten partial catalog checks")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", type=Path, default=EXE)
    ap.add_argument("--local-bin", type=Path, required=True)
    args = ap.parse_args()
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
            shadowed_scalars(args.binary, Path(temp) / "schema.json", db)


if __name__ == "__main__":
    main()

