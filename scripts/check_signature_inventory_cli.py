#!/usr/bin/env python3
"""Replay pinned routine headers against a closed type inventory and PostgreSQL 16.15."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_source_bodies import checked_statement
from check_postgresql_grammar_cli import require
from check_required_types_cli import CLOSED, ENV, PATH
from check_select_dependencies_cli import corpus

INDICES = """
3321 3346 3347 3348 3384 3385 3386 3387 3388 3389 3390 3391 3410 3411 3413 3420 3421 3472
3473 3475 3479 3480 3484 3489 3491 3492 3496 3501 3517 3544 3562 3563 3568 3569 3570 3571
3588 3589 3590 3593 3725 4210 4412 26279 26280 26303 26320 26326 26356 26357 26377 26378
26379 26399 26402 26403 26404 26405 26437 26438 26441 26442 26459 26462 26483 26542 26546
26568 26580 26581 26582 26590 26592 26626 26902 26906 26907 26908 26909 26910 26911 26912
26915 26918 26919 26925 26927 26928 26955 26956 26969 26970 26995 26997 26998 26999 27000
27001 27002 27048 27049 27050
"""
MISSING = "routine.missing_signature_type"
SOURCES = "8b5a16ab3a28d0228d7cfd7d0a8134c86fc18527d7f562568e7af5dca703825d"
WITNESSES = "658810cd88cb88b21785373adbf258cd3dd455d530245dc3cdd6585e5e12fa6e"


def native(db, text):
    # Only pinned CREATE commands and fixed controls. Never call the new routine.
    try:
        with db.transaction(force_rollback=True):
            db.execute(text, prepare=True)
    except psycopg.Error as exc:
        return exc.sqlstate
    return "created"


def replay(args, path, db):
    texts = corpus()
    path.write_text(json.dumps(ENV))
    ids = list(map(int, INDICES.split()))
    require(len(set(ids)) == len(ids) == 102, ids)

    def parse(text):
        return checked_statement(args.binary, path, text)

    with ThreadPoolExecutor(max_workers=3) as pool:
        sources = list(pool.map(parse, (texts[i] for i in ids)))
        pairs = [(i, texts[i], r["canonical"]) for i, r in zip(ids, sources, strict=True)]
        require(digest(pairs) == SOURCES, "routine source or canonical SQL changed")
        forms = list(pool.map(parse, (f for _, _, f in pairs)))
    kinds = Counter()
    outcomes = Counter()
    reports = []
    for (i, sql, form), left, right in zip(pairs, sources, forms, strict=True):
        require(left["ast"] == right["ast"] and right["canonical"] == form, i)
        row = left["static"]
        require(row == right["static"], (i, row, right["static"]))
        pl = "bodyAssurance" in row
        kinds["plpgsql" if pl else "sql"] += 1
        if args.baseline:
            prior = "plpgsql.creation_catalog" if pl else "routine_signature"
            require(row["status"] == "unsupported" and code(row) == prior, (i, row))
        else:
            inspect(row)
            reports.append(row["signatureRefusal"])
        a, b = native(db, sql), native(db, form)
        require(a == b, (i, a, b))
        outcomes[a] += 1
    require(kinds == {"sql": 64, "plpgsql": 38} and outcomes == {"42704": 102}, (kinds, outcomes))
    if not args.baseline:
        require(digest(reports) == WITNESSES, ("changed missing type or position", digest(reports)))
    print("102 routine declarations, original and canonical,", dict(kinds), dict(outcomes))


def inspect(row):
    stage = "plpgsql-creation" if "bodyAssurance" in row else "sql-creation"
    require(row["status"] == "invalid" and code(row) == MISSING and row["stage"] == stage and
            "outputCatalog" not in row and "outputColumns" not in row, row)
    proof = row["signatureRefusal"]
    slot = proof["missingType"]
    require(proof["closedPath"] == ([slot["schema"]] if slot["schema"] else PATH), proof)
    return slot


def controls(args, path, db):
    def check(sql, env=ENV):
        path.write_text(json.dumps(env))
        return checked_statement(args.binary, path, sql)["static"]

    cases = [
        ("CREATE FUNCTION f(a int, b missing) RETURNS int LANGUAGE sql AS 'SELECT 1'",
         "argument", 2, False),
        ("CREATE FUNCTION f(a public.missing[]) RETURNS int LANGUAGE sql AS 'SELECT 1'",
         "argument", 1, True),
        ("CREATE FUNCTION f() RETURNS missing LANGUAGE plpgsql AS 'BEGIN RETURN NULL; END'",
         "result", None, False),
        ("CREATE FUNCTION f() RETURNS TABLE (a int, b missing) LANGUAGE sql AS 'SELECT 1, NULL::missing'",
         "table-column", 2, False),
    ]
    for sql, site, pos, array in cases:
        require(native(db, sql) == "42704", sql)
        row = check(sql)
        if args.baseline:
            require(row["status"] == "unsupported", (sql, row))
            continue
        slot = inspect(row)
        require((slot["name"], slot["site"], slot["position"], slot["array"]) ==
                ("missing", site, pos, array), slot)
        require(row == check(sql, dict(ENV, rawModeVariables=[])), sql)
    key = dict(schema="public", name="missing")
    partial = dict(ENV, typeCatalog=dict(CLOSED, closedNamespaces=["public"]))
    require(check(cases[0][0], partial)["status"] == "unsupported", partial)
    qualified = check(cases[1][0], partial)
    if args.baseline:
        require(qualified["status"] == "unsupported", qualified)
    else:
        require(inspect(qualified)["schema"] == "public", qualified)
    # A bare table list permits a conditional domain binding. Supplying
    # a type inventory still requires evidence from that inventory.
    compact = dict(tables=[])
    first = cases[0][0]
    row = check(first, compact)
    if args.baseline:
        require(row["status"] == "unsupported", row)
    else:
        from check_sql_signature_actions_cli import inspect as inspect_signature, native as register
        action = inspect_signature(None, row)
        claim = row["signatureAssurance"]["staticContract"]
        require(claim["freshRegistration"]["sqlstate"] == "42704" and
                action["types"] == [dict(schema="public", name="missing",
                                         layout=dict(kind="domain", baseOid=23, constraints=[]))], row)
        # Use an ordinary owner with no pre-existing routines, as required
        # by the registration comparison.
        with db.transaction(force_rollback=True):
            db.execute("CREATE ROLE inventory_author")
            db.execute("GRANT CREATE ON SCHEMA public TO inventory_author")
            db.execute("SET LOCAL ROLE inventory_author")
            require(register(db, first, action, claim) ==
                    dict(name="f", schema="public", kind="f", set=False), row)
    array = check(cases[1][0], compact)
    if args.baseline:
        require(array["status"] == "unsupported", array)
    else:
        # Qualified array lookup failed with 42704 on the empty server
        # above. Retain the caller contract for a supplied type catalog.
        require(array["status"] == "invalid" and code(array) == "postgresql.42704"
                and array["refutation"] == "initial-routine"
                and array["priorDiagnostic"]["code"] == "routine_signature"
                and array["staticContract"]["conditions"] and array["externalConditions"], array)
    for env in [dict(ENV, typeCatalog=dict(CLOSED, closedNamespaces=[])),
                dict(ENV, typeCatalog=dict(CLOSED, otherTypes=[key])),
                dict(ENV, typeCatalog=dict(CLOSED, relations=[key]))]:
        for sql, *_ in cases[:2]:
            require(check(sql, env)["status"] == "unsupported", (sql, env))
    # A complete table supplies its row type to the existing SQL body checker.
    # The qualified array spelling still exceeds that checker's scope.
    table = dict(ENV, tables=[dict(name="missing", columns=[dict(name="x", type="int")])])
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE public.missing (x int)")
        for (sql, *_), expected in zip(cases[:2], ["valid", "unsupported"], strict=True):
            row = check(sql, table)
            require(native(db, sql) == "created" and row["status"] == expected and
                    "signatureRefusal" not in row, (sql, row))
    db.execute("CREATE TYPE public.missing AS ENUM ('ready')")
    present = dict(ENV, typeCatalog=dict(CLOSED, enums=[dict(key, labels=["ready"])]))
    for sql, *_ in cases:
        require(native(db, sql) == "created" and check(sql, present)["status"] == "unsupported", sql)
    # Resolving the signature does not ensure the SQL body's final column agrees.
    uncast = cases[-1][0].replace("NULL::missing", "NULL")
    require(native(db, uncast) == "42P13" and check(uncast, present)["status"] == "unsupported", uncast)
    later = "CREATE FUNCTION f(a missing, b later) RETURNS int LANGUAGE sql AS 'SELECT 1'"
    row = check(later, present)
    require(native(db, later) == "42704", later)
    if args.baseline:
        require(row["status"] == "unsupported", row)
    else:
        slot = inspect(row)
        require((slot["site"], slot["position"], slot["name"]) == ("argument", 2, "later"), slot)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "inventory.json"
        replay(args, path, db)
        controls(args, path, db)


if __name__ == "__main__":
    main()

