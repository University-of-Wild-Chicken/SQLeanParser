#!/usr/bin/env python3
"""Replay the six domain and array cases from the pinned argument-binding set."""
import argparse
from pathlib import Path

import check_plpgsql_delayed_compilation_cli as delayed
from plpgsql_argument_context import argument_caller
from check_assurance_cli import EXE
from check_initial_routine_options_cli import typed
from check_plpgsql_row_entry_cli import OTHER, sources
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

# Keys identify both spellings in the same reviewed 24-pair inventory.
TEXT = ("case.sql", 206)
ARRAY = ("case.sql", 226)
CAST = ("domain.sql", 728)
ASSIGN = ("domain.sql", 748)
SLICE = ("plpgsql.sql", 4058)
REPLACE = ("plpgsql.sql", 4099)
DOMAIN = {
    TEXT: ("foodomain", 25, [25], ["argument-1"]),
    ARRAY: ("arrdomain", 1007, [23, 23], ["null", "array[1,2]"]),
    CAST: ("di", 23, [23], ["null", "argument-1"]),
    ASSIGN: ("di", 23, [23], ["null", "argument-1"]),
    REPLACE: ("orderedarray", 1007, [23, 23, 23], ["null", "array[1,2]", "array[1,3]"]),
}


def check(binary, text, key):
    outer = typed(binary, text)["static"]
    judgment = outer["bodyAssurance"]
    require(("argumentEntry" in judgment) == (key in DOMAIN), ("unexpected domain coverage", key))
    body = delayed.prior_entry((delayed.PL, 4058) if key == SLICE else key, argument_caller(judgment))
    proof = body["staticContract"]
    require(outer["status"] == "invalid" and outer["diagnostic"]["code"] == "postgresql.42704"
            and body["status"] == "unsupported" and body["diagnostic"]["code"] == "routine_plpgsql_arguments"
            and proof["stage"] == "on-entry" and proof["invocation"] == "unresolved"
            and proof["conditions"] and proof["obligations"], (key, outer))
    if key == SLICE:
        require(proof["kind"] == "slice-entry" and proof["arrayElement"] == "xy_tuple"
                and proof["slice"] == 1, proof)
    else:
        require(proof["kind"] == "domain-entry" and
                (proof["domain"], proof["baseOid"], proof["inputOids"], proof["writes"]) == DOMAIN[key], proof)
    return proof


def value(db, call, expected):
    with db.transaction(force_rollback=True):
        actual, = db.execute("SELECT " + call).fetchone()
        require(actual == expected, (call, actual, expected))


def raised(db, call, code):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute("SELECT " + call)
    except psycopg.Error as e:
        require(e.sqlstate == code, (call, e.sqlstate, code))
        return
    raise AssertionError(("expected domain error", call, code))


def invoke(db, key, text):
    with db.transaction(force_rollback=True):
        if key == SLICE:
            db.execute("CREATE TYPE xy_tuple AS (x int, y int)")
            db.execute(text)
            notices = []
            def capture(diag):
                notices.append(diag.message_primary)
            db.add_notice_handler(capture)
            try:
                db.execute("SELECT foreach_test(ARRAY[[(1,2),(3,4)],[(5,6),(7,8)]]::xy_tuple[])")
                require(notices == ['{"(1,2)","(3,4)"}', '{"(5,6)","(7,8)"}'], notices)
                notices.clear()
                db.execute("SELECT foreach_test(ARRAY[(1,2),NULL,(3,4)]::xy_tuple[])")
                require(notices == ['{"(1,2)",NULL,"(3,4)"}'], notices)
                raised(db, "foreach_test(NULL::xy_tuple[])", "22004")
            finally:
                db.remove_notice_handler(capture)
            return
        name, oid, _, _ = DOMAIN[key]
        base = {23: "int", 25: "text", 1007: "int[]"}[oid]
        predicate = {23: "VALUE > 0", 25: "VALUE <> ''", 1007: "VALUE[1] < VALUE[2]"}[oid]
        db.execute(f"CREATE DOMAIN {name} AS {base} CHECK ({predicate})")
        db.execute(text)
        if key == TEXT:
            value(db, "volfoo('abc')::text", "abc")
            value(db, "volfoo(NULL)::text", None)
            raised(db, "volfoo('')", "23514")
        elif key == ARRAY:
            value(db, "make_ad(1,4)::int[]", [1, 4])
            value(db, "make_ad(NULL,4)::int[]", [None, 4])
            raised(db, "make_ad(4,1)", "23514")
        elif key == REPLACE:
            value(db, "testoa(1,2,4)::int[]", [1, 4])
            value(db, "testoa(1,NULL,3)::int[]", [1, 3])
            value(db, "testoa(1,2,NULL)::int[]", [1, None])
            raised(db, "testoa(1,0,4)", "23514")
            raised(db, "testoa(1,2,0)", "23514")
        else:
            value(db, "dom_check(2)::int", 2)
            value(db, "dom_check(NULL)::int", None)
            raised(db, "dom_check(-2)", "23514")
    # A direct cast has no local variable. A block must initialize
    # its local even when the very next assignment is non-NULL.
    with db.transaction(force_rollback=True):
        db.execute(f"CREATE DOMAIN {name} AS {base} NOT NULL")
        db.execute(text)
        if key == TEXT:
            value(db, "volfoo('ok')::text", "ok")
            raised(db, "volfoo(NULL)", "23502")
        else:
            call = {ARRAY: "make_ad(1,4)", REPLACE: "testoa(1,2,4)"}.get(key, "dom_check(2)")
            raised(db, call, "23502")


def main():
    import psycopg
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    args = p.parse_args()
    pairs = sources(args.binary)
    require(OTHER == DOMAIN.keys() | {SLICE}, "changed entry inventory")
    with connection(args) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                                                 dbname="postgres", autocommit=True) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        for key in sorted(OTHER):
            a, b = pairs[key]
            require(check(args.binary, a, key) == check(args.binary, b, key), key)
            for text in (a, b):
                invoke(db, key, text)
        for key, before, after in [(ASSIGN, "d := $1", "d := $1 + 1"),
                                   (SLICE, "slice 1", "slice 2"),
                                   (REPLACE, "res[2]", "res[1]")]:
            src = pairs[key][0]
            require(before in src, key)
            b = typed(args.binary, src.replace(before, after))["static"]["bodyAssurance"]
            b = b.get("conditionalEntry", b)
            require(b.get("staticContract", {}).get("kind") not in ("domain-entry", "slice-entry"), b)
    print("5 domain pairs and one slice pair passed, including initialization, each write and 3 exclusions")


if __name__ == "__main__":
    main()
