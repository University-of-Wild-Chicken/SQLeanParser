#!/usr/bin/env python3
"""PG16.15 signature substitution for twelve PL/pgSQL declarations.

Only the pinned source/render pairs and reviewed declarative stand-ins
run in a private stock cluster. Each CREATE and probe is rolled back.
The signature evidence is independent of later body/validator behavior.
No extension, library, fixture setup or client script is loaded.
"""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe as describe
from plpgsql_argument_context import argument_caller
from plpgsql_installed_context import installed_caller
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import initial, local_cluster
from check_initial_definitions_cli import typed as explicit
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_plpgsql_source_bodies import complete_definitions
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require

PIN = "3a80834d1d4a01e8fcfdd71e8ed33f8730b7f7cc068012f64fa918ec14a66828"
NATIVE = "547866f96083541b31543b2cd598ba5840525e654fdec48b2749da4125d908ce"
TARGETS = {
    ("test_custom_types.sql", 26): ("func_int_custom", "int_custom", "identity"),
    ("aggregates.sql", 1010): ("avg_transfn", "avg_state", "transition"),
    ("aggregates.sql", 1032): ("avg_finalfn", "avg_state", "finish"),
    ("aggregates.sql", 1043): ("sum_finalfn", "avg_state", "finish"),
    ("case.sql", 233): ("ad_eq", "arrdomain", "array"),
    ("copy2.sql", 384): ("check_con_function", "check_con_tbl", "predicate"),
    **{("domain.sql", line): ("doubledecrement", "pos_int", "domain") for line in (564, 572, 580)},
    ("enum.sql", 238): ("echo_me", "rainbow", "enum"),
    ("expressions.sql", 165): ("myintne", "myint", "negate"),
    ("plpgsql.sql", 4752): ("fx", "wslot", "diagnostic"),
}
# These surrogates provide exactly the operands needed by the controls.
# int_custom and myint use stock enum values in place of external base types.
TYPES = {
    "int_custom": "CREATE TYPE int_custom AS ENUM ('seven')",
    "avg_state": "CREATE TYPE avg_state AS (total bigint, count bigint)",
    "arrdomain": "CREATE DOMAIN arrdomain AS integer[]",
    "check_con_tbl": "CREATE TYPE check_con_tbl AS (f1 integer)",
    "pos_int": "CREATE DOMAIN pos_int AS integer NOT NULL CHECK (VALUE > 0)",
    "rainbow": "CREATE TYPE rainbow AS ENUM ('violet')",
    "myint": "CREATE TYPE myint AS ENUM ('a','b')",
    "wslot": "CREATE TYPE wslot AS (i integer)",
}
CALLS = {
    "func_int_custom": ["SELECT func_int_custom('seven')::text", "SELECT func_int_custom(NULL)::text"],
    "avg_transfn": [
        "SELECT avg_transfn(NULL, 4)::text",
        "SELECT avg_transfn(ROW(7, 2)::avg_state, 1)::text",
        "SELECT avg_transfn(ROW(7, 2)::avg_state, NULL)::text",
        "SELECT avg_transfn(ROW(9223372036854775807, 1)::avg_state, 1)::text"],
    "avg_finalfn": ["SELECT avg_finalfn(ROW(7, 2)::avg_state)", "SELECT avg_finalfn(ROW(1, 0)::avg_state)"],
    "sum_finalfn": ["SELECT sum_finalfn(ROW(7, 2)::avg_state)", "SELECT sum_finalfn(ROW(2147483648, 2)::avg_state)"],
    "ad_eq": ["SELECT ad_eq(ARRAY[NULL,2]::arrdomain, ARRAY[NULL,2]::arrdomain)",
              "SELECT ad_eq(ARRAY[1,2]::arrdomain, ARRAY[2,1]::arrdomain)"],
    "check_con_function": [
        "SELECT check_con_function(ROW(5)::check_con_tbl)", "SELECT check_con_function(ROW(NULL)::check_con_tbl)"],
    "doubledecrement": ["SELECT doubledecrement(4::pos_int)", "SELECT doubledecrement(2::pos_int)"],
    "echo_me": ["SELECT echo_me('violet')", "SELECT echo_me(NULL)"],
    "myintne": ["SELECT myintne('a', 'b')", "SELECT myintne(NULL, 'b')"],
    "fx": ["SELECT fx(1::wslot)::text"],
}
ALTERNATE = {
    "check_con_tbl": ["CREATE TYPE check_con_tbl AS (other integer)"],
    "pos_int": ["CREATE DOMAIN pos_int AS integer"],
    "myint": [TYPES["myint"], "CREATE FUNCTION myinteq(myint,myint) RETURNS bool LANGUAGE sql IMMUTABLE AS "
                             "'SELECT $1 = $2'"],
    "wslot": ["CREATE DOMAIN wslot AS integer"],
}


def sources(binary):
    _, _, definitions = complete_definitions([])
    result = {}
    for (source, _, line, sql), *_ in definitions:
        key = Path(source).name, line
        if key not in TARGETS:
            continue
        original = typed(binary, sql)
        rendered = original["canonical"]
        again = typed(binary, rendered)
        require(key not in result and original["ast"] == again["ast"] and again["canonical"] == rendered,
                ("unstable declaration", key))
        result[key] = (sql, rendered)
    require(result.keys() == TARGETS.keys() and fingerprint(list(result.items())) == PIN,
            ("changed source or rendering", fingerprint(list(result.items()))))
    return result


def registration(db, text, name):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            db.execute(text)
        except psycopg.Error as exc:
            require(exc.sqlstate == "42704" and name in exc.diag.message_primary, (name, exc.diag.message_primary))
            return exc.sqlstate
        raise AssertionError(("registered without an input type", name))


def call(db, query):
    import psycopg
    with db.transaction(force_rollback=True):
        try:
            row, = db.execute(query).fetchall()
        except psycopg.Error as exc:
            return {"sqlstate": exc.sqlstate, "source": exc.diag.source_function}
        return {"sqlstate": "00000", "value": row[0]}


def supplied(db, text, fn, name, setup):
    import psycopg
    with db.transaction(force_rollback=True):
        for sql in setup:
            db.execute(sql)
        oid, row = db.execute("SELECT oid, typtype = 'c' FROM pg_type WHERE typnamespace = 'public'::regnamespace "
                              "AND typname = %s", (name,)).fetchone()
        try:
            db.execute(text)
        except psycopg.Error as exc:
            require(name == "wslot" and row and exc.sqlstate == "42601", (fn, exc))
            return {"composite": row, "registration": exc.sqlstate, "source": exc.diag.source_function}
        (args, result, many), = db.execute("""
            SELECT proargtypes::oid[], prorettype, proretset FROM pg_proc
            WHERE pronamespace = 'public'::regnamespace AND proname = %s AND prokind='f' AND NOT proisstrict
            """, (fn,)).fetchall()
        require(args[0] == oid, (name, args))
        return {"composite": row, "registration": "00000",
                "inputs": [None if x == oid else x for x in args],
                "result": None if result == oid else result, "returnsSet": many,
                "calls": [call(db, q) for q in CALLS[fn]]}


def replay(bins, pairs):
    require(pairs.keys() == TARGETS.keys() and fingerprint(list(pairs.items())) == PIN, "unreviewed routines")
    results = {}
    with local_cluster(bins) as db:
        initial(db)
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "validator disabled")
        for key, pair in pairs.items():
            fn, name, _ = TARGETS[key]
            both = []
            for text in pair:
                require(describe(db, text, {}) == {"status": "described", "columns": [], "parameters": []},
                        ("native parse", key))
                record = {"fresh": registration(db, text, name),
                          "supplied": supplied(db, text, fn, name, [TYPES[name]])}
                if name in ALTERNATE:
                    record["alternate"] = supplied(db, text, fn, name, ALTERNATE[name])
                both.append(record)
            require(both[0] == both[1], ("different execution result", key, both))
            results[key] = both[0]
        initial(db)
    observed = digest(encoded(list(results.values())))
    require(observed == NATIVE, ("changed PG16.15 behavior", observed))
    return results


def check(key, text, fact, observed):
    fn, target, rule = TARGETS[key]
    require(fact["kind"] == "input-binding" and fact["stage"] == "signature" and fact["rule"] == rule
            and fact["evidence"] == "declarative-derivation" and fact["invocation"] == "unresolved"
            and fact["missingType"] == target and fact["routine"] == fn and fn in text.lower()
            and fact["registration"] == {"status": "invalid", "sqlstate": observed["fresh"]}
            and len(fact["conditions"]) >= 2 and len(fact["obligations"]) >= 3, (key, fact))
    example = fact["signatureExample"]
    chosen = observed["supplied"]
    require(example["composite"] is chosen["composite"] and example["oid"] == 100000, (key, example))
    if rule == "diagnostic":
        # The validator rejects the composite before publication. Only
        # the scalar control has a pg_proc row visible in the transaction.
        require(chosen["registration"] == "42601" and "42601" in fact["obligations"][1],
                ("diagnostic destination", key, fact))
        chosen = observed["alternate"]
    oid = example["oid"]
    require(chosen["registration"] == "00000" and example["returnsSet"] is chosen["returnsSet"]
            and example["inputs"] == [oid if x is None else x for x in chosen["inputs"]]
            and example["result"] == (oid if chosen["result"] is None else chosen["result"]),
            ("wrong signature substitution", key, example, observed))
    if target in ALTERNATE:
        require(observed["supplied"] != observed["alternate"], ("missing counterexample", key))


def inspect(binary, key, text, empty, observed):
    item = typed(binary, text)
    model = item["static"]
    judgment = model["bodyAssurance"]
    installed = TARGETS[key][2] != "diagnostic"
    require(("argumentEntry" in judgment) == installed, ("unexpected argument coverage", key, judgment))
    require(("installedBody" in judgment) == (not installed), key)
    body = dict(installed_caller(argument_caller(judgment)))
    fact = body.pop("staticContract", {})
    require(model["status"] == "invalid" and model["diagnostic"]["code"] == "postgresql.42704"
            and body["status"] == "unsupported" and body["diagnostic"]["code"] == "routine_signature"
            and body["independentBody"] and body["evidence"] == "none", (key, model))
    for tier in ("contract", "checked"):
        direct = assurance(binary, text, tier)
        creation = direct.pop("creationAssurance")
        if installed:
            require(encoded(direct["argumentEntry"]) == encoded(judgment["argumentEntry"]), (key, tier, direct))
            direct = argument_caller(direct)
        else:
            require(encoded(direct["installedBody"]) == encoded(judgment["installedBody"]), (key, tier, direct))
            direct = installed_caller(direct)
        require(encoded(direct.pop("staticContract")) == encoded(fact), ("changed unresolved caller", key))
        require(creation["status"] == ("invalid" if tier == "contract" else "rejected") and
                creation["diagnostic"] == model["diagnostic"] and direct["status"] == "unsupported" and
                direct["diagnostic"] == body["diagnostic"] and direct["independentBody"] == body["independentBody"]
                and "staticContract" not in direct, ("changed existing standalone verdict", key, direct))
    from check_plpgsql_signature_actions_cli import inspect_action
    other = explicit(binary, text, empty)[0]
    inspect_action(other)
    require(other["plpgsqlSignatureAction"]["stockDiagnostic"] == model["diagnostic"]["code"], (key, other))
    from plpgsql_body_context import symbolic_body
    supplied = symbolic_body(other["bodyAssurance"])
    require(supplied["status"] == "unsupported", (key, other))
    _, target, rule = TARGETS[key]
    if rule in ("array", "domain", "transition", "finish", "predicate"):
        pending = supplied["staticContract"]
        domain = rule in ("array", "domain")
        require(pending["kind"] == ("domain-input" if domain else "composite-input")
                and pending["domain" if domain else "type"] == target
                and pending["invocation"] == "unresolved" and "registration" not in pending
                and "domainInvocation" not in supplied and "compositeInvocation" not in supplied,
                ("unjustified argument binding", key, supplied))
    elif rule in ("enum", "identity", "negate"):
        pending = supplied["staticContract"]
        require(pending["kind"] == "scalar-input" and pending["type"] == target and pending["rule"] == rule
                and pending["invocation"] == "unresolved" and "registration" not in pending
                and "scalarInvocation" not in supplied, ("unexpected scalar input", key, supplied))
    else:
        pending = supplied["staticContract"]
        require(rule == "diagnostic" and pending["kind"] == "compile-binding" and pending["type"] == target
                and pending["invocation"] == "unresolved" and "registration" not in pending
                and pending["conditionalSqlstate"] == "42601" and "compileBinding" not in supplied,
                ("unexpected compilation result", key, supplied))
    check(key, text, fact, observed)
    return fact


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in files]
    pairs = sources(args.binary)
    observations = replay(args.local_bin, pairs)
    records = []
    with TemporaryDirectory() as folder:
        empty = Path(folder) / "empty.json"
        empty.write_text('{"tables":[]}')
        for key, pair in pairs.items():
            left, right = (inspect(args.binary, key, text, empty, observations[key]) for text in pair)
            require(left == right, ("changed input binding", key))
            records.append({"source": key[0], "line": key[1], "staticContract": left,
                            "observation": observations[key]})
    counts = dict(Counter(r["staticContract"]["rule"] for r in records))
    require(len(records) == 12 and [digest(p.read_bytes()) for p in files] == hashes, "changed input-binding inputs")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in files}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "pairsSha256": PIN, "nativeSha256": NATIVE, "rows": records}
        args.report_json.write_bytes(encoded(report) + b"\n")
    print(f"Passed 12 input-binding pairs, 12 supplied projections and six alternate catalogs {counts}")


if __name__ == "__main__":
    main()
