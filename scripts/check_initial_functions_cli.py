#!/usr/bin/env python3
"""Audit PostgreSQL 16.15 function signatures and statically described calls."""
import argparse
import collections
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_initial_expressions_cli import typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

MODULE = ROOT / "SQLean/InitialCatalog/FunctionInventory.lean"
PROFILE = "sqlean-pg16-stock-functions-v0.1"
# Concrete scalar result and argument OIDs represented by the Lean judgment.
TYPES = {
    16: "bool", 17: "bytea", 18: "catalogAtom .internalChar", 19: "name",
    20: "int64", 21: "smallInt", 23: "int32", 25: "text", 26: "catalogAtom .oid",
    27: "catalogAtom .tid", 28: "catalogAtom .xid", 114: "json", 142: "catalogAtom .xml",
    600: "catalogAtom .point", 601: "catalogAtom .lseg", 602: "catalogAtom .path",
    603: "catalogAtom .box", 604: "catalogAtom .polygon", 628: "catalogAtom .line",
    700: "real", 701: "doublePrecision", 718: "catalogAtom .circle", 869: "catalogAtom .inet",
    1005: "array .smallInt", 1007: "array .int32", 1009: "array .text", 1016: "array .int64",
    1021: "array .real", 1022: "array .doublePrecision", 1028: "array (.catalogAtom .oid)",
    1042: "char []", 1043: "varchar []", 1082: "date", 1083: "time []", 1114: "timestamp []",
    1184: "timestampTZ []", 1186: "interval []", 1266: "timeTZ []", 1560: "bit []",
    1562: "varbit []", 1700: "numeric []", 2205: "catalogAtom .regclass",
    2206: "catalogAtom .regtype", 2249: "catalogAtom .anonymousRecord",
    2278: "catalogAtom .voidResult", 2950: "uuid", 3220: "catalogAtom .pgLsn",
    3614: "catalogAtom .tsvector", 3615: "catalogAtom .tsquery", 3734: "catalogAtom .regconfig",
    3769: "catalogAtom .regdictionary", 3802: "jsonb", 3904: "catalogAtom .int4range",
    3906: "catalogAtom .numrange", 3908: "catalogAtom .tsrange", 3910: "catalogAtom .tstzrange",
    3912: "catalogAtom .daterange", 3926: "catalogAtom .int8range", 4072: "catalogAtom .jsonpath",
    5069: "catalogAtom .xid8",
}


def signatures(conn):
    require(conn.info.server_version == 160015 and conn.execute("SHOW transaction_read_only").fetchone() == ("on",),
            "read-only PostgreSQL 16.15 inventory required")
    rows = conn.execute("""
        SELECT p.proname, p.oid, p.proargtypes::text, p.pronargdefaults, p.provariadic,
               p.prorettype, p.proretset, p.prokind, p.proargnames, p.proallargtypes, p.proargmodes,
               EXISTS (SELECT FROM pg_type t WHERE t.typnamespace=p.pronamespace AND t.typname=p.proname)
          FROM pg_proc p WHERE p.pronamespace='pg_catalog'::regnamespace
         ORDER BY p.proname COLLATE "C", p.oid
    """).fetchall()
    # Count every candidate before filtering on kinds and representable types.
    # This includes candidates which could hide an otherwise usable signature.
    competitors = collections.Counter()
    for name, _, argtypes, defaults, variadic, *_ in rows:
        n = len(argtypes.split())
        for arity in range(n - defaults, 101 if variadic else n + 1):
            competitors[name, arity] += 1
    for name, oid, argtypes, defaults, variadic, result, many, kind, names, alltypes, modes, cast in rows:
        args = list(map(int, argtypes.split()))
        n = len(args)
        if kind != "f" or cast or variadic not in (0, 25) or result not in TYPES:
            continue
        if not all(t in TYPES and t not in (2249, 2278) for t in args):
            continue
        if any(competitors[name, i] != 1 for i in range(n - defaults, 101 if variadic else n + 1)):
            continue
        out = [(col, t) for col, t, mode in zip(names or [], alltypes or [], modes or [])
               if mode in ("o", "b", "t")]
        if not all(col and t in TYPES for col, t in out) or (result == 2249 and not out):
            continue
        require(all(re.fullmatch(r"[A-Za-z_0-9]+", s) for s in [name, *(v[0] for v in out)]), name)
        require(not variadic or args[-1] == 1009, name)
        yield name, oid, args, defaults, bool(variadic), result, many, out


def render(rows):
    """Emit typed constants only. The executable never contacts PostgreSQL."""
    lines = [
        "import SQLean.SelectContract.Profile", "",
        "/-! PostgreSQL 16.15 pg_proc signatures with unique positional arity.",
        "Generated and rechecked by scripts/check_initial_functions_cli.py.",
        "Input, result and OUT column numbers reference pg_type. -/",
        "namespace SQLean.InitialCatalog.FunctionInventory", "open SelectContract", "",
        "structure Signature where", "  name : String", "  oid : Nat", "  inputs : List Nat",
        "  defaults : Nat", "  variadicText : Bool", "  result : Nat", "  returnsSet : Bool",
        "  outputs : List (String × Nat)", "  deriving Inhabited, BEq, Repr", "",
        "def scalar : Nat → Option ScalarType"]
    lines.extend(f"  | {oid} => some (.{t})" for oid, t in sorted(TYPES.items()))
    lines.extend(["  | _ => none", ""])
    groups = []
    for i in range(0, len(rows), 32):
        group = f"part{i // 32}"
        groups.append(group)
        lines.append(f"private def {group} : List Signature :=")
        data = []
        for name, oid, types, defaults, variadic, result, many, fields in rows[i:i + 32]:
            outs = ", ".join(f'("{n}", {t})' for n, t in fields)
            data.append(f'⟨"{name}", {oid}, {types}, {defaults}, {json.dumps(variadic)}, '
                        f'{result}, {json.dumps(many)}, [{outs}]⟩')
        lines.extend(["  [" + ",\n   ".join(data) + "]", ""])
    lines.append("def signatures : List Signature :=")
    lines.append("  [" + ",\n   ".join(", ".join(groups[i:i + 8]) for i in range(0, len(groups), 8)) + "].flatten")
    lines.extend(["", "end SQLean.InitialCatalog.FunctionInventory", ""])
    return "\n".join(lines)


def batch(binary, sql):
    """Bound the script size and keep one static result per individual SELECT."""
    for i in range(0, len(sql), 16):
        chunk = sql[i:i + 16]
        data = subprocess.check_output([binary, "--postgres-typed"], text=True,
                                       input="\n".join(chunk), timeout=60)
        doc = json.loads(data)
        require(doc["status"] == "typed" and len(doc["statements"]) == len(chunk), chunk)
        yield from doc["statements"]


def inventory(conn, binary):
    rows = list(signatures(conn))
    require(MODULE.read_text() == render(rows), "stock signature inventory changed")
    calls = []
    for name, oid, args, defaults, variadic, result, many, out in rows:
        for n in sorted({len(args), len(args) - defaults}):
            inputs = ", ".join(["NULL"] * n)
            calls.append((f'SELECT pg_catalog."{name}"({inputs}) AS v;', oid, many, result))
    source = [q for q, *_ in calls]
    parsed = list(batch(binary, source))
    canonical = [s["canonical"] for s in parsed]
    cache = {}
    counts = collections.Counter()
    for (sql, oid, many, result), item, rendered in zip(calls, parsed, batch(binary, canonical), strict=True):
        static = item["static"]
        require(rendered["canonical"] == item["canonical"] and static == rendered["static"], (sql, item["canonical"]))
        for text in (sql, item["canonical"]):
            db = observe(conn, text, cache)
            require(db["status"] == "described" and db["parameters"] == [] and len(db["columns"]) == 1,
                    (text, db))
            require(static["status"] == "valid" and len(static["outputColumns"]) == 1, (text, static))
            col = static["outputColumns"][0]
            # format_type(1560, -1) quotes unmodified bit, distinct from bit(1).
            displayed = db["columns"][0][1]
            conn.pgconn.prepare(b"", text.encode())
            typ = conn.pgconn.describe_prepared(b"")
            require(typ.ftype(0) == result and typ.fmod(0) == -1, (text, result, typ.ftype(0), typ.fmod(0)))
            unmodified_bit = result == 1560 and displayed == '"bit"' and col["type"] == "bit"
            require(col["name"] == db["columns"][0][0] == "v" and (unmodified_bit or same_type(col["type"], displayed)),
                    (text, col, db))
            if static["profile"] == PROFILE:
                require(static["procedureOid"] == oid and static["returnsSet"] is many, (text, static))
        counts[static["profile"]] += 1
    return len(rows), len(calls), counts


COLLATION = "sqlean-pg16-initial-collations-v0.1"
POSITIVE = [
    "SELECT pg_current_wal_lsn() AS pos",
    "SELECT pg_stat_force_next_flush()",
    "SELECT pg_drop_replication_slot('testslot')",
    "SELECT pg_replication_origin_advance('r', '7/ABCD')",
    "SELECT pg_xact_commit_timestamp('0'::xid)",
    "SELECT pg_xact_status('18446744073709551615'::xid8)",
    "SELECT * FROM pg_xact_commit_timestamp_origin('17'::xid)",
    "SELECT * FROM pg_create_physical_replication_slot('slot')",
    "SELECT a, b FROM pg_xact_commit_timestamp_origin(NULL) AS t(a,b)",
]
# These signatures are independently available with explicit user relations.
SCHEMA_INDEPENDENT = [
    "SELECT pg_catalog.pg_current_xact_id()",
    "SELECT * FROM pg_logical_slot_get_changes('slot', NULL, NULL, 'opt', 'val')",
    "SELECT r.lsn, r.data, r.ordinality FROM pg_logical_slot_get_changes('s',NULL,NULL) WITH ORDINALITY AS r",
    "SELECT data FROM pg_logical_slot_peek_binary_changes('s', '0/0', 2)",
    "SELECT json_extract_path_text('{}','k','x')",
]
COLLATED = [
    ("SELECT 'a' COLLATE \"en-x-icu\" > 'A' COLLATE \"en-x-icu\"", "00000"),
    ("SELECT 'a' ILIKE 'A' COLLATE pg_catalog.\"tr-x-icu\"", "00000"),
    ("SELECT 'abc' COLLATE \"en_US\" ~* 'xyz'", "00000"),
    ("SELECT 'a' COLLATE missing_collation", "42704"),
    ("SELECT array_to_tsvector('invalid' COLLATE absent)", "42704"),
    ("SELECT 'a' COLLATE \"en-x-icu\" > 'b', 'c' = 'C' COLLATE not_installed", "42704"),
    ("SELECT string_to_array('abc' COLLATE missing_collation, ',')", "42704"),
]
REJECTIONS = [
    ("SELECT array_to_tsvector('invalid' COLLATE \"C\")", "22P02"),
    ("SELECT pg_catalog.ts_rank('yes' COLLATE \"C\",NULL,NULL,NULL)", "22P02"),
]
BOUNDARIES = [
    ("SELECT pg_catalog.amvalidate('08')", "22P02"),
    ("SELECT pg_catalog.mxid_age('09'::xid)", "22P02"),
    ("SELECT * FROM pg_catalog.pg_xact_status('0123456789'::xid8)", "22P02"),
    ("SELECT pg_replication_origin_advance('r','XY/1')", "22P02"),
    ("SELECT pg_replication_origin_advance('r','1/123456789')", "22P02"),
    ("SELECT pg_replication_origin_progress(1, false)", "42883"),
    ("SELECT pg_current_wal_lsn(1)", "42883"),
    ("SELECT * FROM pg_xact_commit_timestamp_origin(NULL) t(a,b,c)", "42P10"),
    ("SELECT y FROM pg_xact_commit_timestamp_origin(NULL) t", "42703"),
    ("SELECT pg_catalog.pg_current_xact_id() WHERE 1", "42804"),
    ("SELECT 'a' COLLATE \"en-x-icu\" = 'b' COLLATE \"sv-x-icu\", 'c' COLLATE absent", "42704"),
    ("SELECT 'a' COLLATE \"en-x-icu\" = 'b' COLLATE \"sv-x-icu\"", "42P21"),
]


def controls(conn, binary, path):
    path.write_text('{"tables":[]}')
    cache = {}
    for sql, state in [(q, "00000") for q in POSITIVE + SCHEMA_INDEPENDENT] + COLLATED + REJECTIONS + BOUNDARIES:
        first, canonical = typed(binary, sql)
        second, again = typed(binary, canonical)
        require(first == second and canonical == again, (sql, first, second))
        for text in (sql, canonical):
            db = observe(conn, text, cache)
            if state == "00000":
                cols = first.get("outputColumns", [])
                require(first["status"] == "valid" and db["status"] == "described" and
                        len(cols) == len(db["columns"]) and all(
                            col["name"] == n and same_type(col["type"], t)
                            for col, (n, t) in zip(cols, db["columns"])), (text, first, db))
            else:
                require(db == {"status": "prepare_error", "sqlstate": state}, (text, db))
                require(first["status"] != "valid", (text, first))
        if (sql, state) in BOUNDARIES:
            continue
        if state != "00000":
            require(first["status"] == "invalid" and first["diagnostic"]["code"] == "postgresql." + state, first)
        if sql in SCHEMA_INDEPENDENT:
            require(first["profile"] == "sqlean-basic-select-v0.37" and
                    first["evidence"] == "declarative-derivation", (sql, first))
            require(typed(binary, sql, path)[0] == first, (sql, "snapshot-dependent signature"))
        elif (sql, state) not in REJECTIONS:
            expected = PROFILE if sql in POSITIVE else COLLATION
            require(first["profile"] == expected and first["externalConditions"], (sql, first))
            require(typed(binary, sql, path)[0]["profile"] != expected, "explicit snapshot ignored")
        for tier, status in (("contract", first["status"]),
                             ("checked", "checked" if first["status"] == "valid" else "rejected")):
            result = subprocess.run([binary, "--assurance", tier], input=sql, text=True,
                                    capture_output=True, timeout=30)
            doc = json.loads(result.stdout)
            require(result.returncode == EXIT_CODES[status] and doc["status"] == status and
                    doc["profile"] == first["profile"] and
                    doc.get("diagnostic", {}).get("code") == first.get("diagnostic", {}).get("code"), (sql, tier, doc))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-functions-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                             autocommit=True, options="-c default_transaction_read_only=on") as conn:
            controls(conn, args.binary, Path(tmp) / "explicit.json")
            rows, total, counts = inventory(conn, args.binary)
    print(f"PASS: {rows} pg_proc signatures, {total} paired null calls ({counts[PROFILE]} stock profile), "
          f"{len(POSITIVE)+len(COLLATED)+len(REJECTIONS)} paired controls, {len(BOUNDARIES)} boundaries")


if __name__ == "__main__":
    main()
