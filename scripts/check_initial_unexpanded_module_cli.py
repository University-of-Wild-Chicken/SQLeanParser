#!/usr/bin/env python3
"""Replay unexpanded C declarations without installing an extension or loading a module."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_application_contracts import observe as describe
from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import initial, local_cluster
from check_initial_definitions_cli import typed as explicit
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require

FIXTURE = ROOT / "fixtures/factor_sources/sources/rum/rum_init.sql"
SOURCE = "35c451f669d72412129605d23f8877a84955d2a843fa6f6db3122f05be340c87"
PAIRS = "02a775487fba05f1912cfb508cd78cd46aed0d6b4ac89f80bd7209d40ab0ff85"
PLACEHOLDER = "MODULE_PATHNAME"


def sources():
    raw = FIXTURE.read_bytes()
    require(digest(raw) == SOURCE, "changed extension fixture")
    # This reviewed file contains no embedded semicolons in its C headers.
    declarations = re.findall(r"^CREATE (?:OR REPLACE )?FUNCTION\b[^;]*;", raw.decode(), re.M | re.I)
    selected = [q[:-1].strip() for q in declarations if "'MODULE_PATHNAME'" in q
                and re.search(r"\bLANGUAGE C\b", q, re.I)]
    require(len(declarations) == 154 and len(selected) == len(set(selected)) == 150, "wrong C population")
    return selected


def parser(binary, sql):
    source = typed(binary, sql)
    rendered = source["canonical"]
    again = typed(binary, rendered)
    require(source["ast"] == again["ast"] and again["canonical"] == rendered, ("unstable AST", sql))
    return rendered


def absent(db):
    # dfmgr.c searches the unadorned and suffixed name under $libdir,
    # then stat()s the original name in the backend working directory.
    # A missing file stops internal_load_library before dlopen.
    require(db.execute("SHOW dynamic_library_path").fetchone() == ("$libdir",), "nonstock search path")
    data = Path(db.execute("SHOW data_directory").fetchone()[0])
    lib = Path(db.execute("SELECT setting FROM pg_config WHERE name='PKGLIBDIR'").fetchone()[0])
    for directory in (data, lib):
        require(directory.is_absolute() and directory.is_dir(), "unknown loader directory")
        for name in (PLACEHOLDER, PLACEHOLDER + ".so"):
            require(not os.path.lexists(directory / name), ("refusing an installed module", directory, name))


def native(db, sql, enabled):
    import psycopg
    with db.transaction(force_rollback=True):
        if not enabled:
            db.execute("SET LOCAL check_function_bodies = off")
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on" if enabled else "off",),
                "validator setting changed")
        try:
            db.execute(sql, prepare=False)
        except psycopg.Error as exc:
            return exc.sqlstate, exc.diag.source_function, exc.diag.message_primary
        raise AssertionError(("registered an unresolved C declaration", sql))


def signature(db, statement):
    # Independent of the parser's AST. Read every TYPE spelling from the
    # pinned, simple headers and ask PG for its actual pg_type OID.
    m = re.fullmatch(r"CREATE (?:OR REPLACE )?FUNCTION (\w+)\s*\((.*?)\) "
                     r"(?:RETURNS (SETOF )?(\w+) )?AS 'MODULE_PATHNAME'(?:,\s*'(\w+)')? LANGUAGE C[ A-Z]*",
                     " ".join(statement.split()), re.I)
    require(m is not None, ("unreviewed declaration shape", statement))
    fn, args, many, output, symbol = m.groups()
    require(not db.execute("SELECT EXISTS(SELECT FROM pg_proc WHERE proname=%s)", (fn,)).fetchone()[0],
            ("unexpected stock name", fn))
    result = {"file": PLACEHOLDER, "routine": fn}
    types, inputs = [], []
    for i, arg in enumerate(args.split(","), 1):
        name = arg.split()[-1]
        oid = db.execute("SELECT to_regtype(%s)::oid", (name,)).fetchone()[0]
        if oid is None:
            require(i == 2 and name == "rum_distance_query", ("missing argument", statement, name))
            return dict(result, stage="parameter-type", position=i, type=name)
        types.append(oid)
        if arg.split()[0].lower() != "out":
            inputs.append(oid)
    if output is None:
        require(len(types) - len(inputs) > 1, ("missing OUT layout", fn))
        output = "record"
    oid = db.execute("SELECT to_regtype(%s)::oid", (output,)).fetchone()[0]
    require(oid is not None or output == "rum_distance_query", ("missing result", statement))
    # The general C signature checker now handles index_am_handler results.
    # Only anyarray inputs still need the extra unexpanded-module rule here.
    return dict(result, stage="c-validator", symbol=symbol or fn, allTypes=types, inputs=inputs,
                result=oid, shell=output if oid is None else None, returnsSet=bool(many),
                extraPseudo=2277 in inputs)


def replay(binary_dir, pairs):
    require([a for a, _ in pairs] == sources() and fingerprint(pairs) == PAIRS, "unreviewed C declaration")
    results = []
    with local_cluster(binary_dir) as db:
        initial(db)
        absent(db)
        require(db.execute("SELECT oid, lanpltrusted, lanvalidator::oid FROM pg_language WHERE lanname='c'")
                .fetchall() == [(13, False, 2247)], "C validator changed")
        require(db.execute("""SELECT oid, typname, typtype FROM pg_type
            WHERE typnamespace='pg_catalog'::regnamespace AND oid IN (325,2277,2281) ORDER BY oid""").fetchall()
            == [(325, "index_am_handler", "p"), (2277, "anyarray", "p"), (2281, "internal", "p")],
            "pseudo-type OIDs changed")
        for pair in pairs:
            expected = signature(db, pair[0])
            both = []
            for sql in pair:
                require(describe(db, sql, {}) == {"status": "described", "columns": [], "parameters": []},
                        ("native parse", sql))
                both.extend(native(db, sql, enabled) for enabled in (True, False))
            require(len(set(both)) == 1, ("rendering or validator-setting mismatch", pair, both))
            code, source, message = both[0]
            require((code, source) == (("42704", "interpret_function_parameter_list")
                    if expected["stage"] == "parameter-type" else ("58P01", "internal_load_library")),
                    ("wrong failure precedence", pair, both))
            results.append({"sqlstate": code, "source": source, "message": message, "lookup": expected})
        absent(db)
        initial(db)
        require(db.execute("SELECT NOT EXISTS(SELECT FROM pg_type WHERE typnamespace='public'::regnamespace) "
                           "AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)")
                .fetchone() == (True,), "unexpected shell or procedure")
    require(digest(encoded([(r["sqlstate"], r["source"], r["message"]) for r in results]))
            == "0b24a3ee5c428c4911afa2721b1360df7c8fd433e76b23799f891c3a69175f77",
            "changed native errors")
    return results


def verify(item, native_result, expected):
    require(item["status"] == expected and item["stage"] == "language-creation"
            and item["profile"] == "sqlean-pg16-language-routines-v0.1"
            and item["diagnostic"] == {"code": "postgresql." + native_result["sqlstate"],
                                       "message": native_result["message"]}
            and item["moduleLookup"] == native_result["lookup"]
            and item["refutation"] == "initial-unexpanded-module" and item["evidence"] == "none"
            and "outputCatalog" not in item
            and any("MODULE_PATHNAME" in s and "dynamic_library_path" in s for s in item["externalConditions"]),
            ("incorrect declaration verdict", item, native_result))


def check(binary, blank, pair, native_result):
    for text in pair:
        parsed = typed(binary, text)["static"]
        direct = assurance(binary, text, "contract")
        verify(parsed, native_result, "invalid")
        verify(direct, native_result, "invalid")
        verify(assurance(binary, text, "checked"), native_result, "rejected")
        supplied = explicit(binary, text, blank)[0]
        require(supplied["status"] == "unsupported" and "moduleLookup" not in supplied
                and supplied["diagnostic"]["code"] == "language_routine.catalog",
                ("loader facts leaked into supplied context", text, supplied))


def guard_controls(binary, pairs):
    # Parser-only mutations. No additional path is ever sent to PostgreSQL.
    first, scalar = pairs[0][0], pairs[2][0]
    renamed = first.replace("rumhandler", "standalone_handler")
    alias = typed(binary, renamed)["static"]["moduleLookup"]
    original = typed(binary, first)["static"]["moduleLookup"]
    require(alias == dict(original, routine="standalone_handler", symbol="standalone_handler"), "implicit link name")
    for text in (first.replace(PLACEHOLDER, "caller_library"),
                 first.replace("rumhandler", "other_schema.handler"),
                 scalar.replace("STRICT", "STRICT STRICT"),
                 scalar.replace("tsvector,tsquery", "tsvector,tsquery DEFAULT NULL")):
        require(text not in (first, scalar), "unchanged mutation")
        for q in (text, parser(binary, text)):
            item = typed(binary, q)["static"]
            require("moduleLookup" not in item, ("unproved module rejection", q, item))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    files = [args.binary, args.local_bin / "postgres", FIXTURE]
    digests = [digest(p.read_bytes()) for p in files]
    original = sources()
    with ThreadPoolExecutor(max_workers=3) as pool:
        pairs = list(zip(original, pool.map(lambda text: parser(args.binary, text), original), strict=True))
    receipts = replay(args.local_bin, pairs)
    counts = Counter(r["sqlstate"] for r in receipts)
    # Reconstruct the previous pin with only the handler's proof path changed.
    handler = receipts[0]["lookup"]
    require(handler["routine"] == "rumhandler" and handler["inputs"] == [2281]
            and handler["result"] == 325 and handler["extraPseudo"] is False
            and sum(r["lookup"].get("extraPseudo", False) for r in receipts) == 6,
            "changed C pseudo-type signatures")
    previous = [dict(receipts[0], lookup=dict(handler, extraPseudo=True)), *receipts[1:]]
    require(digest(encoded(previous)) == "2ccfb054b3124a64ae66df99f8c099274f9e86ddfebc9893489625bce22cb0bd",
            "changed historical type or loader observations")
    require(counts == {"58P01": 148, "42704": 2}
            and digest(encoded(receipts)) == "78abf48fa3246c2537be5fb04ee69639eef25967956ac09e522fd8f24ca292eb",
            "changed type or loader observations")
    with TemporaryDirectory() as folder, ThreadPoolExecutor(max_workers=3) as pool:
        empty = Path(folder) / "empty.json"
        empty.write_text('{"tables":[]}')
        list(pool.map(lambda pair, native_result: check(args.binary, empty, pair, native_result),
                      pairs, receipts))
    guard_controls(args.binary, pairs)
    require([digest(p.read_bytes()) for p in files] == digests, "changed replay inputs")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in files}, "refusing to overwrite inputs")
        report = {"binarySha256": digests[0], "postgresSha256": digests[1], "serverVersion": 160015,
                  "sourceSha256": SOURCE, "pairsSha256": PAIRS, "pairs": pairs, "observations": receipts}
        args.report_json.write_bytes(encoded(report) + b"\n")
    print(f"Passed {len(pairs)} unresolved C declaration pairs with both validation settings {dict(counts)}")


if __name__ == "__main__":
    main()
