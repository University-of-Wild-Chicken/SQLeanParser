#!/usr/bin/env python3
"""Named row entry for PG16.15 PL/pgSQL functions with absent result types.

Select 24 real argument-binding deferrals. Eighteen have named row
results. Recheck those fresh CREATE failures and instantiate the six
literal row bodies against eight descriptors in a disposable cluster.
Only those six hash-pinned, zero-input functions are ever invoked.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_application_contracts import observe as describe
import check_plpgsql_delayed_compilation_cli as delayed
from plpgsql_argument_context import argument_caller
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import initial, local_cluster
from check_initial_definitions_cli import typed as explicit
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_plpgsql_source_bodies import complete_definitions
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from plpgsql_composite_context import composite_caller, same

PIN = "3503efbed1dada7190521bc15800369231fa8a9d7b6b9fe85bae867af3d96b52"
NATIVE = "b89abffb48f6dc6abf36b2f5e6385c1c95ad80f778adf7b0d62d6d31dbdf5461"
PL = "plpgsql.sql"
TARGETS = {
    ("create_view.sql", 576): ("tt14t", "scan", True, []),
    (PL, 1490): ("found_test_tbl", "scan", True, []),
    (PL, 1502): ("found_test_tbl", "scan", True, []),
    (PL, 2876): ("record_type", "stream", True, ["lim"]),
    (PL, 3054): ("tabwithcols", "scan", True, []),
    **{(PL, line): ("compostype", "row-literal", line == 3162, [])
       for line in (3086, 3098, 3110, 3119, 3128, 3162)},
    **{(PL, line): ("compostype", "scalar-mismatch", False, []) for line in (3178, 3187)},
    **{(PL, line): ("int8_tbl", "conflict", True, []) for line in (3881, 3893, 3906)},
    ("rangefuncs.sql", 185): ("rngfunc", "stream", False, [None]),
    ("rangefuncs.sql", 237): ("rngfunc_rescan_t", "stream", True, [None, None]),
}
OTHER = {("case.sql", 206), ("case.sql", 226), ("domain.sql", 728), ("domain.sql", 748),
         (PL, 4058), (PL, 4099)}
MODES = {3086: "typed-assignment", 3098: "positional", 3110: "positional",
         3119: "positional", 3128: "explicit-cast", 3162: "positional"}
LAYOUTS = [(n, s) for n in ("integer", "bigint") for s in ("varchar", "text", "varchar(7)", "varchar(3)")]


def sources(binary):
    _, _, definitions = complete_definitions([])
    result = {}
    for (source, _, line, sql), *_ in definitions:
        key = Path(source).name, line
        if key not in TARGETS and key not in OTHER:
            continue
        original = typed(binary, sql)
        rendered = original["canonical"]
        again = typed(binary, rendered)
        require(key not in result and original["ast"] == again["ast"] and again["canonical"] == rendered,
                ("unstable declaration", key))
        result[key] = (sql, rendered)
    require(result.keys() == TARGETS.keys() | OTHER and fingerprint(list(result.items())) == PIN,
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
        raise AssertionError(("registered without a result type", name))


def invoke(db, text, first, second):
    import psycopg
    require((first, second) in LAYOUTS, "unreviewed type")
    with db.transaction(force_rollback=True):
        db.execute(f"CREATE TYPE compostype AS (x {first}, y {second})")
        require(db.execute(text).statusmessage == "CREATE FUNCTION", "declaration failed")
        result = {"types": [first, second]}
        try:
            rows = db.execute("SELECT * FROM compos()").fetchall()
        except psycopg.Error as exc:
            require((exc.sqlstate, exc.diag.source_function) in {
                ("42804", "build_attrmap_by_position"), ("22001", "varchar")}, (text, exc))
            return dict(result, sqlstate=exc.sqlstate)
        # RETURN NEXT NULL projects an all-null row in the FROM invocation.
        return dict(result, sqlstate="00000", rows=[
            None if x is None and y is None else {"number": x, "label": y} for x, y in rows])


def replay(bins, pairs):
    keys = list(pairs)
    require(len(keys) == 24 and set(keys) == TARGETS.keys() | OTHER and
            fingerprint(list(pairs.items())) == PIN, "unreviewed routines")
    results = {}
    with local_cluster(bins) as db:
        initial(db)
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "validator disabled")
        for key, pair in pairs.items():
            if key not in TARGETS:
                continue
            name, rule, _, _ = TARGETS[key]
            both = []
            for text in pair:
                require(describe(db, text, {}) == {"status": "described", "columns": [], "parameters": []},
                        ("native parse", key))
                record = {"registration": registration(db, text, name)}
                if rule == "row-literal":
                    record["descriptorCases"] = [invoke(db, text, *layout) for layout in LAYOUTS]
                both.append(record)
            require(both[0] == both[1], ("different execution result", key, both))
            results[key] = both[0]
        initial(db)
    observed = digest(encoded(list(results.values())))
    require(observed == NATIVE, ("changed PG16.15 behavior", observed))
    return results


def check(key, text, fact, observed):
    if key in OTHER:
        require(fact.get("kind") != "row-entry", ("claimed row result for a scalar or polymorphic call", key))
        return
    name, rule, many, names = TARGETS[key]
    inputs = [{"name": n, "position": i, "typeOid": 23} for i, n in enumerate(names, 1)]
    require(fact["kind"] == "row-entry" and fact["stage"] == "plpgsql-invocation-context" and
            fact["rule"] == rule and fact["evidence"] == "declarative-derivation" and
            fact["inputs"] == inputs and fact["returnsSet"] is many and fact["routine"] in text and
            fact["registration"] == {"missingType": name, "sqlstate": observed["registration"]} and
            len(fact["conditions"]) >= 3 and fact["obligations"] == [
                "registered-declaration", "unique-visible-row-descriptor", "concrete-field-types",
                "body-and-call-bindings"], (key, fact))
    if rule == "row-literal":
        require(fact["coercion"] == MODES[key[1]] and
                encoded(fact["descriptorCases"]) == encoded(observed["descriptorCases"]),
                ("wrong descriptor-sensitive outcome", key, fact, observed))
    else:
        require("descriptorCases" not in fact and "coercion" not in fact, ("unjustified transfer", key))


def inspect(binary, key, text, empty, observed):
    item = typed(binary, text)
    model = item["static"]
    origin = (delayed.PL, 4058) if key == (PL, 4058) else key
    judgment = model["bodyAssurance"]
    require(("compositeReturn" in judgment) == (key in TARGETS), ("unexpected composite call", key))
    installed_domain = key in OTHER and key != (PL, 4058)
    require(("argumentEntry" in judgment) == installed_domain, ("unexpected domain coverage", key))
    body = dict(delayed.prior_entry(origin, argument_caller(composite_caller(judgment))))
    fact = body.pop("staticContract", {})
    require(model["status"] == "invalid" and model["diagnostic"]["code"] == "postgresql.42704"
            and body["status"] == "unsupported" and body["diagnostic"]["code"] == "routine_plpgsql_arguments"
            and body["independentBody"] and body["evidence"] == "none", (key, model))
    for tier in ("contract", "checked"):
        direct = assurance(binary, text, tier)
        creation = direct.pop("creationAssurance")
        if key in TARGETS or installed_domain:
            field = "argumentEntry" if installed_domain else "compositeReturn"
            require(same(direct[field], judgment[field]), ("changed invocation", key))
            direct = argument_caller(composite_caller(direct))
            require(same(direct.pop("staticContract"), fact), ("changed caller", key))
        direct = delayed.prior_entry(origin, direct, tier)
        require(creation["status"] == ("invalid" if tier == "contract" else "rejected") and
                creation["diagnostic"] == model["diagnostic"] and direct["status"] == "unsupported" and
                direct["diagnostic"] == body["diagnostic"] and direct["independentBody"] == body["independentBody"]
                and "staticContract" not in direct, ("changed existing standalone verdict", key, direct))
    from check_plpgsql_signature_actions_cli import inspect_action
    from plpgsql_body_context import symbolic_body
    other = explicit(binary, text, empty)[0]
    inspect_action(other)
    require(other["plpgsqlSignatureAction"]["stockDiagnostic"] == model["diagnostic"]["code"], (key, other))
    if key in TARGETS:
        require(same(judgment["compositeReturn"], other["bodyAssurance"]["bodyContext"]["facts"]),
                ("inconsistent composite facts", key))
    # Compare the open invocation with the original entry obligation.
    # check_plpgsql_row_invocation_cli.py replays the separate concrete call.
    other["bodyAssurance"] = symbolic_body(other["bodyAssurance"])
    require(other["bodyAssurance"]["status"] == "unsupported",
            ("unjustified result in supplied schema", key, other))
    if key == (PL, 4058):
        proof = other["bodyAssurance"]["staticContract"]
        require(proof["kind"] == "foreach-array" and proof["target"] == "xy_tuple[]" and
                proof["slice"] == 1 and proof["invocation"] == "unresolved" and
                "registration" not in proof and "foreachInvocation" not in other["bodyAssurance"],
                ("unexpected composite array binding", key, other))
    elif key in OTHER:
        pending = other["bodyAssurance"]["staticContract"]
        require(fact["kind"] == "domain-entry" and pending["kind"] == "domain-input" and
                pending["domain"] == fact["domain"] and pending["baseOid"] == fact["baseOid"] and
                pending["invocation"] == "unresolved" and "registration" not in pending and
                "domainInvocation" not in other["bodyAssurance"], ("unjustified domain binding", key, other))
    else:
        pending = other["bodyAssurance"]["staticContract"]
        require(pending["kind"] == "row-result" and pending["invocation"] == "unresolved" and
                pending["type"] == fact["registration"]["missingType"] and
                pending["returnsSet"] == fact["returnsSet"] and "registration" not in pending and
                "rowInvocation" not in other["bodyAssurance"], ("unexpected row binding", key, other))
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
            left, right = (inspect(args.binary, key, text, empty, observations.get(key)) for text in pair)
            if key in TARGETS:
                require(left == right, ("changed row binding", key))
                records.append({"source": key[0], "line": key[1], "staticContract": left,
                                "observation": observations[key]})
    counts = dict(Counter(r["staticContract"]["rule"] for r in records))
    require(len(records) == 18 and [digest(p.read_bytes()) for p in files] == hashes, "changed row-entry inputs")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in files}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "pairsSha256": PIN, "nativeSha256": NATIVE, "rows": records}
        args.report_json.write_bytes(encoded(report) + b"\n")
    print(f"Passed 18 named row context pairs, 48 descriptor pairs and six exclusions {counts}")


if __name__ == "__main__":
    main()
