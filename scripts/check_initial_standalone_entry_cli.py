#!/usr/bin/env python3
"""Check first use separately from creation. Never invoke recursive declarations."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_initial_pl_entry_flow_cli import CASES, CONTROLS, command, status
from check_initial_isolation_session_cli import EXCLUDED, locks

ENTRIES = [(rule, reason, creation, body or "00000", sql)
           for rule, reason, creation, body, sql in CASES
           if rule in {"alias-shadow", "field-into", "enum-output", "missing-array", "foreach",
                       "integer-range", "if-guard", "while-guard", "nested-lookup"}]
ENTRIES += [(rule, "function_signature", "00000", state, sql) for (rule, state), sql in zip(
    [("recursive-call", "54001"), ("lock-input", "42883"), ("missing-public-lock", "42883")],
    EXCLUDED, strict=True)]
PAIRS = "e5147cd482fda6d94e9a1d81f4e7707964ace375d812ef16a316af2cd4be1380"


def native(db, text, case):
    rule, _, creation, state, _ = case
    with db.transaction(force_rollback=True):
        command(db, "SET LOCAL statement_timeout='1500ms'")
        command(db, """SELECT current_schemas(true)='{pg_catalog,public}'::name[]
                 AND current_setting('check_function_bodies')='on'
                 AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
                 AND NOT EXISTS(SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)""", rows=[(True,)])
        command(db, text, creation)
        if rule == "alias-shadow":
            command(db, "SELECT to_regprocedure('public.deferred(integer)') IS NULL", rows=[(True,)])
            return dict(creation=creation, invoked=False, invocationSqlstate=None)
        if rule == "recursive-call":
            # Resolve the recursive reference by catalog identity only.
            command(db, """SELECT to_regprocedure('self_call()') = oid AND prorettype=2278 AND pronargs=0
                          FROM pg_proc WHERE pronamespace='public'::regnamespace AND proname='self_call'""",
                    rows=[(True,)])
            return dict(creation=creation, invoked=False, invocationSqlstate=None, selfBound=True)
        if rule == "missing-array":
            command(db, "SELECT to_regprocedure('public.f()') IS NULL", rows=[(True,)])
            command(db, 'CREATE DOMAIN public."void" AS integer')
            command(db, "SET LOCAL search_path = public, pg_catalog")
            command(db, text)
            command(db, """SELECT prorettype=typarray AND typbasetype=23 FROM pg_proc, pg_type
                         WHERE pg_proc.oid='public.f()'::regprocedure AND pg_type.oid='public.void'::regtype""",
                    rows=[(True,)])
            command(db, "SELECT public.f()", state, rows=[(None,)])
            return dict(creation=creation, invoked=False, invocationSqlstate=None,
                        separateDomain=dict(creation="00000", invocationSqlstate=state, value=None))
        if rule == "field-into":
            command(db, "CREATE TABLE public.probe(idx integer, result integer)")
            command(db, "CREATE TRIGGER entry BEFORE INSERT ON public.probe FOR EACH ROW "
                        "EXECUTE FUNCTION public.field_tg()")
            command(db, "INSERT INTO public.probe VALUES (1,2)", state, message='"logs"')
        elif rule == "enum-output":
            command(db, "CREATE TYPE public.colour AS ENUM ('red','blue')")
            command(db, "SELECT public.label('blue'::public.colour)", state, rows=[("blue",)])
        elif rule == "nested-lookup":
            command(db, "SELECT public.caller(3)", state, message="dest(integer)")
        elif rule == "foreach":
            command(db, "SELECT public.f(ARRAY[]::int[])", state)
        elif rule in {"integer-range", "if-guard", "while-guard"}:
            command(db, "SELECT public.f(0)", state)
        else:
            require(rule in {"lock-input", "missing-public-lock"} and not locks(db), rule)
            command(db, """SELECT oid::int, proargtypes::oid[]::int[] FROM pg_proc
                         WHERE proname='pg_advisory_lock_shared' AND pronargs=1""", rows=[(2881, [20])])
            command(db, "SELECT public.bad_lock('probe'::text)" if rule == "lock-input"
                    else "SELECT public.bad_lock(91::bigint)", state, message="pg_advisory_lock_shared")
            require(not locks(db), "unexpected advisory lock")
        return dict(creation=creation, invoked=True, invocationSqlstate=state)


def facts(body, case, compact):
    rule, reason, _, _, sql = case
    if compact or sql in EXCLUDED:
        entry = body["standaloneEntry"]
        require(body["priorDiagnostic"]["code"] == reason and "isolationSession" not in body, body)
    else:
        require("standaloneEntry" not in body, ("changed prior decision", body))
        entry = body["signatureEntry"] if rule == "missing-array" else body["entryFlow"]
    if rule == "missing-array":
        require(entry["rule"] == "return-null" and entry["installation"] == "supplied-domain"
                and entry["domain"] == "void" and entry["values"] == [None]
                and (not compact or entry["stage"] == "separate-installation"), entry)
    else:
        require(entry["rule"] == rule and entry["condition"] in body["externalConditions"]
                and entry["stage"] == ("compilation" if rule == "alias-shadow" else "first-use")
                and all(entry[k] == v for k, v in CONTROLS.get(rule, {}).items()), entry)
        if compact or sql in EXCLUDED:
            require(entry["installed"] == (rule != "alias-shadow"), entry)
        if rule == "recursive-call":
            require(entry["conditionalSqlstate"] == "54001" and entry["normalReturn"] is False
                    and entry["self"] == "self_call", entry)
        if rule in {"lock-input", "missing-public-lock"}:
            require(entry["lockReached"] is False and entry["callee"] == "pg_advisory_lock_shared"
                    and entry["inputOids"] == ([25] if rule == "lock-input" else [20]), entry)
    return entry


def check_form(binary, text, doc, path, case):
    _, _, creation, state, _ = case
    script = dict(doc["static"])
    body = script.pop("bodyAssurance")
    expected = facts(body, case, path is not None)
    for tier in ("contract", "checked"):
        reply = assurance(binary, text, tier, path)
        registered = reply.pop("creationAssurance")
        if tier == "contract":
            require(registered == script and body == reply, (text, doc, reply))
        status(registered, creation, tier == "checked")
        status(reply, state, tier == "checked")
        require(registered["stage"] == "plpgsql-creation" and reply["stage"] == "plpgsql-body"
                and facts(reply, case, path is not None) == expected
                and reply["externalConditions"] == body["externalConditions"], (text, reply))
    return expected


def check(args, tmp):
    path = tmp / "empty.json"
    texts = [c[-1] for c in ENTRIES]
    source = typed(args.binary, path, texts, None)
    printed = [doc["canonical"] for doc in source]
    pairs = list(zip(texts, printed, strict=True))
    require(len(pairs) == 12 and fingerprint(pairs) == PAIRS, "unreviewed declarations")
    canonical = typed(args.binary, path, printed, None)
    empty = typed(args.binary, path, texts, {"tables": []})
    empty_out = typed(args.binary, path, printed, {"tables": []})
    records = []
    with local_cluster(args.local_bin) as db:
        for i, (case, pair) in enumerate(zip(ENTRIES, pairs, strict=True)):
            rule, reason, _, state, _ = case
            sql, out = pair
            require(all(doc["ast"] == source[i]["ast"] and doc["canonical"] == out
                        for doc in (canonical[i], empty[i], empty_out[i])), sql)
            fresh = check_form(args.binary, sql, source[i], None, case)
            compact = check_form(args.binary, sql, empty[i], path, case)
            require(fresh == check_form(args.binary, out, canonical[i], None, case) and
                    compact == check_form(args.binary, out, empty_out[i], path, case), rule)
            observed = native(db, sql, case)
            require(observed == native(db, out, case), rule)
            records.append(dict(rule=rule, sqlSha256=sha(sql), canonicalSha256=sha(out),
                                priorDiagnostic=reason, conditionalSqlstate=state,
                                fresh=fresh, compact=compact, native=observed))
    richer = typed(args.binary, path, texts, {"tables": [], "rawModeVariables": ["custom"]})
    for doc in richer:
        require("standaloneEntry" not in doc["static"].get("bodyAssurance", {}), doc)
    return records


def main():
    args = arguments()
    files = [Path(__file__), args.binary, args.local_bin / "postgres"]
    hashes = [digest(f) for f in files]
    with TemporaryDirectory() as tmp:
        records = check(args, Path(tmp))
    require([digest(f) for f in files] == hashes, "changed input")
    result = dict(serverVersion=160015, pairsSha256=PAIRS, driverSha256=hashes[0],
                  binarySha256=hashes[1], postgresSha256=hashes[2], records=records)
    if args.report_json:
        require(args.report_json.resolve() not in {f.resolve() for f in files}, "report overwrites input")
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Verified 12 PL/pgSQL pairs in both profiles, 9 first calls, 1 domain installation, "
          "1 compilation failure and 1 recursive declaration checked without invocation.")


if __name__ == "__main__":
    main()
