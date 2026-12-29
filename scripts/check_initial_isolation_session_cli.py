#!/usr/bin/env python3
"""Check vetted first invocations of PG16.15 isolation-spec PL/pgSQL functions."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_postgresql_isolation_statements import inventory
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

SITES = {("insert-conflict-specconflict.spec", 1), ("insert-conflict-specconflict.spec", 2),
         ("multiple-cic.spec", 3), ("multiple-cic.spec", 4), ("stats.spec", 10)}
PAIRS = "9b884b34002c3f6b76963d1e155898b733deaafd688c0a81bdd2cf04286bb294"
PROBES = "40dafe2caa6036f70edf9828ed450afbdb40f86aec0bbdbc8919829e89d6a6ea"
CONTROLS = [
    "CREATE FUNCTION absent_callee() RETURNS void LANGUAGE plpgsql AS $$ BEGIN "
    "PERFORM nobody_here(); EXCEPTION WHEN undefined_object THEN END; $$",
    "CREATE FUNCTION absent_callee() RETURNS void LANGUAGE plpgsql AS $$ BEGIN "
    "PERFORM nobody_here(); EXCEPTION WHEN SQLSTATE '42883' THEN END; $$",
    "CREATE FUNCTION locked(bigint) RETURNS boolean LANGUAGE plpgsql AS $$ BEGIN "
    "PERFORM pg_catalog.pg_advisory_lock_shared($1); RETURN false; END; $$",
]
# Never invoke the recursive, mistyped or non-stock reference controls.
EXCLUDED = [
    "CREATE FUNCTION self_call() RETURNS void LANGUAGE plpgsql AS $$ BEGIN "
    "PERFORM self_call(); EXCEPTION WHEN undefined_function THEN END; $$",
    "CREATE FUNCTION bad_lock(text) RETURNS boolean LANGUAGE plpgsql AS $$ BEGIN "
    "PERFORM pg_advisory_lock_shared($1); RETURN true; END; $$",
    "CREATE FUNCTION bad_lock(bigint) RETURNS boolean LANGUAGE plpgsql AS $$ BEGIN "
    "PERFORM public.pg_advisory_lock_shared($1); RETURN true; END; $$",
]
CALLS = {
    "blurt_and_lock_123": "SELECT blurt_and_lock_123('probe'::text)",
    "blurt_and_lock_4": "SELECT blurt_and_lock_4('probe'::text)",
    "lck_shr": "SELECT lck_shr(91::bigint)",
    "unlck": "SELECT unlck()",
    "test_stat_func_ifexists": "SELECT test_stat_func_ifexists()",
    "absent_callee": "SELECT absent_callee()",
    "locked": "SELECT locked(91::bigint)",
}


def locks(db):
    return db.execute("SELECT mode, classid, objid, objsubid FROM pg_locks "
                      "WHERE locktype='advisory' AND pid=pg_backend_pid()").fetchall()


def invoke(db, text, report):
    import psycopg

    name = report["routine"]
    entry = report["entry"]
    shared = [("ShareLock", 0, 91, 1)]
    require(not locks(db), "dirty advisory lock state")
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            row, = db.execute("SELECT proargtypes::oid[]::int[], prorettype::int FROM pg_proc "
                              "WHERE pronamespace='public'::regnamespace AND proname=%s", (name,)).fetchall()
            require(row == (report["inputOids"], report["resultOid"]), (name, row, report))
            if name == "unlck":
                db.execute("SELECT pg_advisory_lock_shared(91::bigint)")
                require(locks(db) == shared, "missing setup lock")
            if entry["operation"] == "current_setting":
                require(db.execute("SELECT current_setting(%s, true)", (entry["parameter"],)).fetchone() == (None,),
                        ("unexpected placeholder", name))
            if entry["operation"] == "perform":
                require(not db.execute("SELECT oid FROM pg_proc WHERE proname=%s AND pg_function_is_visible(oid)",
                                       (entry["callee"],)).fetchall(), ("unexpected overload", name))
            try:
                with db.transaction(force_rollback=True):
                    value, = db.execute(CALLS[name]).fetchone()
                state = "00000"
            except psycopg.Error as exc:
                state, value = exc.sqlstate, None
            # A session lock survives both subtransaction and transaction rollback.
            expected = shared if name in {"lck_shr", "locked"} else []
            require(locks(db) == expected, (name, locks(db)))
        require(locks(db) == expected, (name, locks(db)))
        return state, value
    finally:
        db.execute("SELECT pg_advisory_unlock_all()")
        require(not locks(db), "session locks escaped the probe")


def validate(report, name, observed):
    state, value = observed
    require(report["routine"] == name, report)
    entry = report["entry"]
    if name.startswith("blurt_and_lock_"):
        require(state == "42704" and entry == dict(operation="current_setting", functionOid=2077,
                parameter="spec.session", site="raise-argument", sqlState=state, suffixReached=False), report)
    elif name in {"lck_shr", "locked", "unlck"}:
        expected = dict(operation="pg_advisory_unlock_all", functionOid=2892) if name == "unlck" else dict(
            operation="pg_advisory_lock_shared", functionOid=2881, keyArgument=1)
        require(state == "00000" and value is (name != "locked") and
                entry == dict(expected, scope="session", returnValue=value), report)
    else:
        callee = "test_stat_func" if name == "test_stat_func_ifexists" else "nobody_here"
        require(state in ("00000", "42883") and entry == dict(operation="perform", callee=callee,
                sqlState="42883", caught=state == "00000"), (report, state))


def compare(creation, body, report, state, checked):
    good, bad = ("checked", "rejected") if checked else ("valid", "invalid")
    require(creation["status"] == good and creation["stage"] == "plpgsql-creation", creation)
    require(body["stage"] == "plpgsql-body" and body["priorDiagnostic"]["code"] == "function_signature"
            and body["isolationSession"] == report and body["externalConditions"]
            and body["status"] == (good if state == "00000" else bad), body)
    if state != "00000":
        require(body["diagnostic"]["code"] == "postgresql." + state, body)


def check(args, tmp):
    rows = [r for r in inventory()[1] if (r["source"], r["ordinal"]) in SITES]
    texts = [r["sql"] for r in rows] + CONTROLS + EXCLUDED
    path = tmp / "compact.json"
    source = typed(args.binary, path, texts, None)
    printed = [doc["canonical"] for doc in source]
    n = len(rows)
    pairs = [(r["source"], r["ordinal"], r["sql"], out) for r, out in zip(rows, printed[:n], strict=True)]
    require(n == 5 and fingerprint(pairs) == PAIRS and
            fingerprint(list(zip(texts[n:], printed[n:], strict=True))) == PROBES, "unreviewed invocation text")
    batches = [source, typed(args.binary, path, printed, None), typed(args.binary, path, texts, {"tables": []}),
               typed(args.binary, path, printed, {"tables": []})]
    records = []
    with local_cluster(args.local_bin) as db:
        for i, (sql, out) in enumerate(zip(texts, printed, strict=True)):
            docs = [batch[i] for batch in batches]
            require(all(d["ast"] == source[i]["ast"] and d["canonical"] == out for d in docs), sql)
            name = source[i]["ast"]["routine"]["definition"]["name"]
            if sql in EXCLUDED:
                # These definitions are outside the session operations above.
                # The recursive diagnostic is conditional. Never run the call.
                rule = ("recursive-call", "lock-input", "missing-public-lock")[EXCLUDED.index(sql)]
                for d in docs:
                    body = d["static"]["bodyAssurance"]
                    require("isolationSession" not in body and body["standaloneEntry"]["rule"] == rule
                            and body["status"] == "invalid" and body["diagnostic"]["code"] ==
                            ("postgresql.54001" if rule == "recursive-call" else "postgresql.42883"), name)
                continue
            report = source[i]["static"]["bodyAssurance"]["isolationSession"]
            observed = invoke(db, sql, report)
            require(observed == invoke(db, out, report), ("changed invocation", name))
            validate(report, name, observed)
            state, _ = observed
            for doc, text, schema in zip(docs, (sql, out, sql, out), (None, None, path, path), strict=True):
                body = doc["static"]["bodyAssurance"]
                compare(doc["static"], body, report, state, False)
                for tier in ("contract", "checked"):
                    reply = assurance(args.binary, text, tier, schema)
                    compare(reply["creationAssurance"], reply, report, state, tier == "checked")
                    require(reply["externalConditions"] == body["externalConditions"], name)
            records.append(dict(source=rows[i]["source"] if i < n else "control",
                                ordinal=rows[i]["ordinal"] if i < n else i - n + 1,
                                sqlSha256=sha(sql), canonicalSha256=sha(out), sqlstate=state, report=report))
    require(Counter(r["sqlstate"] for r in records) == {"00000": 5, "42704": 2, "42883": 1}, records)
    for doc in typed(args.binary, path, texts[:n], {"tables": [], "rawModeVariables": ["custom"]}):
        require("isolationSession" not in doc["static"].get("bodyAssurance", {}), doc)
    return records


def main():
    args = arguments()
    with TemporaryDirectory() as tmp:
        records = check(args, Path(tmp))
    result = dict(serverVersion=160015, pairsSha256=PAIRS, controlsSha256=PROBES,
                  driverSha256=digest(Path(__file__)), binarySha256=digest(args.binary),
                  postgresSha256=digest(args.local_bin / "postgres"), records=records)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Verified 5 PL/pgSQL isolation invocation pairs, 3 invocation controls and 3 excluded pairs.")


if __name__ == "__main__":
    main()
