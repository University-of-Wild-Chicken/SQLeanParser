#!/usr/bin/env python3
"""Check PL/pgSQL compilation, entry and handlers separately on PostgreSQL 16.15."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments, native
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

BASE = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-27-relation-commands"
SOURCE = "8542b84bfeef3c7f60d5cf0f27903b88bf9e628d9e438e7da0d7687767bed0ab"
MODES = dict(fresh=None, explicit={"tables": []}, rich={"tables": [], "rawModeVariables": ["v"]})
CASES = {16: "dynamic-view-inspection", 22: "guarded-drop-notice", 56: "validator-refusal",
         95: "nullable-domain-return", 108: "caught-temporary-call", 127: "caught-temporary-call",
         145: "array-input", 149: "first-event-notice", 155: "scalar-identity"}
# Hash the *whole* earlier creation reports, including diagnostics and assumptions.
CREATIONS = {("fresh", "source"): "d55295392c31de4e6a25ac5dd87a283cd759e854c0f90aca68adc58ed31863fc",
             ("fresh", "canonical"): "ad9cfac473c25ec358fd2b62fbc33e6cc12fad9e6d00e4cd7cbfa22d9b4208d2",
             ("explicit", "source"): "00d36f22d0f54b282628b17209413efd31325a6d62c1133b4780a1c46ef09f84",
             ("explicit", "canonical"): "00d36f22d0f54b282628b17209413efd31325a6d62c1133b4780a1c46ef09f84"}
RICH = "152f1213804f009e525a4078696814d2548dc4598bd2986b9c89c20bbf5f437b"


def reviewed(indices):
    path = BASE / "open-statements.json"
    require(digest(path) == SOURCE, "unreviewed statement inventory")
    all_rows = json.loads(path.read_bytes())["records"]
    return {i: all_rows[i] for i in indices}


def check_items(binary, path, mode, rows, form):
    docs = typed(binary, path, [r[form] for r in rows.values()], MODES[mode])
    for (i, row), doc in zip(rows.items(), docs, strict=True):
        require(fingerprint(doc["ast"]) == row["astSha256"] and sha(row["source"]) == row["statementSha256"]
                and doc["canonical"] == row["canonical"], ("typed AST or rendering drift", i, form))
    return [doc["static"] for doc in docs]


def event(db, i):
    notices = []
    listener = lambda diag: notices.append(diag.message_primary)
    db.add_notice_handler(listener)
    try:
        if i == 22:
            db.execute("CREATE TYPE ev AS ENUM ('v')")
            db.execute("CREATE TABLE other(i int)")
            db.execute("CREATE EVENT TRIGGER et ON sql_drop EXECUTE FUNCTION probe()")
            db.execute("DROP TYPE ev")
            require(notices and all(m == "kind=type" for m in notices), notices)
            require(native(db, "DROP TABLE other") == "P0001", "guard did not raise")
            return dict(objects=notices, mismatch="P0001")
        db.execute("CREATE EVENT TRIGGER et ON ddl_command_end EXECUTE FUNCTION probe()")
        db.execute("CREATE TABLE ev(i integer)")
        require(notices == ["first=CREATE TABLE kind=table type=pg_ddl_command"], notices)
        return dict(objects=notices)
    finally:
        db.remove_notice_handler(listener)


def observe(db, i, sql):
    original = native(db, sql)
    expected = {56: "42704", 95: "42704", 145: "22P02"}.get(i, "00000")
    require(original == expected, ("stock", i, original, expected))
    fact = dict(outer=original)
    if i == 145:
        return fact
    with db.transaction(force_rollback=True):
        if i in (56, 95):
            typ = "missing_typename" if i == 56 else "missing"
            db.execute(f"CREATE DOMAIN public.{typ} AS integer")
        if i == 56:
            require(native(db, sql) == "42P13", "duplicate PL/pgSQL input name")
            return dict(fact, suppliedType="42P13", body="42P13")
        db.execute(sql)
        fact["body"] = "00000"
        if i in (22, 149):
            fact.update(event(db, i))
        elif i == 16:
            def invoke(q):
                return db.execute("SELECT pg_temp.collation_boundary_analysis(%s,'pg_catalog')", (q,)).fetchone()[0]
            fact["query"] = invoke("SELECT 1 AS x")
            fact["missing"] = invoke("SELECT * FROM nowhere")
            fact["duplicate"] = invoke("SELECT 1 AS x, 2 AS x")
            require(fact["query"] == dict(prepare="00000", view="00000",
                                          columns=[dict(name="x", type="integer", collation=None)])
                    and fact["missing"]["prepare"] == "42P01" and fact["duplicate"]["view"] == "42701", fact)
            require(not db.execute("SELECT 1 FROM pg_prepared_statements WHERE name='collation_boundary'").fetchall(),
                    "prepared statement escaped cleanup")
        elif i in (108, 127):
            fn = "observe" if i == 108 else "raw_state"
            fact["caught"] = db.execute(f"SELECT pg_temp.{fn}('one'),pg_temp.{fn}(NULL)").fetchone()
            require(fact["caught"] == ("42883", "42883"), fact)
        elif i == 95:
            fact["suppliedType"] = "00000"
            require(db.execute("SELECT f() IS NULL, pg_typeof(f())::text").fetchone() == (True, "missing"), i)
        elif i == 155:
            require(db.execute("SELECT pl_shadow('ok'), pl_shadow(NULL)").fetchone() == ("ok", None), i)
    return fact


def check_result(result, tier, i, observed, mode, row):
    state = observed.get("body", observed["outer"])
    good, bad = ("valid", "invalid") if tier == "contract" else ("checked", "rejected")
    require(result["status"] == (good if state == "00000" else bad) and result["externalConditions"], (i, tier))
    if state != "00000":
        require(result["diagnostic"]["code"] == "postgresql." + state, (i, result))
    stage = "outer" if i == 145 else "body"
    require(result["priorDiagnostic"]["code"] == row["open"][mode+"."+stage], (i, stage))
    if i == 145:
        require(result["arrayInput"] == dict(argument=2, element=2, elementOid=23, procedureLookup=False), i)
        return
    entry = result["routineEntry"]
    require(entry["rule"] == CASES[i] and entry["invocationRequired"] == (i == 16), entry)
    facts = entry["facts"]
    if i == 16:
        pending = result["invocationAssurance"]
        require(pending["status"] == "unsupported" and pending["diagnostic"]["code"] == "plpgsql_dynamic_sql"
                and pending["staticContract"] == result["staticContract"], pending)
    elif i in (22, 149):
        cols = dict(facts["descriptor"])
        require(cols["object_type"] == 25 and facts["sourceOid"] == (3566 if i == 22 else 4568), facts)
        if i == 22:
            require(facts["onMismatch"] == observed["mismatch"] and facts["expected"] == "type", facts)
        else:
            require(cols["command"] == 32 and facts["exitAfter"] == 1 and facts["typeOfResultOid"] == 2206, facts)
    elif i in (56, 95):
        require(facts["validation"]["stockDiagnostic"] == "postgresql.42704" and
                (facts["validation"]["registration"] is None) == (i == 56), facts)
    elif i in (108, 127):
        require(facts["caughtSqlstate"] == facts["returnedText"] == observed["caught"][0], facts)
    else:
        require(facts["inputOid"] == facts["resultOid"] == 25 and not facts["conversion"], facts)


def run(args, path):
    rows = reviewed(CASES)
    observations = {}
    with local_cluster(args.local_bin) as db:
        require(db.execute("SELECT 'pg_ddl_command'::regtype::oid, 'regtype'::regtype::oid, "
                           "current_setting('check_function_bodies')").fetchone() == (32, 2206, "on"), "inventory")
        for i, row in rows.items():
            a, b = [observe(db, i, row[form]) for form in ("source", "canonical")]
            require(a == b, (i, a, b))
            observations[i] = a
    profiles, checks = {}, 0
    for mode, schema in MODES.items():
        for form in ("source", "canonical"):
            actual = check_items(args.binary, path, mode, rows, form)
            if mode == "rich":
                require(fingerprint(actual) == RICH, ("rich catalog drift", form))
                continue
            creations = [{k: v for k, v in r.items() if k != "bodyAssurance"}
                         for i, r in zip(rows, actual, strict=True) if i != 145]
            require(fingerprint(creations) == CREATIONS[mode, form], ("changed registration", mode, form))
            for (i, row), static in zip(rows.items(), actual, strict=True):
                primary = static.get("bodyAssurance", static)
                check_result(primary, "contract", i, observations[i], mode, row)
                for tier in ("contract", "checked"):
                    direct = assurance(args.binary, row[form], tier, path if schema else None)
                    check_result(direct, tier, i, observations[i], mode, row)
                    if i != 145:
                        require(direct["routineEntry"] == primary["routineEntry"] and "creationAssurance" in direct, i)
                    checks += 1
        profiles[mode] = dict(retained=len(rows) if mode == "rich" else 0,
                              resolved=0 if mode == "rich" else len(rows))
    require(checks == 72, checks)
    return dict(binarySha256=digest(args.binary), driverSha256=digest(Path(__file__)), serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), openStatementsSha256=SOURCE, pairs=len(rows),
                assuranceChecks=checks, observations=observations, profiles=profiles, pendingInvocations=[16],
                states=Counter(o.get("body", o["outer"]) for o in observations.values()))


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as temp:
        summary = run(args, Path(temp) / "context.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(summary["pairs"], "pairs,", summary["assuranceChecks"], "direct checks")
