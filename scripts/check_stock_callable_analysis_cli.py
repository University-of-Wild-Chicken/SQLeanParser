#!/usr/bin/env python3
"""Check stock routine identities, registration effects and first errors in PostgreSQL 16.15."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import ROOT
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

PROFILE = "sqlean-pg16-stock-callable-analysis-v0.1"
BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-27-relation-commands/open-statements.json"
INPUTS = "5d5d5d922b4e3550457363ed1e4003b120c733c1b002f8d67ae239ab6ced63be"
# Full reports including prerequisite contracts, prior decisions and rich deferrals.
PRIOR = {
    "fresh": "cce1b9ba5454e66f4449c15bdedef71dfde783e96e0dba5631eff9af3b65bd33",
    "explicit": "b43c81143baa4aafb5f99c6732404f70c659dc71ed82ef7158a858877535dc2f",
    "rich": "a014734dbd35d88dfe3f7f5a3cba3c67327972ac8499124f6db5d86cdc76aa34",
}
PROFILES = {"fresh": None, "explicit": {"tables": []}, "rich": {"tables": [], "rawModeVariables": ["v"]}}
OBLIGATIONS = {
    "conversionDDL": ("conversion.catalog", "conversion-ddl"),
    "routineProperties": ("routine_property.state", "routine-properties"),
    "routineRemoval": ("routine_drop.catalog", "routine-drop-catalog"),
    "handlerDDL": ("handler.catalog", "handler-ddl"),
    "foreignDDL": ("foreign.catalog", "foreign-catalog"),
    "callableDefinition": ("callable_definition.coverage", "aggregate-operator-creation"),
}
ABS = [1394, 1395, 1396, 1397, 1398, 1705]
RULES = {
    "cast-overloads": ("42725", ABS), "cast-schema": ("3F000", []),
    "transform-schema": ("3F000", []), "transform-missing": ("42704", []),
    "transform-handler": ("42883", []), "transform-register": ("00000", [3721]),
    "access-method": ("00000", [331]), "method-handler": ("42883", [870, 3848, 4235]),
    "routine-properties": ("00000", [1397]), "routine-overloads": ("42725", ABS),
    "routine-pinned": ("2BP01", [3060]), "wrapper-handler": ("42883", [2316]),
    "prefix-operator": ("00000", [1251]),
}


def population():
    rows = [r for r in json.loads(BASE.read_bytes())["records"] if r["kind"] in OBLIGATIONS]
    require(len(rows) == 16 and fingerprint(rows) == INPUTS, "unreviewed callable statements")
    for row in rows:
        require(sha(row["source"]) == row["statementSha256"] and
                set(row["open"].values()) == {OBLIGATIONS[row["kind"]][0]}, row)
    return rows


def inventory(db):
    # Validate entire overload sets before comparing individual candidates. An
    # unrecorded pg_proc row can turn a unique bare name into an ambiguity.
    expected = {
        "abs": [(oid, [ty], ty) for oid, ty in zip(ABS, [700, 701, 20, 23, 21, 1700], strict=True)],
        "int2abs": [(1253, [21], 21)], "int4abs": [(1251, [23], 23)], "int8abs": [(1230, [20], 20)],
        "left": [(3060, [25, 23], 25)], "right": [(3061, [25, 23], 25)],
        "lower": [(870, [25], 25), (3848, [3831], 2283), (4235, [4537], 2283)],
        "postgresql_fdw_validator": [(2316, [1009, 26], 16)], "prsd_lextype": [(3721, [2281], 2281)],
        "int4recv": [(2406, [2281], 23)], "hashhandler": [(331, [2281], 325)],
        "ginhandler": [(333, [2281], 325)], "spghandler": [(334, [2281], 325)],
        "brinhandler": [(335, [2281], 325)], "missing": [], "x": [],
    }
    actual = db.execute("""SELECT proname, oid, proargtypes::oid[], prorettype, prokind, proretset,
        provolatile, proowner=current_user::regrole, has_function_privilege(oid, 'EXECUTE')
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname=ANY(%s) ORDER BY oid""",
                        (list(expected),)).fetchall()
    projected = [(n, *p, "f", False, "v" if n.endswith("handler") else "i", True, True)
                 for n, entries in expected.items() for p in entries]
    require(actual == sorted(projected, key=lambda x: x[1]), actual)
    require(db.execute("""SELECT oid, lanname FROM pg_language ORDER BY oid""").fetchall() ==
            [(12, "internal"), (13, "c"), (14, "sql"), (13666, "plpgsql")], "language identities")
    require(db.execute("""SELECT count(*) FROM pg_proc WHERE oid=ANY(%s) AND proisstrict AND NOT proleakproof
        AND NOT prosecdef AND proparallel='s' AND procost=1 AND prorows=0 AND prosupport::oid=0
        AND proconfig IS NULL""", (ABS,)).fetchone() == (len(ABS),), "initial abs attributes")
    return fingerprint(actual)


def attributes(db):
    strict, parallel = db.execute("SELECT proisstrict,proparallel FROM pg_proc WHERE oid=1397").fetchone()
    return dict(strict=strict, parallel={"s": "safe", "u": "unsafe", "r": "restricted"}[parallel])


def effect(db, kind, before):
    if kind == "routineProperties":
        oid, name, inputs = db.execute("SELECT oid,proname,proargtypes::oid[] FROM pg_proc WHERE oid=1397").fetchone()
        return dict(oid=oid, name=name, inputs=inputs, before=before, after=attributes(db))
    if kind == "handlerDDL":
        row, = db.execute("""SELECT amname,amtype='t',amhandler::oid FROM pg_am
            WHERE amname NOT IN ('heap','btree','hash','gin','gist','spgist','brin')""").fetchall()
        return dict(zip(("name", "table", "handler"), row, strict=True))
    if kind == "conversionDDL":
        row, = db.execute("""SELECT trftype,trflang,nullif(trffromsql::oid,0),nullif(trftosql::oid,0)
            FROM pg_transform""").fetchall()
        return dict(zip(("type", "language", "fromSql", "toSql"), row, strict=True))
    require(kind == "callableDefinition", kind)
    row, = db.execute("""SELECT oprnamespace::regnamespace::text,oprname,oprleft,oprright,oprresult,oprcode::oid
        FROM pg_operator WHERE oprnamespace='public'::regnamespace AND oprkind='l'""").fetchall()
    return dict(zip(("schema", "name", "left", "right", "result", "implementation"), row, strict=True))


def observe(db, text, kind):
    require(db.execute("SELECT pg_my_temp_schema(), current_schemas(true)").fetchone()
            == (0, ["pg_catalog", "public"]), "changed starting search path")
    with db.transaction(force_rollback=True):
        before = attributes(db) if kind == "routineProperties" else None
        try:
            db.execute(text)
        except psycopg.Error as exc:
            return dict(sqlstate=exc.sqlstate, effect=None, source=exc.diag.source_function)
        return dict(sqlstate="00000", effect=effect(db, kind, before), source=None)


def previous(report, kind, state):
    """Check a new conditional decision and return its exact prior obligation."""
    fact = report["callableAnalysis"]
    reason, family = OBLIGATIONS[kind]
    require(report["profile"] == PROFILE and report["assurance"] == "declarative" and
            report["priorDiagnostic"]["code"] == reason and fact["sqlstate"] == state and
            RULES[fact["rule"]] == (state, fact["candidates"]), report)
    conditions = " ".join(report["externalConditions"])
    require("empty public schema" in conditions and "bootstrap superuser" in conditions and
            "stock routine signatures" in conditions, report)
    if state == "00000":
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation" and
                report["catalogUnchanged"] is False and "diagnostic" not in report and fact["effect"], report)
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none" and
                report["diagnostic"]["code"] == "postgresql." + state and fact["effect"] is None and
                "catalogUnchanged" not in report, report)
    old = dict(assurance="declarative", diagnostic=report["priorDiagnostic"], evidence="none",
               profile=f"sqlean-pg16-{family}-v0.1", status="unsupported")
    if "staticContract" in report:
        old["staticContract"] = report["staticContract"]
    return old


def direct(binary, path, row, report):
    checked = dict(report, assurance="executable", status="rejected")
    if report["status"] == "valid":
        checked.update(status="checked", evidence="checker-acceptance", typePrecision="family")
    for text in (row["source"], row["canonical"]):
        for tier, expected in (("contract", report), ("checked", checked)):
            value = assurance(binary, text, tier, path)
            require(value == expected, (text, tier, value, expected))


def paired(binary, path, schema, rows):
    first = typed(binary, path, [r["source"] for r in rows], schema)
    second = typed(binary, path, [r["canonical"] for r in rows], schema)
    for row, a, b in zip(rows, first, second, strict=True):
        require(a["canonical"] == b["canonical"] == row["canonical"] and a["ast"] == b["ast"]
                and fingerprint(a["ast"]) == row["astSha256"] and a["static"] == b["static"], row)
    return first


def native(db, rows):
    records = []
    for row in rows:
        left = observe(db, row["source"], row["kind"])
        right = observe(db, row["canonical"], row["kind"])
        require(left == right, (row, left, right))
        records.append(dict(statementSha256=row["statementSha256"], **left))
    return records


def main():
    args = arguments()
    before = digest(args.binary)
    rows = population()
    decisions, profiles, rules = [], {}, set()
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "schema.json"
        stock = inventory(db)
        observations = native(db, rows)
        for mode, schema in PROFILES.items():
            items = paired(args.binary, path, schema, rows)
            prior, counts = [], Counter()
            for row, item, observed in zip(rows, items, observations, strict=True):
                state, report = observed["sqlstate"], item["static"]
                decisions.append([mode, row["statementSha256"], report])
                if mode + ".outer" not in row["open"]:
                    require("callableAnalysis" not in report, report)
                    prior.append(report)
                    continue
                analysis = report["callableAnalysis"]
                rule = analysis["rule"]
                prior.append(previous(report, row["kind"], state))
                require(analysis["effect"] == observed["effect"], (row, observed, analysis))
                direct(args.binary, path if schema else None, row, report)
                counts[state] += 1
                rules.add(rule)
            require(fingerprint(prior) == PRIOR[mode], (mode, fingerprint(prior)))
            profiles[mode] = dict(resolved=sum(counts.values()), retained=len(rows) - sum(counts.values()),
                                  states=counts)
    require(rules == RULES.keys() and digest(args.binary) == before, (rules, before))
    checks = 4 * sum(p["resolved"] for p in profiles.values())
    require(checks == 108, checks)
    report = dict(binarySha256=before, driverSha256=digest(Path(__file__)), inputsSha256=INPUTS,
                  postgresSha256=digest(args.local_bin / "postgres"), serverVersion=160015,
                  pairs=len(rows), inventorySha256=stock, assuranceChecks=checks, profiles=profiles,
                  decisionsSha256=fingerprint(decisions), native=observations)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"{len(rows)} callable pairs, {checks} direct checks, {len(rules)} rules")


if __name__ == "__main__":
    main()
