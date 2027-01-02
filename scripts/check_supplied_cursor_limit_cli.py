#!/usr/bin/env python3
"""Installed SQL LIMIT binding for portals.sql:563, independent of the empty-catalog cohort."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_cursors_cli import (FUNCTION, IMPLICIT, OCCUPY, OPENING_PROFILE, check_exclusion,
                                          direct, phase_result, previous, roundtrip)
from check_regression_tables_cli import INPUT, INPUT_SHA

PORTALS = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/portals.sql"
SOURCE = "declare c cursor for select * from int8_tbl limit nochange(3);"
PROFILE = "sqlean-pg16-supplied-cursor-limit-v0.1"
SCHEMA = "ba531a2bb0896c2889333b0b03e8538a93cb006306df2158faac25de7e5161d5"
INSTALLED = "695c41acc8e5c773fe879e8f3bb1c1a1b0a620a1171e7a9f9798aab8ecd6b660"
FIXTURE_SHA = "2c2a8f1483002e89a94da1bffd20e32f9665d4cd10a22763768ca6fd2686b121"
PRIOR = "643b3ad1c01c30c13bd3ac42572f45e7c7fc9e0c942cd379dbac9abaab43b172"
CONTROLS = "063d889c9f0ef34d97e84d838a6ce69a48f9d424644385503ba772a6ebfc3417"
GENERATED_INPUTS = "51e7b7cd5bd881d839d211b01b580eabc16311393ef24c6399902a07290f9f8f"
GENERATED_REPORTS = "465ef833c40b00b686937a287babfa4f74b6ce02c0da1f6f19f334e315de9246"
NATIVE = "bcdcbf93669f4309468034b70d371c3bfdff38177788689e833dcc19122fc354"
CANONICAL = 'DECLARE "c" CURSOR FOR SELECT * FROM "int8_tbl" LIMIT "nochange"(3);'
RULES = [
    "The supplied public SQL function is installed and executable with the exact registered signature and body. "
    "Stock pg_catalog precedes public, with no shadowing or catalog changes.",
    "The opening requirements and effect apply to the literal-bound cursor after the registered STABLE function "
    "returns its single integer argument. No session is assumed.",
]
CASES = [
    (FUNCTION, SOURCE, "nochange", 3),
    (FUNCTION, OCCUPY + " LIMIT nochange(0)", "nochange", 0),
    (FUNCTION, OCCUPY + " LIMIT nochange(2147483647)", "nochange", 2147483647),
    (FUNCTION, "DECLARE c SCROLL CURSOR WITH HOLD FOR SELECT * FROM int8_tbl AS t LIMIT nochange(1)",
     "nochange", 1),
    (FUNCTION.replace("nochange", "echo_int").replace("select $1 limit 1", "SELECT $1 LIMIT 1"),
     "DECLARE c NO SCROLL CURSOR FOR SELECT * FROM int8_tbl LIMIT echo_int(2)", "echo_int", 2),
]


def env(schema, *sources):
    return dict(schema, routineRegistry=dict(searchPath=["public"], definitions=list(sources)))


def evaluate(binary, path, metadata, sql):
    path.write_text(json.dumps(metadata))
    row = dict(sql=sql)
    (decl, result), = roundtrip(binary, path, [row])
    for text in (sql, row["canonical"]):
        direct(binary, path, text, result)
    return decl, row["canonical"], result


def registered(binary, path, schema, baseline):
    reports = []
    for stored, sql, fn, n in CASES:
        decl, canonical, actual = evaluate(binary, path, env(schema, stored), sql)
        literal = sql.replace(f"{fn}({n})", str(n))
        other, child, opening = evaluate(binary, path, schema, literal)
        require(canonical != child and (sql != SOURCE or canonical == CANONICAL), canonical)
        require(decl == dict(other, query=dict(other["query"], limit=decl["query"]["limit"])), decl)
        previous(other, opening)
        require(opening["profile"] == OPENING_PROFILE and opening["staticContract"]["readOnlyAdmitted"]
                and opening["staticContract"]["portalColumns"] == [
                    dict(name=q, type="bigint", nullable=True) for q in ("q1", "q2")], opening)
        report = dict(declaration=canonical, literalChild=child, schema="public", name=fn, argumentOid=23,
                      resultOid=23, definition=stored, body=stored.split("'")[1], volatility="stable", argument=n,
                      limit=n)
        expected = dict(opening, profile=PROFILE, externalConditions=opening["externalConditions"] + RULES,
                        registeredLimit=report)
        require(actual == (IMPLICIT if baseline else expected), (sql, actual, expected))
        reports.append([canonical, child, actual])
    return reports


def controls(binary, path, schema):
    installed = env(schema, FUNCTION)
    active = dict(transaction="active", readOnly=False, cursors=[])
    retired = {}
    cases = [
        ("unspecified", schema, SOURCE),
        ("closed", env(schema), SOURCE),
        ("extra", dict(installed, extra=True), SOURCE),
        ("active", dict(installed, cursorState=active), SOURCE),
        ("idle", dict(installed, cursorState=dict(active, transaction="idle")), SOURCE),
        ("failed", dict(installed, cursorState=dict(active, transaction="failed")), SOURCE),
        ("malformed", dict(installed, cursorState=dict(active, transaction="bad")), SOURCE),
        ("other-path", dict(schema, routineRegistry=dict(searchPath=["other"], definitions=[FUNCTION])), SOURCE),
        ("other-namespace", env(schema, FUNCTION.replace("public", "other")), SOURCE),
        ("unqualified-definition", env(schema, FUNCTION.replace("public.", "")), SOURCE),
        ("extra-definition", env(schema, FUNCTION, FUNCTION.replace("nochange", "echo_int")), SOURCE),
        ("incomplete", dict(installed, tables=[]), SOURCE),
        ("missing-table", installed, SOURCE.replace("int8_tbl", "missing_table")),
        ("row-type", env(schema, FUNCTION.replace("nochange", "int8_tbl")), SOURCE.replace("nochange", "int8_tbl")),
        ("qualified-table", installed, SOURCE.replace("int8_tbl", "public.int8_tbl")),
        ("other-name", env(schema, FUNCTION.replace("nochange", "echo_int")), SOURCE),
    ]
    for label, alt in (("qualified", "public.nochange(3)"), ("bigint", "nochange(2147483648)"),
                       ("unknown", "nochange('3')"), ("parameter", "nochange($1)"),
                       ("argument", "nochange(1+2)"), ("offset", "nochange(3) OFFSET 1"),
                       ("nested", "nochange(nochange(3))")):
        cases.append((label, installed, SOURCE.replace("nochange(3)", alt)))
    for label, a, b in (("zero-rows", "limit 1", "limit 0"), ("constant", "$1", "4"),
                        ("different", "$1", "$1 + 1"), ("additional", "$1", "$1, 1"),
                        ("unbounded", " limit 1", ""), ("volatile", "STABLE", "VOLATILE"),
                        ("strict", "STABLE", "STABLE STRICT"), ("immutable", "STABLE", "IMMUTABLE"),
                        ("wrong-type", "RETURNS int", "RETURNS bigint"), ("overload", "(int)", "(bigint)")):
        cases.append((label, env(schema, FUNCTION.replace(a, b)), SOURCE))
    for key, metadata, text in cases:
        decl, canonical, report = evaluate(binary, path, metadata, text)
        require("registeredLimit" not in report and "cursorEffect" not in report
                and "outputCursorState" not in report, (key, report))
        if key == "closed":
            check_exclusion(decl, report, "nochange")
        elif key in ("active", "idle", "failed", "malformed"):
            code = {"failed": "cursor_failed_transaction", "malformed": "environment.cursorState"}.get(
                key, "function_signature")
            require(report["diagnostic"]["code"] == code and
                    report["status"] == ("unsupported" if code == "function_signature" else "invalid"), (key, report))
        else:
            require(report == IMPLICIT, (key, report))
        retired[key] = [canonical, report]
    require(len(retired) == len(cases), "duplicate control")
    return retired


def generated(schema):
    # Vary one binding, body, execution property or metadata field at a time.
    # None of these controls is executed against the native backend.
    installed = env(schema, FUNCTION)
    for key, arg in (("negative", "-1"), ("numeric", "3.0"), ("null", "NULL"),
                     ("cast", "3::int"), ("two", "3, 4")):
        yield key, installed, SOURCE.replace("nochange(3)", f"nochange({arg})")
    for key, body in (("filter", "select $1 where false limit 1"),
                      ("skip", "select $1 limit 1 offset 1"),
                      ("null-limit", "select $1 limit null"),
                      ("named", "select $1 as val limit 1"),
                      ("two-rows", "select $1 union all select 0")):
        yield key, env(schema, FUNCTION.replace("select $1 limit 1", body)), SOURCE
    for key, clause in (("definer", "SECURITY DEFINER"), ("cost", "COST 2"),
                        ("parallel", "PARALLEL SAFE"), ("settings", "SET search_path TO public")):
        yield key, env(schema, FUNCTION + " " + clause), SOURCE
    yield "replacement", env(schema, FUNCTION.replace("CREATE ", "CREATE OR REPLACE ")), SOURCE
    yield "set", env(schema, FUNCTION.replace("RETURNS int", "RETURNS SETOF int")), SOURCE
    yield "variables", dict(installed, rawModeVariables=[]), SOURCE
    yield "drop", dict(installed, routineRegistry=dict(installed["routineRegistry"],
                       dropConditions=dict(mayDropAll=True, noDependents=True))), SOURCE


def generated_controls(binary, path, schema):
    cases = list(generated(schema))
    results = {}
    for key, metadata, text in cases:
        _, canonical, report = evaluate(binary, path, metadata, text)
        require(report == IMPLICIT, (key, report))
        results[key] = [canonical, report]
    require(len(results) == len(cases), "duplicate generated control")
    require(fingerprint(cases) == GENERATED_INPUTS and fingerprint(results) == GENERATED_REPORTS,
            ("generated controls changed", fingerprint(cases), fingerprint(results)))
    return dict(count=len(cases), labels=list(results), inputsSha256=GENERATED_INPUTS,
                reportsSha256=GENERATED_REPORTS)


def native(bins, schema):
    # Every executed command comes from the fixed fixtures above or a pinned table inventory.
    rows = []
    with local_cluster(bins) as db:
        db.execute("SET search_path TO public")
        for t in schema["tables"]:
            require(all(c["nullable"] for c in t["columns"]), t)
            cols = ", ".join(c["name"] + " " + c["type"] for c in t["columns"])
            db.execute("CREATE TABLE " + t["name"] + "(" + cols + ")")
        db.execute("INSERT INTO int8_tbl VALUES (1,2),(3,4),(5,6),(7,8)")
        db.execute("CREATE ROLE limit_reader NOSUPERUSER")
        db.execute("GRANT USAGE ON SCHEMA public TO limit_reader")
        db.execute("GRANT SELECT ON ALL TABLES IN SCHEMA public TO limit_reader")
        for phase in ("active", "idle", "duplicate", "failed"):
            require(phase_result(db, SOURCE, phase) == ("25P02" if phase == "failed" else "42883"), phase)
        installed = None
        for stored, sql, fn, n in CASES:
            if stored != installed:
                db.execute("RESET ROLE")
                if installed:
                    db.execute("DROP FUNCTION public.nochange(integer)")
                db.execute(stored)
                installed = stored
                db.execute("SET ROLE limit_reader")
                found = db.execute("""
                    SELECT proname, proargtypes::text, prorettype, provolatile::text, prosrc, l.lanname,
                           NOT (prosecdef OR proisstrict OR proretset OR proleakproof),
                           proconfig IS NULL, has_function_privilege(p.oid, 'EXECUTE'), NOT r.rolsuper,
                           current_schemas(true) = ARRAY['pg_catalog','public']::name[]
                    FROM pg_proc p JOIN pg_language l ON p.prolang = l.oid
                    JOIN pg_roles r ON r.rolname = current_user
                    WHERE pronamespace = 'public'::regnamespace
                    """).fetchall()
                require(found == [(fn, "23", 23, "s", stored.split("'")[1], "sql", True, True, True, True, True)],
                        found)
            if sql == SOURCE:
                for text in (SOURCE, CANONICAL):
                    for phase, state in (("active", "00000"), ("idle", "25P01"), ("duplicate", "42P03"),
                                         ("failed", "25P02")):
                        require(phase_result(db, text, phase) == state, (text, phase))
            literal = sql.replace(f"{fn}({n})", str(n))
            for read_only in (False, True):
                db.read_only = read_only
                for text in (sql, literal):
                    with db.transaction(force_rollback=True):
                        db.execute(text, prepare=False)
                        cur = db.execute("FETCH ALL FROM c")
                        fields = [(c.name, c.type_code) for c in cur.description]
                        require(fields == [("q1", 20), ("q2", 20)], fields)
                        result = cur.fetchall()
                        require(len(result) == min(n, 4) and set(result) <= {(1, 2), (3, 4), (5, 6), (7, 8)},
                                (text, result))
                        if " SCROLL CURSOR WITH HOLD" in sql:
                            db.execute("MOVE BACKWARD ALL IN c")
                            require(db.execute("FETCH ALL FROM c").fetchall() == result, text)
                        rows.append([text, read_only, fields, len(result)])
                db.read_only = False
            require(not db.execute("SELECT name FROM pg_cursors").fetchall(), sql)
    return rows


def run(args):
    def provenance():
        return dict(serverVersion=160015, postgresCommit=COMMIT,
                    binarySha256=digest(args.binary), postgresSha256=digest(args.local_bin / "postgres"),
                    driverSha256=digest(Path(__file__)), inventorySha256=digest(INPUT),
                    fixtureSha256=digest(PORTALS))

    identifiers = provenance()
    require(identifiers["inventorySha256"] == INPUT_SHA and identifiers["fixtureSha256"] == FIXTURE_SHA and
            PORTALS.read_text().splitlines()[562] == SOURCE, "fixture drift")
    require(FUNCTION == "CREATE FUNCTION public.nochange(int) RETURNS int AS 'select $1 limit 1' LANGUAGE sql STABLE",
            FUNCTION)
    schema = json.loads(INPUT.read_bytes())["schema"]
    require(fingerprint(schema) == SCHEMA and fingerprint(env(schema, FUNCTION)) == INSTALLED, "schema drift")
    with TemporaryDirectory(prefix="sqlean-limit-") as tmp:
        path = Path(tmp) / "schema.json"
        reports = registered(args.binary, path, schema, args.baseline_only)
        prior = controls(args.binary, path, schema)
        generated_cases = generated_controls(args.binary, path, schema)
        reference = native(args.local_bin, schema)
    require(fingerprint([[a, b, IMPLICIT] for a, b, _ in reports]) == PRIOR, "changed source or child")
    require(fingerprint(prior) == CONTROLS, ("changed controls", fingerprint(prior)))
    require(fingerprint(reference) == NATIVE, ("changed native results", fingerprint(reference)))
    require(provenance() == identifiers, "binary, driver, inventory or fixture changed during verification")
    pairs = [dict(declaration=a, literalChild=b, status=r["status"],
                  definition=stored, schemaSha256=fingerprint(env(schema, stored)), argument=n)
             for (a, b, r), (stored, _, _, n) in zip(reports, CASES, strict=True)]
    observations = 2 * len(reports) + len(prior) + generated_cases["count"]
    return dict(**identifiers, baselineOnly=args.baseline_only, schemaSha256=SCHEMA,
                installedSchemaSha256=INSTALLED, installedCases=len(reports), registrations=pairs,
                controls=len(prior), controlsSha256=CONTROLS, generatedControls=generated_cases,
                typedForms=2 * observations, directAssuranceChecks=4 * observations,
                nativeFetches=len(reference), nativeSha256=NATIVE,
                reportsSha256=fingerprint(reports), priorSha256=PRIOR)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline-only", action="store_true",
                        help="verify a previous CLI where all five registered calls are still deferred")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    report = run(args)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["installedCases"], "registered calls,", report["controls"], "retained controls,",
          report["generatedControls"]["count"], "generated controls,", report["nativeFetches"], "native fetches",
          "(prior)" if args.baseline_only else "(current)")


if __name__ == "__main__":
    main()
