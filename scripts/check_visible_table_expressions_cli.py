#!/usr/bin/env python3
"""Check competing visible routines against an ordinary table in PostgreSQL 16.15.

Inspect the source table and temporary views in an isolated cluster. For each
registry path compare descriptors and selected overloads, or the SQLSTATE
and bindings up to the error. Track the whole-row cases separately.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_expressions_cli import FIXTURE, PREVIOUS, PRIOR, inspect_view
from check_visible_scalar_catalog_cli import PATHS, PROFILE
from check_visible_variadic_cli import TYPES
from fixed_scalar_overloads import prior_guard

SOURCES = "b1fba3583041fa636c8731e5d6d78af2760679bfa62640a1da3bdad37d48fd72"
SYNTAX = "67b665162e0b545313ca03284f349cb208b8fe921f27af5c1e7ca9cde3ff940e"
PRIOR_REPORTS = "7b8c3111552b5830feea3045dfb5049c028d108124defa3001329d9a82a59399"
NATIVE = "8f2c7a39c7f30ba13554418b76aee018707d5dd32151f4fe68486a53fb5ac89d"
TABLE_REPORT = FIXTURE.parents[1] / "2026-12-29-expression-lookup" / "visible-table-expressions.json"
TABLE_SHA = "a2aaadbce21733fefb30f203cd14304abe7e17f7f3f85e112d72a75f3ce606b8"

COLUMNS = [("i", "integer"), ("flag", "boolean"), ("label", "text"), ("n", "smallint")]
NAME_ERRORS = {"unknownColumn": "42703", "unknownTable": "42P01", "wrongAlias": "42P01",
               "unknownArgument": "42703", "unknownFilter": "42703",
               "qualifiedMissing": "42703", "qualifiedText": "42703"}
# PostgreSQL can fall back to function notation on the whole row when
# a qualified column is absent. The earlier table checker deferred
# both of these names because a stock function had that spelling.
CONTROLS = {"rowAbs": "42703", "rowJson": "00000"}


def cases():
    require(digest(FIXTURE) == PREVIOUS, "changed original expression fixture")
    prior = json.loads(FIXTURE.read_bytes())
    require(prior["binarySha256"] == PRIOR, "wrong baseline")
    definitions = prior["schema"]["routineRegistry"]["definitions"]
    table = dict(schema="public", name="measurements", exposeUnqualified=True,
                 columns=[dict(name=n, type=t, nullable=True) for n, t in COLUMNS])
    queries = {}
    for key, projection in (
        ("abs", "abs(i)"),
        ("qualified", "abs(measurements.i) AS v"),
        ("lengthFlag", "length(flag) AS v"),
        ("lengthInt", "length(i) AS v"),
        ("lengthText", "length(label) AS v"),
        ("lengthSmall", "length(n) AS v"),
        ("absSmall", "abs(n) AS v"),
        ("lower", "lower(label)"),
        ("three", "abs(i) AS a, lower(label) AS s, length(flag) AS b"),
        ("four", "i, abs(i), flag, length(flag)"),
        ("cast", "abs(i)::text AS answer"),
        ("mixedCast", "abs(i)::text, lower(label)"),
        ("castSmall", "abs(n::integer) AS v"),
        ("nested", "length(abs(i)) AS v"),
        ("power", "power(abs(i), i) AS v"),
        ("twoCalls", "power(abs(i), length(flag)) AS v"),
        ("deep", "power(abs(i), length(lower(label))) AS v"),
        ("pathPower", "power(flag, i) AS v"),
        ("coalesce", "COALESCE(abs(i), abs(i)) AS v"),
        ("coalesceText", "COALESCE(lower(label), label) AS v"),
        ("case", "CASE WHEN flag THEN abs(i) ELSE abs(2) END AS v"),
        ("caseInt", "CASE WHEN flag THEN length(i) ELSE length(flag) END AS v"),
        ("combined", "length(flag) + length(i) AS v"),
        ("mixed", "abs(i) + length(flag) AS v"),
        ("reverse", "length(n) - abs(i) AS v"),
        ("test", "abs(i) IS NOT NULL AS ok"),
        ("compare", "length(i) > length(flag) AS ok"),
        ("and", "abs(i) AND flag AS ok"),
        ("not", "NOT abs(i) AS ok"),
        ("mixedCoalesce", "COALESCE(abs(i), i) AS v"),
        ("mixedCase", "CASE WHEN flag THEN abs(i) ELSE i END AS v"),
        ("badArgument", "lower(label) AS s, abs('bad') AS v"),
    ):
        queries[key] = "SELECT " + projection + " FROM measurements"
    for key, fragment in (
        ("public", "abs(i) AS v FROM public.measurements"),
        ("alias", "abs(m.i) AS a, m.i FROM measurements AS m"),
        ("qualifiedAlias", "length(m.flag) AS n FROM public.measurements m"),
        ("rename", "abs(x) AS v FROM measurements AS m(x,b,s,z)"),
        ("partialRename", "abs(m.x), lower(m.label) FROM measurements AS m(x)"),
        ("order", "abs(i) AS v FROM measurements ORDER BY v DESC NULLS LAST"),
        ("nameOrder", "abs(m.i) FROM measurements AS m ORDER BY abs"),
        ("orderExpr", "abs(i) AS v FROM measurements ORDER BY length(flag)"),
        ("orderColumn", "lower(label) AS s FROM measurements ORDER BY i"),
        ("filter", "abs(i) AS a FROM measurements WHERE flag"),
        ("filterPredicate", "i FROM measurements WHERE abs(i)"),
        ("filterWrong", "lower(label) AS s FROM measurements WHERE length(i)"),
        ("filterText", "abs(i) AS v FROM measurements WHERE lower(label)"),
        ("filterEq", "i FROM measurements WHERE abs(i) = abs(1)"),
        ("full", "abs(m.i) AS v FROM measurements m WHERE length(m.flag) > 0 ORDER BY lower(m.label)"),
        ("both", "abs(i) AS v FROM measurements WHERE abs(i) ORDER BY v"),
        ("orderOnly", "i FROM measurements ORDER BY length(flag)"),
        ("unknownColumn", "abs(missing) FROM measurements"),
        ("unknownTable", "abs(i) FROM missing_table"),
        ("wrongAlias", "abs(measurements.i) FROM measurements AS m"),
        ("unknownArgument", "power(abs(i), missing) FROM measurements"),
        ("unknownFilter", "abs(i) FROM measurements WHERE missing"),
        ("qualifiedMissing", "abs(m.missing) FROM measurements AS m"),
        ("qualifiedText", "lower(measurements.unknown_label) FROM measurements"),
        ("rowAbs", "abs(m.abs) FROM measurements m"),
        ("rowJson", "lower(m.to_json::text) FROM measurements m"),
    ):
        require(key not in queries, key)
        queries[key] = "SELECT " + fragment
    return definitions, table, queries


def table_snapshot(db):
    # Verify both the column descriptors and the visibility of the table
    # on each search path independently of the JSON passed to the parser.
    ns, name, visible = db.execute("""
        SELECT n.nspname, c.relname, pg_catalog.pg_table_is_visible(c.oid)
          FROM pg_catalog.pg_class c JOIN pg_catalog.pg_namespace n ON n.oid=c.relnamespace
         WHERE c.oid='public.measurements'::regclass AND c.relkind='r'""").fetchone()
    columns = db.execute("""
        SELECT a.attname, pg_catalog.format_type(a.atttypid, a.atttypmod), NOT a.attnotnull, c.collname
          FROM pg_catalog.pg_attribute a LEFT JOIN pg_catalog.pg_collation c ON c.oid=a.attcollation
         WHERE a.attrelid='public.measurements'::regclass AND a.attnum>0 AND NOT a.attisdropped
         ORDER BY a.attnum""").fetchall()
    require(all(coll == ("default" if typ == "text" else None) for _, typ, _, coll in columns), columns)
    return dict(schema=ns, name=name, exposeUnqualified=visible,
                columns=[dict(name=n, type=t, nullable=b) for n, t, b, _ in columns])


def probe(key, state):
    # A failed query cannot be stored as a temporary view. Project only
    # the prefix of calls through the failure, preserving their arguments
    # except for a harmless string of the same unknown type.
    operands = {
        "and": "abs(i)",
        "not": "abs(i)",
        "mixed": "abs(i), length(flag)",
        "reverse": "length(n), abs(i)",
        "mixedCoalesce": "abs(i)",
        "mixedCase": "abs(i)",
        "badArgument": "lower(label), abs('1')",
        "filterPredicate": "abs(i)",
        "filterWrong": "lower(label), length(i)",
        "filterText": "abs(i), lower(label)",
        "both": "abs(i), abs(i)",
    }
    require(state in ("42804", "42883", "22P02") and key in operands, (key, state))
    return "SELECT " + operands[key] + " FROM measurements"


def row_conversion(db, sql):
    # A successful result alone would not demonstrate field notation.
    # Check the stored function call on the whole row in the parsed view.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW viewed AS " + sql)
        calls = db.execute("""
            SELECT n.nspname, p.oid, p.proargtypes::oid[], p.prorettype
              FROM pg_catalog.pg_rewrite r
             CROSS JOIN LATERAL regexp_matches(r.ev_action::text, ':funcid ([0-9]+)', 'g') AS f(id)
              JOIN pg_catalog.pg_proc p ON p.oid=f.id[1]::oid
              JOIN pg_catalog.pg_namespace n ON n.oid=p.pronamespace
             WHERE r.ev_class='pg_temp.viewed'::regclass AND r.rulename='_RETURN'
               AND p.proname='to_json'""").fetchall()
    require(calls == [("pg_catalog", 3176, [2283], 114)], (sql, calls))
    return dict(schema="pg_catalog", name="to_json", stockOid=3176, inputs=["anyelement"], result="json")


def visible_functions(db, path):
    declarations = db.execute("""
        SELECT n.nspname, p.proname, p.oid, p.proargtypes::oid[], p.prorettype
          FROM pg_catalog.pg_proc p JOIN pg_catalog.pg_namespace n ON n.oid=p.pronamespace
         WHERE n.nspname IN ('pg_catalog','public') AND p.prokind='f'
           AND p.proname IN ('abs','length','lower','power')""").fetchall()
    return {oid: dict(schema=ns, name=name, kind="function", inputs=[TYPES[t] for t in inputs],
                      stockOid=oid if ns == "pg_catalog" else None, result=TYPES[result],
                      variadicNotation=False, searchPath=path)
            for ns, name, oid, inputs, result in declarations if all(t in TYPES for t in inputs)}


def native(db, path, items):
    functions = visible_functions(db, path)
    observed = {}
    for key, sql in items.items():
        with db.transaction(force_rollback=True):
            state, fields = describe(db, sql)
        if key == "rowJson":
            require(state == CONTROLS[key] and fields == [("lower", 25)], (sql, state, fields))
            bindings, columns = inspect_view(db, sql, functions, fields)
            bindings = [row_conversion(db, sql)] + bindings
        elif key in CONTROLS or key in NAME_ERRORS:
            expected = CONTROLS.get(key) or NAME_ERRORS.get(key)
            require(state == expected and not fields, (sql, state, fields))
            # The first argument or target has already resolved before
            # the subsequent name fails. Earlier failures have no calls.
            bindings = observed["abs"][1] if key in ("unknownArgument", "unknownFilter") else []
            columns = []
        elif state == "00000":
            bindings, columns = inspect_view(db, sql, functions, fields)
        else:
            require(not fields, (sql, state, fields))
            projected = probe(key, state)
            with db.transaction(force_rollback=True):
                ok, operands = describe(db, projected)
            require(ok == "00000", (sql, projected, ok))
            bindings, _ = inspect_view(db, projected, functions, operands)
            columns = []
        observed[key] = state, bindings, columns
    return observed


def replay(binary, snapshot, schema, items, expected_syntax=SYNTAX):
    rows = typed(binary, snapshot, list(items.values()), schema)
    syntax = fingerprint([(r["ast"], r["canonical"]) for r in rows])
    require(syntax == expected_syntax, ("table expression syntax drift", syntax))
    rendered = typed(binary, snapshot, [r["canonical"] for r in rows], schema)
    reports, canonical = [], {}
    for (key, sql), a, b in zip(items.items(), rows, rendered, strict=True):
        canonical[key] = a["canonical"]
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical", "static")), (key, sql))
        for row, text in ((a, sql), (b, canonical[key])):
            contract = direct(binary, snapshot, text, "contract")
            checked = direct(binary, snapshot, text, "checked")
            require(row["static"] == contract, (key, text, row["static"], contract))
            reports.append((row["static"], contract, checked))
        require(reports[-1] == reports[-2], ("assurance round trip", key, sql))
    return canonical, reports


def verify(key, observation, report):
    state, bindings, columns = observation
    _, contract, checked = report
    if key == "rowJson":
        # Native evidence records the inner row conversion separately from
        # the outer lower(text) overload selected on this path.
        row, *bindings = bindings
        field = dict(name=row["name"], qualifier="m", kind="function", stockOid=row["stockOid"],
                     inputOid=2283, resultOid=114, variadic=False)
        require(contract.get("visibleRowFields") == [field], (key, field, contract))
    else:
        require("visibleRowFields" not in contract, (key, contract))
    require(contract.get("profile") == PROFILE and contract["assurance"] == "declarative"
            and any("table catalog" in c for c in contract["externalConditions"])
            and contract.get("visibleRoutines") == bindings
            and not {"visibleRoutine", "visibleAmbiguity", "visibleMissing"}.intersection(contract),
            (key, observation, contract))
    if state == "00000":
        labels = {16: "bool", 21: "smallint", 23: "int32", 25: "text", 701: "double precision"}
        # All source columns are nullable. IS NOT NULL always returns a
        # non-null boolean. DESCRIBE itself does not promise nullability.
        outputs = [dict(name=n, type=labels[t], nullable=key != "test") for n, t, _ in columns]
        require(contract["status"] == "valid" and contract["typePrecision"] == "exact"
                and contract["evidence"] == "declarative-derivation" and contract["catalogUnchanged"]
                and "diagnostic" not in contract and contract["outputColumns"] == outputs
                and contract["outputCollations"] == [c for _, _, c in columns], (key, outputs, contract))
        expected = dict(contract, assurance="executable", status="checked",
                        evidence="checker-acceptance", typePrecision="family")
    else:
        require(contract["status"] == "invalid" and contract["evidence"] == "none"
                and contract["diagnostic"]["code"] == "postgresql." + state
                and "outputColumns" not in contract and "outputCollations" not in contract, (key, state, contract))
        expected = dict(contract, assurance="executable", status="rejected")
    require(checked == expected, (key, checked, expected))


def run(binary, bins, snapshot, previous=None):
    start = digest(binary)
    if previous:
        require(digest(previous) == PRIOR, "unexpected predecessor")
    require(digest(TABLE_REPORT) == TABLE_SHA, "previous table report changed")
    prior_table = json.loads(TABLE_REPORT.read_bytes())
    definitions, table, items = cases()
    require(fingerprint((definitions, table, items)) == SOURCES and len(items) == len(set(items.values())) == 58,
            "changed table, application definitions or SQL")
    before, checkpoint, after, observed, profiles = {}, {}, {}, {}, {}
    resolved, changes = Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        for ddl in definitions:
            db.execute(ddl)
        for mode, search in PATHS.items():
            db.execute("SET LOCAL search_path TO " + ", ".join(search))
            path = ["pg_catalog", "public"] if mode == "implicit" else search
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,)
                    and table_snapshot(db) == table, (mode, path, table))
            schema = dict(tables=[table], routineRegistry=dict(searchPath=search, definitions=definitions))
            canonical, after[mode] = replay(binary, snapshot, schema, items)
            before[mode] = [prior_guard("select", {})] * (2 * len(items))
            if previous:
                require(replay(previous, snapshot, schema, items) == (canonical, before[mode]),
                        (mode, "changed previous table reports"))
            observed[mode] = native(db, path, items)
            require(native(db, path, canonical) == observed[mode], (mode, "native rendering mismatch"))
            counts, controls = Counter(), {}
            checkpoint[mode] = []
            for index, (key, observation) in enumerate(observed[mode].items()):
                verify(key, observation, after[mode][2 * index])
                state = observation[0]
                resolved[state] += 1
                counts[state] += 1
                if key in CONTROLS:
                    changes[state] += 1
                    checkpoint[mode].extend([prior_guard("select", {})] * 2)
                    controls[key] = dict(sql=items[key], sqlstate=state, nativeCalls=observation[1],
                                         columns=observation[2], contract=after[mode][2 * index][1])
                else:
                    # Both spellings and both assurance levels must retain
                    # the complete preceding results for all other cases.
                    checkpoint[mode].extend(after[mode][2 * index:2 * index + 2])
            examples = {k: dict(sql=items[k], sqlstate=state, calls=calls, columns=cols)
                        for k, (state, calls, cols) in observed[mode].items()
                        if k in ("twoCalls", "full", "mixed", "unknownArgument")}
            profiles[mode] = dict(searchPath=path, resolvedStates=counts, rowNotation=controls, examples=examples)
    require(fingerprint(observed) == NATIVE and fingerprint(before) == PRIOR_REPORTS,
            "native or predecessor table observations changed")
    require(fingerprint(checkpoint) == prior_table["reportsSha256"] and prior_table["sourcesSha256"] == SOURCES
            and prior_table["nativeSha256"] == NATIVE and prior_table["deferredNativeStates"] == changes,
            "earlier table decisions changed")
    require(resolved == {"00000": 86, "42804": 10, "42883": 2, "22P02": 2, "42703": 12, "42P01": 4}
            and changes == {"42703": 2, "00000": 2}, (resolved, changes))
    require(digest(binary) == start and (not previous or digest(previous) == PRIOR), "parser changed during replay")
    total = len(PATHS) * len(items)
    return dict(programs=len(items), contexts=total, table=table, profiles=profiles, priorDeferred=total,
                resolvedValid=resolved["00000"], resolvedInvalid=sum(resolved.values()) - resolved["00000"],
                resolvedStates=resolved, deferred=0, deferredNativeStates={},
                rowNotation=dict(priorReportSha256=TABLE_SHA, priorBinarySha256=prior_table["binarySha256"],
                                 priorReportsSha256=prior_table["reportsSha256"], priorDeferred=sum(changes.values()),
                                 resolvedValid=changes["00000"], resolvedInvalid=changes["42703"],
                                 retained=total - sum(changes.values())),
                nativeChecks=2 * total, typedChecks=2 * total, assuranceChecks=4 * total,
                sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE, priorReportsSha256=PRIOR_REPORTS,
                reportsSha256=fingerprint(after), priorBinarySha256=PRIOR, binarySha256=start,
                driverSha256=digest(Path(__file__)), postgresSha256=digest(bins / "postgres"), serverVersion=160015)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path, help="Reproduce the baseline reports with the previous binary")
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        result = run(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json", opts.prior_binary)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "table contexts,", result["resolvedValid"], "valid,",
          result["resolvedInvalid"], "invalid,", result["rowNotation"]["priorDeferred"], "new decisions")
