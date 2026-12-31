#!/usr/bin/env python3
"""Validate whole-row function notation in PostgreSQL 16.15 routine bodies.

The default sample checks all candidate names at SQL registration and
exercises nine wrappers on selected cases. --all-sql checks every stock
routine spelling in four SQL wrappers using both typed spellings. Only
the small PL/pgSQL sample reaches first use on an empty table.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from array_json_overloads import typed_report
from audit_visible_row_notation import inventory, observe, row_candidates
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import PATHS, PROFILE
from check_visible_table_expressions_cli import table_snapshot
from check_visible_variadic_cli import TYPES
from fixed_scalar_overloads import prior_guard

BASELINE = (Path(__file__).resolve().parents[1] /
            "docs/corpus/typed-coverage-v0.37/2026-12-29-expression-lookup/row-notation.json")
BASELINE_SHA = "93f82ac777c97ef611a9924e9f45cda63b5b54b7349d4e6397bd2867fdb707f6"
PRIOR = "163381c0fc1b86ae975a952762dfb90574cdb8f917bfa4865298de5e2a80f15e"
SOURCES = "852824dd6b2322fa9e3c2b007c65422a30b5b31f738a22fbc242a2a4a940a089"
SYNTAX = "7cec6b45c16c7813956be9ca0ee66352d2a5aba0db10fb29eae304328ce97498"
PRIOR_REPORTS = "e1d4bf09fda64923ebcae9683cace135a4a6fcd0a9b06773c2d978f2679c499f"
ALL_SOURCES = "efd72ba3c4fef8517390d788a5131576a9b3f92863c4931b135f68d0533fa5d2"
ALL_SYNTAX = "76e42f58c87900beba9e9162d6b46f115542343322d7f4cf1b448069131af8f3"
ALL_PRIOR_REPORTS = "7b1f8974f141c310fd92f99199496183a98834ccafc1e733176e1e0c2015ee52"
NATIVE = {
    "implicit": "2d9eea32142291888b4c09433260b25fdd78988def4de54b7e7e86961bb67d6c",
    "publicFirst": "6ee5f7d5c165bc7200040bbe4ecff3f16ac808c8efa02d0db1a3ae289473f2cd",
}
ALL_NATIVE = {
    "implicit": "45bdd5bd3e0914eb03e633e076aaa783ecb81896367274f163551731a14fe6be",
    "publicFirst": "e43980e3f340725bc9d94ff511f2eb23289e1848e8db6cc1e0dbbb7049df83dd",
}
SAMPLE = {"to_json", "count", "array_agg", "pg_column_size", "lag", "mode", "rank", "abs"}


def wrappers(query, extended):
    function = "CREATE FUNCTION public.f() RETURNS text LANGUAGE "
    procedure = "CREATE PROCEDURE public.f() LANGUAGE "
    yield "sql-string", function + "SQL AS $$" + query + "$$"
    yield "sql-procedure", procedure + "SQL AS $$" + query + "$$"
    yield "sql-atomic-function", function + "SQL BEGIN ATOMIC " + query + "; END"
    yield "sql-atomic-procedure", procedure + "SQL BEGIN ATOMIC " + query + "; END"
    if extended:
        yield "sql-return", function + "SQL RETURN (" + query + ")"
        yield "sql-atomic-return", function + "SQL BEGIN ATOMIC RETURN (" + query + "); END"
        yield "plpgsql-function", function + "plpgsql AS $$BEGIN RETURN (" + query + "); END$$"
        perform = "$$BEGIN PERFORM " + query.removeprefix("SELECT ") + "; END$$"
        yield "plpgsql-procedure", procedure + "plpgsql AS " + perform
        yield "do", "DO " + perform


def query(name):
    return 'SELECT lower(m."' + name.replace('"', '""') + '"::text) AS v FROM measurements AS m'


def cases(names, choices, all_sql):
    if all_sql:
        queries = {n: query(n) for n in names}
        programs = [(n, kind, text) for n, sql in queries.items() for kind, text in wrappers(sql, False)]
    else:
        queries = {n: query(n) for n in sorted(choices) + ["abs", "length", "lower"]}
        queries.update(shadow="SELECT lower(m.to_json::text) AS v FROM measurements AS m(to_json)",
                       filter="SELECT lower(m.to_json::text) AS v FROM measurements AS m WHERE abs(m.i)",
                       field="SELECT lower(m.label) AS v FROM measurements AS m")
        programs = [(n, kind, text) for n, sql in queries.items() for kind, text in wrappers(sql, True)
                    if kind == "sql-string" or n in SAMPLE or n in ("shadow", "filter", "field")]
    require(len(programs) == len({sql for _, _, sql in programs}) == (10776 if all_sql else 134),
            "unexpected program inventory")
    return queries, programs


def row_field(name, fact):
    kind = {"f": "function", "w": "window"}.get(fact["kind"])
    if not kind:
        kind = {"n": "aggregate", "o": "ordered", "h": "hypothetical"}[fact["aggregate"]]
    return dict(name=name, qualifier="m", kind=kind, stockOid=fact["oid"], inputOid=fact["effectiveInput"],
                resultOid=fact["declaredResult"], variadic=bool(fact["variadic"]))


def outer_calls(db, path):
    # A rejected WHERE cannot be stored in a view. Project both operands
    # to observe the declarations and the whole-row argument independently.
    with db.transaction(force_rollback=True):
        db.execute("""CREATE TEMP VIEW probe AS
            SELECT lower(m.to_json::text) AS v, abs(m.i) AS flag FROM measurements AS m""")
        tree, = db.execute("""
            SELECT ev_action::text FROM pg_catalog.pg_rewrite
             WHERE ev_class = 'pg_temp.probe'::regclass AND rulename = '_RETURN'""").fetchone()
        ids = list(map(int, re.findall(r":funcid ([0-9]+)", tree)))
        require(len(ids) == 3 and ids[1] == 3176, ("expected whole-row to_json", ids))
        calls = []
        for idx, expected in [(0, "lower"), (2, "abs")]:
            ns, name, inputs, result = db.execute("""
                SELECT n.nspname, p.proname, p.proargtypes::oid[], p.prorettype
                  FROM pg_catalog.pg_proc p JOIN pg_catalog.pg_namespace n ON n.oid=p.pronamespace
                 WHERE p.oid=%s AND p.prokind='f'""", (ids[idx],)).fetchone()
            require(name == expected and ns == path[0], (name, ns, path))
            calls.append(dict(name=name, kind="function", schema=ns, searchPath=path, variadicNotation=False,
                              inputs=[TYPES[t] for t in inputs], result=TYPES[result],
                              stockOid=ids[idx] if ns == "pg_catalog" else None))
        return calls


def observe_program(db, kind, text):
    # SQL validators analyze on CREATE. Do not invoke SQL definitions.
    # The selection of PL/pgSQL bodies is fixed before any program runs.
    installed = False
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            if not kind.startswith("plpgsql"):
                return "00000", None
            installed = True
            db.execute("CALL public.f()" if kind.endswith("procedure") else "SELECT public.f()")
            return "00000", "00000"
    except psycopg.Error as err:
        require(err.sqlstate, repr(err))
        return ("00000", err.sqlstate) if installed else (err.sqlstate, None)


def observe_queries(db, path, queries, choices, all_sql):
    outer = outer_calls(db, path)
    evidence = {}
    for key, sql in queries.items():
        state, columns = observe(db, sql)
        require(columns == ([("v", 25)] if state == "00000" else []), (key, state, columns))
        name = "to_json" if not all_sql and key == "filter" else key
        fields = [row_field(name, choices[name])] if name in choices else []
        if fields and fields[0]["kind"] in ("window", "ordered", "hypothetical"):
            require(state == "42809", (key, state))
            calls = []
        elif not fields and (all_sql or key not in ("field", "shadow")):
            require(state == "42703", (key, state))
            calls = []
        elif not all_sql and key == "filter":
            require(state == ("42804" if path[0] == "pg_catalog" else "00000"), (key, state))
            calls = outer
        else:
            require(state == "00000", (key, state))
            calls = outer[:1]
        evidence[key] = state, calls, fields
    return evidence


def verify_registration(row, contract, checked, expected):
    sql = row["source"]
    # Empty public registry, ordinary visible tables and the stock
    # validator. The RETURN query may still fail at first use.
    body = contract.copy()
    creation = body.pop("creationAssurance")
    conditions = creation["externalConditions"]
    require(conditions and creation == dict(
        assurance="declarative", evidence="declarative-derivation", externalConditions=conditions,
        outputCollations=[], outputColumns=[], profile="sqlean-pg16-language-routines-v0.1",
        routineCompilation=dict(args=[], kind="f", name="f", result=25, schema="public", set=False),
        stage="plpgsql-creation", status="valid", typePrecision="exact"), (sql, creation))
    expected["creationAssurance"] = dict(creation, assurance="executable", status="checked",
                                        evidence="checker-acceptance", typePrecision="family")
    require(row["static"] == dict(creation, bodyAssurance=body) and checked == expected,
            (sql, row["static"], checked, expected))


def verify(kind, observation, row, contract, checked, *, registered=False):
    state, calls, fields = observation
    sql = row["source"]
    stage = "plpgsql-inline" if kind == "do" else "plpgsql-body" if kind.startswith("plpgsql") else "sql-body"
    require(contract.get("stage") == stage and contract["profile"] == PROFILE
            and contract["externalConditions"] and contract["assurance"] == "declarative"
            and contract.get("visibleRoutines") == calls and contract.get("visibleRowFields") == (fields or None)
            and not {"visibleRoutine", "visibleAmbiguity", "visibleMissing"}.intersection(contract),
            (sql, observation, contract))
    if state == "00000":
        require(contract["status"] == "valid" and contract["evidence"] == "declarative-derivation"
                and contract["typePrecision"] == "exact" and "diagnostic" not in contract
                and contract["outputColumns"] == [] and contract["outputCollations"] == [], (sql, contract))
        expected = dict(contract, assurance="executable", status="checked",
                        evidence="checker-acceptance", typePrecision="family")
    else:
        require(contract["status"] == "invalid" and contract["evidence"] == "none"
                and contract["diagnostic"]["code"] == "postgresql." + state
                and "outputColumns" not in contract and "outputCollations" not in contract, (sql, state, contract))
        expected = dict(contract, assurance="executable", status="rejected")
    if registered and kind == "plpgsql-function":
        verify_registration(row, contract, checked, expected)
        return
    if kind.startswith("plpgsql"):
        registration = contract["creationAssurance"]
        require(registration["stage"] == "plpgsql-creation" and registration["assurance"] == "declarative"
                and registration["evidence"] == "none", (sql, registration))
        expected["creationAssurance"] = dict(registration, assurance="executable")
    if checked is not None:
        require(checked == expected, (sql, checked, expected))
    typed_report(kind, "resolved", row, contract)


def replay(binary, snapshot, schema, programs, all_sql, observations=None):
    rows = typed(binary, snapshot, [sql for _, _, sql in programs], schema)
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == (ALL_SYNTAX if all_sql else SYNTAX),
            "unexpected body syntax or canonical SQL")
    canonical = [r["canonical"] for r in rows]
    rendered = typed(binary, snapshot, canonical, schema)
    prior, reports = [], []
    for (key, kind, sql), a, b in zip(programs, rows, rendered, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], ("syntax round trip", sql))
        pair = []
        for row, text in ((a, sql), (b, a["canonical"])):
            if all_sql:
                contract, checked = row["static"], None
            else:
                contract = direct(binary, snapshot, text, "contract")
                checked = direct(binary, snapshot, text, "checked")
            guard = prior_guard(kind, row["static"])
            actual = row["static"], contract, checked
            if observations is None:
                require(actual[:2] == guard[:2] and (all_sql or actual == guard), ("prior drift", key, text, actual))
            else:
                verify(kind, observations[key], row, contract, checked)
            # The full SQL replay checks typed source and canonical reports
            # for equality and hashes one per program. The sample retains
            # both direct tiers and DO compilation on each spelling.
            if not all_sql:
                reports.append(actual)
                prior.append(guard)
            pair.append((contract, checked))
        require(pair[0] == pair[1], ("assurance round trip", sql, pair))
        if all_sql:
            reports.append(a["static"])
            prior.append(guard[0])
    require(fingerprint(prior) == (ALL_PRIOR_REPORTS if all_sql else PRIOR_REPORTS), "predecessor reports drifted")
    return canonical, fingerprint(reports)


def run(binary, bins, snapshot, prior_binary=None, all_sql=False):
    start = digest(binary)
    require(not prior_binary or digest(prior_binary) == PRIOR, "unexpected predecessor")
    require(digest(BASELINE) == BASELINE_SHA, "whole-row inventory changed")
    old = json.loads(BASELINE.read_bytes())
    require(old["binarySha256"] == PRIOR, "wrong inventory checkpoint")
    definitions, table = old["registryDefinitions"], old["table"]
    profiles, states, stages, overlap = {}, Counter(), Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "PostgreSQL 16.15 with body validation required")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        for definition in definitions:
            db.execute(definition)
        names = inventory(db)
        lookup = row_candidates(db, names, list(map(query, names)), old["profiles"])
        require(lookup == old["rowLookup"], "candidate, routine kind, or whole-row binding changed")
        choices = lookup["candidates"]
        queries, programs = cases(names, choices, all_sql)
        sources = fingerprint([definitions, table, queries, programs])
        require(sources == (ALL_SOURCES if all_sql else SOURCES), "body population changed")
        shared = set(programs).intersection(cases(names, choices, not all_sql)[1])
        require(len(shared) == 67, "shared body population changed")
        for mode, search in PATHS.items():
            db.execute("SET LOCAL search_path TO " + ", ".join(search))
            path = ["pg_catalog", "public"] if mode == "implicit" else search
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,) and table_snapshot(db) == table
                    and db.execute("SELECT count(*) FROM public.measurements").fetchone() == (0,),
                    "unexpected table or routine path")
            schema = dict(tables=[table], routineRegistry=dict(searchPath=search, definitions=definitions))
            observed = observe_queries(db, path, queries, choices, all_sql)
            if prior_binary:
                replay(prior_binary, snapshot, schema, programs, all_sql)
            canonical, reports = replay(binary, snapshot, schema, programs, all_sql, observed)
            results, counts = [], Counter()
            for item, rendered in zip(programs, canonical, strict=True):
                key, kind, sql = item
                state = observed[key][0]
                # PL/pgSQL compilation and first preparation are separate.
                # For SQL and inline DO the relevant error occurs at CREATE
                # or while processing the inline block respectively.
                expected = ("00000", state) if kind.startswith("plpgsql") else (state, None)
                result = observe_program(db, kind, sql)
                require(result == expected == observe_program(db, kind, rendered), (sql, expected, result))
                results.append(result)
                counts[state] += 1
                stages[kind + "/" + state] += 1
                if item in shared:
                    overlap[state] += 1
            native = fingerprint([observed, results])
            require(native == (ALL_NATIVE if all_sql else NATIVE)[mode], (mode, native))
            states.update(counts)
            profiles[mode] = dict(searchPath=path, states=counts, nativeSha256=native, reportsSha256=reports)
    require(digest(binary) == start and (not prior_binary or digest(prior_binary) == PRIOR), "parser changed")
    require(overlap == {"00000": 86, "42809": 36, "42703": 12}, overlap)
    require(states == ({"00000": 248, "42809": 72, "42703": 21232} if all_sql else
                       {"00000": 171, "42809": 66, "42703": 22, "42804": 9}), states)
    total = sum(states.values())
    return dict(programs=len(programs), contexts=total, priorDeferred=total, resolvedValid=states["00000"],
                resolvedInvalid=total - states["00000"], states=states, stages=stages, profiles=profiles,
                allSql=all_sql, sharedContexts=sum(overlap.values()), sharedStates=overlap,
                sharedProgramsSha256=fingerprint(sorted(shared)), stockNames=len(names), candidateNames=len(choices),
                nativeChecks=total * 2, typedChecks=total * 2, assuranceChecks=0 if all_sql else total * 4,
                rowLookupSha256=fingerprint(lookup), sourcesSha256=sources, baselineSha256=BASELINE_SHA,
                syntaxSha256=ALL_SYNTAX if all_sql else SYNTAX, priorBinarySha256=PRIOR,
                priorReportsSha256=ALL_PRIOR_REPORTS if all_sql else PRIOR_REPORTS,
                binarySha256=start, serverVersion=160015, postgresSha256=digest(bins / "postgres"),
                driverSha256=digest(Path(__file__)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--all-sql", action="store_true", help="check every catalog name in all four SQL forms")
    opts = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(opts.binary.resolve(), opts.local_bin.resolve(), Path(tmp) / "schema.json",
                     opts.prior_binary, opts.all_sql)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "whole-row body contexts", result["states"])
