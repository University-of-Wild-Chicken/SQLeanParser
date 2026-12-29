#!/usr/bin/env python3
"""Check named table argument lookup in SQL and PL/pgSQL on PostgreSQL 16.15.

By default check direct contract and executable tiers as well as script
reports. --all replays typed scripts over all 44 names, including the sample.
SQL bodies are registered only. PL/pgSQL first use and DO run on an empty
table with constant application routines in rollback-only transactions.
"""
import argparse
from collections import Counter
from itertools import groupby
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_visible_nominal_rows import inputs
from audit_visible_row_notation import observe
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_nominal_fields_cli import sources
from check_visible_row_bodies_cli import observe_program, verify, wrappers
from check_visible_row_fields_cli import inspect, lookup
from check_visible_scalar_catalog_cli import PATHS
from check_visible_table_expressions_cli import visible_functions
from fixed_scalar_overloads import prior_guard

BASELINE = (Path(__file__).resolve().parents[1] /
            "docs/corpus/typed-coverage-v0.37/2026-12-29-row-lookup/nominal-rows.json")
BASELINE_SHA = "8be8a0ae0ce1a7764b28dab6e8c0019e9522811564e7545a08d4c3085850787b"
PRIOR = "0904e36a51df3fade647bdf968580feff3dd28738a69d914df06290d6473d111"
SAMPLE = ["count", "lag", "lower"]
SOURCES = "4cd83dec2cca5356a29b2848b6daf85b4ed9f5b5ff70071a55fc17c694154a04"
SYNTAX = "88ad6eb531bbf084de6608d47628227de2a54b4c70377627fefcc101c55de898"
NATIVE = {
    "implicit": "4f7e4c1a28eeaf9423b179e85280d514170bed0af49fbb0a4c7472f65a05d845",
    "publicFirst": "bee63a14cb7e54eb35aad3db690175cbc997b569fb5f8b6083dc40679c025d27",
}
BEFORE = {
    "implicit": "39a77feac9547ad8f7473db9cd1a3cd46eedd235a3494df7ae77e2b739372dd4",
    "publicFirst": "8a87a11eb83c85b34cb8b8526be06104dba84382f5ee28de9f8703391d5d292a",
}
ALL_SOURCES = "eef3f928a9d106118333f272ebcdb25d276bae1660698172d9ac94a6b8e3787e"
ALL_SYNTAX = "b5da9762b18d6b8da003ce25cf4650a78fc5dc55188826164adab257a0e3a8fe"
ALL_NATIVE = {
    "implicit": "5cf7d818cef6068fa6837cd77e83dbcc4611b848343b2481f3d87299d0c4c0c5",
    "publicFirst": "e9549933092f8a6d597da635d84f56d2fa1c2fdbaf47d0f8aecd670184f0922f",
}
ALL_BEFORE = {
    "implicit": "0f359ac1a9a415533760aaab7d16d5d2a53745d36bc73a3f4003e462df1e0a89",
    "publicFirst": "046bfd6b2d5f1daf32c04df4f45a38c1b91f9206b70d6797823f10ac8b82150b",
}


def cases(all_names=False):
    require(digest(BASELINE) == BASELINE_SHA, "nominal lookup fixture changed")
    old = json.loads(BASELINE.read_bytes())
    require(old["binarySha256"] == PRIOR and len(old["names"]) == 44 and set(SAMPLE) <= set(old["names"]),
            "wrong nominal lookup predecessor")
    table = old["table"]
    archive = dict(table, name="measurements_archive")
    for name in old["names"] if all_names else SAMPLE:
        _, (_, cast, decl), (_, lower, _), (_, _, competing) = inputs(name)
        yield name, "cast", cast, [table], decl
        yield name, "competingCast", cast, [table], competing
        yield name, "lower", lower, [table], decl
        yield name, "competingLower", lower, [table], competing
    _, query, pair = list(inputs("app_name"))[-1]
    yield "app_name", "shadow", query + "(app_name)", [table], pair
    yield "app_name", "filter", query + " WHERE m.app_name", [table], pair
    for name in ("abs", "to_json", "lag"):
        _, query, (decl, lower) = list(inputs(name))[-1]
        for kind, arg, tables in (("scalar", "integer", [table]),
                                  ("archive", "public.measurements_archive", [table, archive])):
            yield name, kind, query, tables, [decl.replace("public.measurements", arg), lower]


def programs(all_names=False):
    for name, variant, query, tables, definitions in cases(all_names):
        for kind, text in wrappers(query, True):
            yield name, variant, kind, text, tables, definitions


def context(program, search):
    return dict(tables=program[4], routineRegistry=dict(searchPath=search, definitions=program[5]))


def native_query(db, case, path, stock):
    name, variant, query, tables, definitions = case
    if variant == "archive":
        db.execute("CREATE TABLE public.measurements_archive (LIKE public.measurements)")
    identities = sources(db, tables)
    for definition in definitions:
        db.execute(definition)
    relation = tables[-1]["name"]
    argument = 23 if variant == "scalar" else identities[relation]
    oid, = db.execute("""
        SELECT oid FROM pg_catalog.pg_proc
         WHERE pronamespace='public'::regnamespace AND proname=%s AND proargtypes[0]=%s
           AND pronargs=1 AND prorettype=23 AND prokind='f' AND NOT proretset AND provariadic=0""",
                     (name, argument)).fetchone()
    facts = dict(stock)
    if variant != "scalar":
        facts[oid] = dict(name=name, schema="public", searchPath=path, kind="function", stockOid=None,
                          inputs=[f'"public"."{relation}"'], result="integer", variadic=False)
    state, descriptor = observe(db, query)
    if variant in ("archive", "scalar") and name != "to_json":
        require(state == ("42809" if name == "lag" else "42703") and not descriptor, (query, state))
        if name == "lag":
            window, = [f for f in stock.values() if f["name"] == name and f["kind"] == "window"]
            return state, [], [dict(window, qualifier="m")]
        return state, [], []
    if variant == "filter":
        # PostgreSQL cannot store the rejected predicate in a view.
        # Project it after the original target to check both bindings.
        require(state == "42804" and not descriptor, (query, state))
        query = query.partition(" WHERE ")[0].replace(" AS v FROM", " AS v, m.app_name FROM")
        descriptor = [("v", 25), ("app_name", 23)]
        require(observe(db, query) == ("00000", descriptor), query)
    else:
        require(state == "00000" and descriptor == [("v", 25)], (query, state, descriptor))
    functions = visible_functions(db, path)
    calls, fields, _, variables = inspect(db, query, descriptor, functions, facts, identities["measurements"])
    if variant == "shadow":
        require(not fields and variables == [(1, 23)], (query, fields, variables))
    elif variant in ("archive", "scalar"):
        require(len(fields) == 1 and fields[0]["stockOid"] == 3176, (query, fields))
    else:
        require(fields == [dict(facts[oid], qualifier="m")] * len(descriptor), (query, fields))
    if variant in ("cast", "competingCast"):
        require(not calls, (query, calls))
    else:
        schema = "pg_catalog" if variant == "lower" else path[0]
        require(len(calls) == 1 and calls[0]["name"] == "lower" and calls[0]["schema"] == schema
                and calls[0]["inputs"] == ["text"] and calls[0]["result"] == "text", (query, calls))
        # A stock call with no competing scalar signature has no separate
        # visible-routine entry, even when the row function is named lower.
        if variant == "lower":
            calls = []
    return state, calls, fields


def native(db, path, items, canonical, all_names):
    stock = lookup(db)
    bindings, checks = {}, []
    groups = groupby(zip(items, canonical, strict=True), key=lambda pair: pair[0][:2])
    for case, (key, group) in zip(cases(all_names), groups, strict=True):
        require(case[:2] == key, key)
        with db.transaction(force_rollback=True):
            observation = native_query(db, case, path, stock)
            bindings[key] = observation
            state = observation[0]
            for (_, _, kind, text, _, _), rendered in group:
                expected = ("00000", state) if kind.startswith("plpgsql") else (state, None)
                for sql in (text, rendered):
                    result = observe_program(db, kind, sql)
                    require(result == expected, (key, kind, sql, expected, result))
                    checks.append(result)
    return bindings, fingerprint([list(bindings.items()), checks])


def reason(name, variant):
    if variant == "scalar":
        return None
    if variant in ("cast", "competingCast") or (variant == "lower" and name != "lower"):
        return "whole_row_function"
    return "function_signature"


def predecessor(code, kind, actual):
    static, contract, _ = actual
    if code is None:
        # Scalar-only controls must retain the previously decided judgment.
        return actual
    if code == "function_signature":
        return prior_guard(kind, static)
    message = "A missing qualified scalar column may denote PostgreSQL function-on-row notation"
    diagnostic = dict(code=code, message=message)
    profile = "sqlean-pg16-plpgsql-block-v0.1" if kind == "do" else "sqlean-pg16-routine-body-v0.1"
    body = dict(assurance="declarative", profile=profile, status="unsupported", evidence="none", diagnostic=diagnostic)
    if kind.startswith("plpgsql"):
        registration = contract["creationAssurance"]
        body["stage"] = "plpgsql-body"
        return (dict(registration, bodyAssurance=body), dict(body, creationAssurance=registration),
                dict(body, assurance="executable", creationAssurance=dict(registration, assurance="executable")))
    script = dict(body, inlineCompilation=static["inlineCompilation"]) if kind == "do" else body
    return script, body, dict(body, assurance="executable")


def body_contract(static):
    # In the typed script PL/pgSQL registration and inline compilation
    # are separate from the check of the SQL expression within the body.
    creation = static.copy()
    if "bodyAssurance" in creation:
        body = creation.pop("bodyAssurance")
        return dict(body, creationAssurance=creation)
    creation.pop("inlineCompilation", None)
    return creation


def replay(binary, snapshot, mode, items, all_names, prior=False):
    schema = dict(statementContexts=[context(p, PATHS[mode]) for p in items])
    rows = typed(binary, snapshot, [p[3] for p in items], schema)
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == (ALL_SYNTAX if all_names else SYNTAX),
            (mode, "syntax or canonical SQL changed"))
    canonical = [r["canonical"] for r in rows]
    printed = typed(binary, snapshot, canonical, schema)
    before, after, records = [], [], []
    for item, source, rendered in zip(items, rows, printed, strict=True):
        name, variant, kind, text, _, _ = item
        require(source["source"] == text and rendered["source"] == source["canonical"].removesuffix(";")
                and source["ast"] == rendered["ast"] and source["canonical"] == rendered["canonical"],
                ("syntax round trip", text))
        if not all_names:
            snapshot.write_text(json.dumps(context(item, PATHS[mode])))
        old, now = [], []
        for row, sql in ((source, text), (rendered, source["canonical"])):
            if all_names:
                contract, checked = body_contract(row["static"]), None
            else:
                contract = direct(binary, snapshot, sql, "contract")
                checked = direct(binary, snapshot, sql, "checked")
            actual = row["static"], contract, checked
            previous = predecessor(reason(name, variant), kind, actual)
            if prior:
                require(previous[0] == actual[0] and (all_names or previous == actual), ("prior drift", sql, actual))
            old.append(previous)
            now.append(actual)
            records.append(((name, variant), kind, row, contract, checked))
        require(now[0][1:] == now[1][1:], ("assurance round trip", text, now))
        before.append([pair[0] for pair in old] if all_names else old)
        after.append([pair[0] for pair in now] if all_names else now)
    before_sha = fingerprint(before)
    require(before_sha == (ALL_BEFORE if all_names else BEFORE)[mode], ("prior reports", mode, before_sha))
    return canonical, records, fingerprint(after)


def run(binary, bins, snapshot, prior_binary=None, all_names=False):
    start = digest(binary)
    require(not prior_binary or digest(prior_binary) == PRIOR, "unexpected predecessor")
    items = list(programs(all_names))
    population = {fingerprint(p[3:]) for p in items}
    sample = {fingerprint(p[3:]) for p in programs()}
    require(len(items) == len(population) == (1656 if all_names else 180)
            and len(sample) == 180 and sample <= population and fingerprint(list(programs())) == SOURCES
            and fingerprint(items) == (ALL_SOURCES if all_names else SOURCES), "body population changed")
    states, stages, reasons = Counter(), Counter(), Counter()
    resolved, retained = Counter(), Counter()
    profiles = {}
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "PostgreSQL 16.15 with body validation required")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        for mode, search in PATHS.items():
            canonical, records, reports = replay(binary, snapshot, mode, items, all_names)
            if prior_binary:
                require(replay(prior_binary, snapshot, mode, items, all_names, prior=True)[0] == canonical,
                        (mode, "predecessor rendered SQL changed"))
            db.execute("SET LOCAL search_path TO " + ", ".join(search))
            path = ["pg_catalog", "public"] if mode == "implicit" else search
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,)
                    and db.execute("SELECT count(*) FROM public.measurements").fetchone() == (0,),
                    "unexpected table or routine path")
            observations, native_sha = native(db, path, items, canonical, all_names)
            require(native_sha == (ALL_NATIVE if all_names else NATIVE)[mode], (mode, native_sha))
            for key, kind, row, contract, checked in records:
                verify(kind, observations[key], row, contract, checked)
            transitions = Counter()
            for name, variant, kind, *_ in items:
                state = observations[name, variant][0]
                states[state] += 1
                stages[kind + "/" + state] += 1
                code = reason(name, variant)
                if code:
                    reasons[code] += 1
                    resolved[state] += 1
                else:
                    retained[state] += 1
                transitions[(code or "retained") + "/" + state] += 1
            profiles[mode] = dict(searchPath=path, transitions=transitions, nativeSha256=native_sha,
                                  reportsSha256=reports, priorReportsSha256=(ALL_BEFORE if all_names else BEFORE)[mode])
    require(digest(binary) == start and (not prior_binary or digest(prior_binary) == PRIOR), "parser changed")
    require(retained == {"00000": 18, "42703": 18, "42809": 18}
            and resolved == {"00000": 3204 if all_names else 252, "42703": 18, "42809": 18, "42804": 18}
            and reasons == {"whole_row_function": 2358 if all_names else 144,
                            "function_signature": 900 if all_names else 162}, (retained, resolved, reasons))
    total = len(items) * len(PATHS)
    return dict(programs=len(items), contexts=total, allNames=all_names, exactNames=44 if all_names else len(SAMPLE),
                sharedContexts=len(sample) * len(PATHS), sharedProgramsSha256=SOURCES, profiles=profiles,
                states=states, stages=stages, priorDeferred=sum(reasons.values()), priorReasons=reasons,
                resolvedValid=resolved["00000"], resolvedInvalid=sum(resolved.values()) - resolved["00000"],
                retainedValid=retained["00000"], retainedInvalid=sum(retained.values()) - retained["00000"],
                deferred=0, typedChecks=2 * total, nativeChecks=2 * total,
                assuranceChecks=0 if all_names else 4 * total,
                sourcesSha256=fingerprint(items), syntaxSha256=ALL_SYNTAX if all_names else SYNTAX,
                baselineSha256=BASELINE_SHA, priorBinarySha256=PRIOR, binarySha256=start,
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--all", action="store_true", help="Check all nominal names via typed scripts")
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args.binary.resolve(), args.local_bin.resolve(), Path(folder) / "schema.json",
                     args.prior_binary, args.all)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "nominal body contexts", result["states"])
