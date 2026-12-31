#!/usr/bin/env python3
"""Check explicit table-row calls in SQL and PL/pgSQL bodies on PostgreSQL 16.15.

Exercise both function qualification and star notation. Validate SQL at
creation, PL/pgSQL routines at creation and first use, and DO inline. Only
the fixed cases below are installed, on an empty table in rolled-back transactions.
"""
import argparse
from collections import Counter
from itertools import groupby
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_visible_composite_calls import FORMS, programs
from audit_visible_composite_names import projection_names
from audit_visible_row_notation import observe
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_nominal_bodies_cli import body_contract, native_query
from check_visible_nominal_fields_cli import sources
from check_visible_row_bodies_cli import observe_program, verify, wrappers
from check_visible_row_fields_cli import lookup
from check_visible_scalar_catalog_cli import PATHS
from check_visible_table_expressions_cli import table_snapshot

PRIOR = "8be8ba8f1f4232982c765a9e75edfa855ba3fbd0569271c339ff99bf508e7c02"
SOURCES = "75deee004c0eb043720ee024979c6a773084400da3a2d51e2edb61f47b9365c1"
SYNTAX = "d3edb9d063db5d42ef4687123df9b36a71c2eeeadf7bdfab88a2087f5ac5b085"
BEFORE = "adf0bb6b6cde7e45c8a07f750d7dc33b91a1f82f6ef8886b85307704ab0d23e7"
NATIVE = {
    "implicit": "3c5b1de57080ad77bfcef9db64360aeb0043465e4a28fff4672edb1bba0a60cc",
    "publicFirst": "0dc317efedeae138e1cf4791638da1a17ccf6d2dc1940d864b2eb2f9ee9dc60a",
}


def cases():
    for form in FORMS:
        for name, variant in (("count", "cast"), ("lag", "lower"), ("lower", "competingLower"),
                              ("app_name", "filter"), ("f_call", "ambiguous")):
            field, cast, lower, competing = programs(name, form)
            if variant == "ambiguous":
                _, sql, definitions = cast
                definitions = [definitions[0].replace("public.measurements)", f"public.measurements, {t} DEFAULT NULL)")
                               for t in ("integer", "bigint")]
            elif variant == "filter":
                _, sql, definitions = competing
                predicate = field[1].removeprefix("SELECT ").partition(" AS v FROM")[0]
                sql += " WHERE " + predicate
            else:
                _, sql, definitions = {"cast": cast, "lower": lower, "competingLower": competing}[variant]
            yield form, variant, name, sql, definitions


def native_query_calls(db, path, table, stock, case):
    form, variant, name, sql, definitions = case
    namespace, argument = FORMS[form]
    syntax = dict(argument="star" if argument == "m.*" else "row", callSchema=namespace.rstrip(".") or None)
    if variant == "ambiguous":
        for ddl in definitions:
            db.execute(ddl)
        row_oid = sources(db, [table])["measurements"]
        candidates = db.execute("""
            SELECT proargtypes::oid[] FROM pg_catalog.pg_proc
             WHERE pronamespace='public'::regnamespace AND proname=%s AND prokind='f'
               AND pronargs=2 AND pronargdefaults=1 AND prorettype=23 ORDER BY proargtypes[1]""", (name,)).fetchall()
        require(candidates == [([row_oid, 20],), ([row_oid, 23],)] and observe(db, sql) == ("42725", []),
                (sql, candidates))
        field = dict(name=name, qualifier="m", schema="public", searchPath=path, kind="ambiguous",
                     inputs=['"public"."measurements"'], candidates=len(candidates), **syntax)
        return "42725", [], [field]

    # The rejected WHERE repeats the projected function. Use the unfiltered
    # view to inspect its exact declaration and whole-row variable in pg_rewrite.
    target, _, predicate = sql.partition(" WHERE ")
    item = name, "competingLower" if predicate else variant, target, [table], definitions
    state, calls, fields = native_query(db, item, path, stock)
    require(state == "00000" and len(fields) == 1, item)
    if predicate:
        require(target.startswith("SELECT lower(" + predicate + "::text)")
                and observe(db, sql) == ("42804", []), sql)
        state = "42804"
    return state, calls, [dict(fields[0], **syntax)] * (2 if predicate else 1)


def native(db, path, table, items, rendered):
    stock = lookup(db)
    observations, checks = {}, []
    groups = groupby(zip(items, rendered, strict=True), key=lambda pair: pair[0][:2])
    for case, (key, group) in zip(cases(), groups, strict=True):
        require(key == case[:2], case)
        with db.transaction(force_rollback=True):
            observations[key] = native_query_calls(db, path, table, stock, case)
            state = observations[key][0]
            for (_, _, kind, text, _), canonical in group:
                expected = ("00000", state) if kind.startswith("plpgsql") else (state, None)
                for sql in (text, canonical):
                    result = observe_program(db, kind, sql)
                    require(result == expected, (key, kind, sql, expected, result))
                    checks.append(result)
    return observations, fingerprint([list(observations.items()), checks])


def replay(binary, snapshot, items, table, search):
    contexts = [dict(tables=[table], routineRegistry=dict(searchPath=search, definitions=ddl))
                for _, _, _, _, ddl in items]
    schema = dict(statementContexts=contexts)
    rows = typed(binary, snapshot, [p[3] for p in items], schema)
    rendered = typed(binary, snapshot, [r["canonical"] for r in rows], schema)
    for (_, _, _, sql, _), a, b in zip(items, rows, rendered, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], ("round trip", sql))
    return rows, rendered, contexts


def reason(form, variant):
    if variant in ("competingLower", "filter"):
        return "function_signature"
    return "pg_scalar_operands" if FORMS[form][1] == "m.*" else "whole_row_reference"


def predecessor(binary, snapshot, items, table, mode):
    rows, rendered, _ = replay(binary, snapshot, items, table, PATHS[mode])
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "previous body syntax changed")
    for (form, variant, _, text, _), a, b in zip(items, rows, rendered, strict=True):
        for row in (a, b):
            old = body_contract(row["static"])
            require(old["status"] == "unsupported" and old["diagnostic"]["code"] == reason(form, variant),
                    ("previous decision", text, old))
    return fingerprint([(a["static"], b["static"]) for a, b in zip(rows, rendered, strict=True)])


def run(binary, bins, snapshot, prior_binary):
    start = digest(binary)
    require(not prior_binary or digest(prior_binary) == PRIOR, "unexpected predecessor")
    table = projection_names()[0]["table"]
    items = [(form, variant, kind, sql, ddl) for form, variant, _, query, ddl in cases()
             for kind, sql in wrappers(query, True)]
    require(len(items) == len({p[3] for p in items}) == 180 and fingerprint([table, items]) == SOURCES,
            "reviewed body cases changed")
    states, stages, reasons = Counter(), Counter(), Counter()
    profiles = {}
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "PostgreSQL 16.15 with body validation required")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        for mode, search in PATHS.items():
            db.execute("SET LOCAL search_path TO " + ", ".join(search))
            path = ["pg_catalog", "public"] if mode == "implicit" else search
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,)
                    and table_snapshot(db) == table
                    and db.execute("SELECT count(*) FROM measurements").fetchone() == (0,),
                    "unexpected source relation or search path")
            rows, printed, contexts = replay(binary, snapshot, items, table, search)
            require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "body syntax changed")
            if prior_binary:
                require(predecessor(prior_binary, snapshot, items, table, mode) == BEFORE,
                        (mode, "prior reports changed"))
            observations, native_sha = native(db, path, table, items, [r["canonical"] for r in rows])
            require(native_sha == NATIVE[mode], (mode, "native observations changed"))
            transitions, reports = Counter(), []
            for item, a, b, context in zip(items, rows, printed, contexts, strict=True):
                form, variant, kind, text, _ = item
                observation = observations[form, variant]
                snapshot.write_text(json.dumps(context))
                pair = []
                for row, sql in ((a, text), (b, a["canonical"])):
                    contract = direct(binary, snapshot, sql, "contract")
                    checked = direct(binary, snapshot, sql, "checked")
                    verify(kind, observation, row, contract, checked)
                    reports.append((row["static"], contract, checked))
                    pair.append((contract, checked))
                require(pair[0] == pair[1], ("assurance round trip", text))
                code, state = reason(form, variant), observation[0]
                reasons[code] += 1
                states[state] += 1
                stages[kind + "/" + state] += 1
                transitions[code + "/" + state] += 1
            profiles[mode] = dict(searchPath=path, transitions=transitions, nativeSha256=native_sha,
                                  reportsSha256=fingerprint(reports), priorReportsSha256=BEFORE)
    require(digest(binary) == start and (not prior_binary or digest(prior_binary) == PRIOR), "parser changed")
    require(states == {"00000": 216, "42725": 72, "42804": 72} and
            reasons == {"function_signature": 144, "pg_scalar_operands": 108, "whole_row_reference": 108},
            (states, reasons))
    total = len(items) * len(PATHS)
    return dict(programs=len(items), contexts=total, profiles=profiles, states=states, stages=stages,
                priorDeferred=total, priorReasons=reasons, resolvedValid=states["00000"],
                resolvedInvalid=total - states["00000"], deferred=0,
                typedChecks=2 * total, nativeChecks=2 * total, assuranceChecks=4 * total,
                sourcesSha256=SOURCES, syntaxSha256=SYNTAX, priorBinarySha256=PRIOR, binarySha256=start,
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary.resolve(), args.local_bin.resolve(), Path(tmp) / "schema.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "explicit row call body contexts", report["states"])
