#!/usr/bin/env python3
"""Measure whole-row lookup in a competing visible scalar call.

For every distinct pg_catalog routine spelling, try accessing it as a
field of one table alias, then pass the result through a cast to lower.
A field spelling can resolve to a routine on the entire row. Never
execute the expressions. Keep deferrals distinct from SQL errors.
"""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PATHS
from check_visible_table_expressions_cli import cases, table_snapshot


NAMES = "5a0586faf04958408869a86621922d6f3bdb37c42a8d702f088d37d976483813"


def inventory(db):
    names = [row[0] for row in db.execute("""
        SELECT DISTINCT proname::text COLLATE "C"
          FROM pg_catalog.pg_proc
         WHERE pronamespace = 'pg_catalog'::regnamespace
         ORDER BY 1""")]
    require(len(names) == 2694 and fingerprint(names) == NAMES, "unexpected PostgreSQL 16.15 names")
    return names


def outcome(row, state, columns):
    status = row["status"]
    if status == "unsupported":
        return "deferred"
    if status == "valid":
        outputs = [(c["name"], c["type"]) for c in row["outputColumns"]]
        if state == "00000" and columns == [("v", 25)] and outputs == [("v", "text")]:
            return "accepted"
    if status == "invalid" and state != "00000" and row["diagnostic"]["code"] == "postgresql." + state:
        return "rejected"
    return "different"


def observe(db, sql):
    with db.transaction(force_rollback=True):
        return describe(db, sql)


def row_candidates(db, names, queries, profiles):
    # The fresh table has a nominal composite type, no inheritance and no
    # application casts. Look at every kind of system routine, including
    # aggregates and windows. A scalar-only inventory would miss twelve
    # aggregates, four windows and several polymorphic inputs.
    records = db.execute("""
        SELECT p.proname::text, p.oid, p.prokind, a.aggkind, p.proretset,
               p.proargtypes::oid[], p.prorettype, p.pronargdefaults, p.provariadic
          FROM pg_catalog.pg_proc p
          LEFT JOIN pg_catalog.pg_aggregate a ON a.aggfnoid = p.oid
         WHERE p.pronamespace = 'pg_catalog'::regnamespace
         ORDER BY p.oid""").fetchall()
    require(len(records) == 3286 and {r[0] for r in records} == set(names), "system routines changed")
    # record, any, anyelement, anynonarray, anycompatible, anycompatiblenonarray
    accepts_row = {2249, 2276, 2283, 2776, 5077, 5079}
    choices = {}
    for name, oid, kind, aggregate, many, args, result, defaults, variadic in records:
        if not 1 <= len(args) <= 1 + defaults:
            continue
        first = variadic if len(args) == 1 and variadic else args[0]
        if first in accepts_row:
            require(not many and name not in choices, ("unexpected candidate", name, oid))
            choices[name] = dict(oid=oid, kind=kind, aggregate=aggregate, effectiveInput=first,
                                 declaredResult=result, variadic=variadic)

    sql = dict(zip(names, queries, strict=True))
    row_type, = db.execute("SELECT 'public.measurements'::regtype::oid").fetchone()
    for mode, path in PATHS.items():
        db.execute("SET LOCAL search_path = " + ", ".join(path))
        outer, = db.execute("SELECT 'lower(text)'::regprocedure::oid").fetchone()
        classified = profiles[mode]["otherThanMissingColumn"]
        require(set(classified) == {"00000", "42809"} and
                set(choices) == set(classified["00000"] + classified["42809"]), (mode, classified))
        for name, fact in choices.items():
            wrong = fact["kind"] == "w" or fact["aggregate"] in ("o", "h")
            require(wrong == (name in classified["42809"]), (name, fact))
            if wrong:
                continue
            # Verify that the resolved argument is the whole table row,
            # including when an aggregate is below the outer scalar call.
            with db.transaction(force_rollback=True):
                db.execute("CREATE TEMP VIEW bound_row AS " + sql[name])
                tree, = db.execute("""
                    SELECT ev_action::text FROM pg_catalog.pg_rewrite
                     WHERE ev_class = 'pg_temp.bound_row'::regclass AND rulename = '_RETURN'""").fetchone()
                target = tree.rpartition(":targetList ")[2].partition(":override")[0]
                calls = [int(x) for x in re.findall(r":(?:funcid|aggfnoid) (\d+)", target)]
                require(calls == [outer, fact["oid"]] and f":varattno 0 :vartype {row_type} " in target
                        and (":hasAggs true" in tree) == (fact["kind"] == "a"), (mode, name, calls))
    return dict(stockSignatures=len(records), stockSha256=fingerprint(records), candidates=choices,
                viewChecks=sum(len(p["otherThanMissingColumn"]["00000"]) for p in profiles.values()))


def check_path(db, mode, search, schema, names, queries, binary, snapshot):
    db.execute("SET LOCAL search_path = " + ", ".join(search))
    path = ["pg_catalog", "public"] if mode == "implicit" else search
    require(db.execute("SELECT pg_catalog.current_schemas(true)").fetchone() == (path,), path)
    schema["routineRegistry"]["searchPath"] = search
    rows = typed(binary, snapshot, queries, schema)
    canonical = [r["canonical"] for r in rows]
    printed = typed(binary, snapshot, canonical, schema)
    require(len(set(canonical)) == len(names), "canonical names merged")
    native, statuses, decisions = Counter(), Counter(), Counter()
    classified = defaultdict(list)
    differences, observations = [], []
    for n, sql, text, a, b in zip(names, queries, canonical, rows, printed, strict=True):
        require(a["source"] == sql and b["source"] == text.removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical", "static")), (mode, n, a, b))
        state, columns = observe(db, sql)
        require(observe(db, text) == (state, columns), (mode, n, "changed native description"))
        observations.append((n, state, columns))
        native[state] += 1
        result = outcome(a["static"], state, columns)
        statuses[a["static"]["status"]] += 1
        decisions[state + "/" + result] += 1
        if state != "42703":
            classified[state].append(n)
        if result == "different":
            differences.append(dict(name=n, sql=sql, state=state, columns=columns, report=a["static"]))
    return dict(searchPath=search, effectivePath=path, nativeStates=native, statuses=statuses,
                outcomes=decisions, otherThanMissingColumn=classified, differences=differences,
                nativeSha256=fingerprint(observations), reportsSha256=fingerprint([r["static"] for r in rows]),
                syntaxSha256=fingerprint([(r["ast"], r["canonical"]) for r in rows]))


def audit(binary, bins, snapshot):
    start = digest(binary)
    definitions, table, _ = cases()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "need PostgreSQL 16.15")
        names = inventory(db)
        queries = ['SELECT lower(m."' + n.replace('"', '""') + '"::text) AS v FROM measurements AS m'
                   for n in names]
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        for definition in definitions:
            db.execute(definition)
        require(table_snapshot(db) == table, "unexpected measurements table")
        schema = dict(tables=[table], routineRegistry=dict(definitions=definitions))
        profiles = {mode: check_path(db, mode, path, schema, names, queries, binary, snapshot)
                    for mode, path in PATHS.items()}
        evidence = row_candidates(db, names, queries, profiles)
    require(digest(binary) == start, "executable changed")
    return dict(programs=len(names), contexts=len(names) * len(PATHS), namesSha256=NAMES,
                sourcesSha256=fingerprint(queries), table=table, registryDefinitions=definitions,
                nativeChecks=2 * len(names) * len(PATHS), typedChecks=2 * len(names) * len(PATHS),
                binarySha256=start, postgresSha256=digest(bins / "postgres"), serverVersion=160015,
                driverSha256=digest(Path(__file__)), profiles=profiles, rowLookup=evidence)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = audit(args.binary.resolve(), args.local_bin.resolve(), Path(tmp) / "schema.json")
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    for name, profile in report["profiles"].items():
        print(name, dict(profile["outcomes"]))
        require(not profile["differences"], (name, "whole-row field comparison failed"))
