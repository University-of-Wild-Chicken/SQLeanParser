#!/usr/bin/env python3
"""Replay whole-row projections with derived rows and empty routine registries.

Compare both parsers on the same source and canonical SQL. In a private
PostgreSQL 16.15 cluster, describe each spelling and inspect temporary views
of the successful projections. No expression under test is executed.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_visible_row_notation import NAMES, inventory, observe, outcome
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_row_fields_cli import PRIOR, inspect, lookup
from check_visible_scalar_catalog_cli import PATHS
from check_visible_table_expressions_cli import cases, table_snapshot, visible_functions

SYSTEM = ["ctid", "tableoid", "xmin", "xmax", "cmin", "cmax"]
VALUES = "(VALUES (1, true, 'a')) AS m(i,flag,label)"
TABLE = "measurements AS m"
PROJECTIONS = {"valuesLower": (VALUES, True), "tableCast": (TABLE, False), "tableLower": (TABLE, True)}
SAMPLE = ["ctid", "tableoid", "abs", "to_json", "record_out", "concat", "count", "any_value",
          "array_agg", "first_value", "mode", "rank"]


def query(name, source, lower):
    cast = 'm."' + name.replace('"', '""') + '"::text'
    term = f"lower({cast})" if lower else cast
    return f"SELECT {term} AS v FROM {source}"


def replay(binary, snapshot, schema, queries):
    rows = typed(binary, snapshot, queries, schema)
    canonical = [row["canonical"] for row in rows]
    require(len(set(canonical)) == len(queries), "merged canonical projections")
    rendered = typed(binary, snapshot, canonical, schema)
    for sql, a, b in zip(queries, rows, rendered, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical", "static")), (sql, a, b))
    syntax = fingerprint([(r["ast"], r["canonical"]) for r in rows])
    return canonical, syntax, [r["static"] for r in rows]


def native(db, path, names, queries, facts, ordinary, lower):
    functions = visible_functions(db, path)
    by_name = {f["name"]: dict(f, qualifier="m") for f in facts.values()}
    row_oid, system = None, {}
    if ordinary:
        row_oid, = db.execute("SELECT 'public.measurements'::regtype::oid").fetchone()
        require(db.execute("SELECT 'lower(text)'::regprocedure::oid").fetchone() == (870,),
                "unexpected stock lower(text)")
        system = {n: (i, t) for n, i, t in db.execute("""
            SELECT attname, attnum, atttypid FROM pg_catalog.pg_attribute
             WHERE attrelid='public.measurements'::regclass AND attnum<0 AND NOT attisdropped""")}
        require(system.keys() == set(SYSTEM), system)
    result = {}
    for name, sql in zip(names, queries, strict=True):
        state, fields = observe(db, sql)
        calls, rows, columns = [], [], []
        fact = by_name.get(name)
        if state == "00000":
            calls, rows, columns, variables = inspect(db, sql, fields, functions, facts, row_oid)
            require(columns == [("v", 25, "default")] and
                    [f["name"] for f in calls] == (["lower"] if lower else []), (sql, columns, calls))
            if ordinary and lower:
                require(calls[0]["stockOid"] == 870, (sql, calls))
            if name in system:
                require(not rows and variables == [system[name]], (sql, rows, variables))
            else:
                # inspect checks the nominal row OID and normalizes it to
                # a symbolic name. Anonymous VALUES rows retain RECORDOID.
                require(rows == [fact] and len(variables) == 1 and variables[0][0] == 0
                        and (isinstance(variables[0][1], str) if ordinary else variables[0][1] == 2249),
                        (sql, rows, variables))
        elif state == "42809":
            # Rejections have no view tree. The pinned stock catalog has a
            # single matching unary declaration for each of these names.
            require(not fields and fact and fact["kind"] in ("window", "ordered", "hypothetical"), sql)
            rows = [fact]
        else:
            require(state == "42703" and not fields and not fact and name not in system, (sql, state))
        result[name] = dict(state=state, fields=fields, calls=calls, rowFields=rows, columns=columns)
    return result


def classify(report, observation, competing):
    decision = outcome(report, observation["state"], observation["fields"])
    if decision in ("deferred", "different"):
        return decision
    rows = observation["rowFields"]
    # The ordinary stock checker still resolves lower(text) in the empty
    # registry. Only competing application names appear in visibleRoutines.
    if report.get("visibleRoutines") != (observation["calls"] if competing else []):
        return "different"
    if (report.get("visibleRowFields") != rows if rows else "visibleRowFields" in report):
        return "different"
    if decision == "accepted":
        # DESCRIBE supplies the name and type. The checker conservatively
        # marks the result nullable, and the view supplies the collation.
        if (report.get("typePrecision") != "exact"
                or report["outputColumns"] != [dict(name="v", type="text", nullable=True)]
                or report.get("outputCollations") != [c for _, _, c in observation["columns"]]):
            return "different"
    elif "outputColumns" in report or "outputCollations" in report:
        return "different"
    return decision


def assurance(binary, snapshot, names, queries, canonical, reports):
    # Sample every row routine kind, variadic and polymorphic calls, missing
    # names and system attributes on both spellings of every projection.
    results = {}
    for name, sql, text, report in zip(names, queries, canonical, reports, strict=True):
        if name not in SAMPLE:
            continue
        if report["status"] == "valid":
            expected = dict(report, assurance="executable", status="checked",
                            evidence="checker-acceptance", typePrecision="family")
        else:
            expected = dict(report, assurance="executable", status="rejected")
        for spelling in (sql, text):
            contract = direct(binary, snapshot, spelling, "contract")
            checked = direct(binary, snapshot, spelling, "checked")
            require(contract == report and checked == expected, (spelling, report, contract, checked))
        results[name] = (contract, checked)
    require(results.keys() == set(SAMPLE), "incomplete assurance sample")
    return fingerprint(results)


def check_path(opts, db, snapshot, mode, schema, names, queries, facts, lower):
    search = schema["routineRegistry"]["searchPath"]
    db.execute("SET LOCAL search_path TO " + ", ".join(search))
    path = ["pg_catalog", "public"] if mode == "implicit" else search
    require(db.execute("SELECT pg_catalog.current_schemas(true)").fetchone() == (path,), path)
    ordinary = bool(schema["tables"])
    if ordinary:
        require([table_snapshot(db)] == schema["tables"], "unexpected measurements table")
    canonical, syntax, after = replay(opts.binary, snapshot, schema, queries)
    earlier, old_syntax, before = replay(opts.prior_binary, snapshot, schema, queries)
    require((canonical, syntax) == (earlier, old_syntax), (mode, "syntax changed"))
    checked = assurance(opts.binary, snapshot, names, queries, canonical, after)
    observed = native(db, path, names, queries, facts, ordinary, lower)
    require(observed == native(db, path, names, canonical, facts, ordinary, lower),
            (mode, "native canonical mismatch"))

    states, prior, current, transitions = Counter(), Counter(), Counter(), Counter()
    kinds, diagnostics = Counter(), Counter()
    subsets = {"stock": Counter(), "system": Counter()}
    differences, deferred = [], []
    for name, old, new in zip(names, before, after, strict=True):
        obs = observed[name]
        state = obs["state"]
        was = outcome(old, state, obs["fields"])
        now = classify(new, obs, bool(schema["routineRegistry"]["definitions"]))
        states[state] += 1
        prior[state + "/" + was] += 1
        current[state + "/" + now] += 1
        transitions[was + "/" + now] += 1
        kinds.update(f["kind"] for f in obs["rowFields"])
        subsets["system" if name in SYSTEM else "stock"][state + "/" + now] += 1
        if was == "deferred":
            diagnostics[old["diagnostic"]["code"]] += 1
        if now == "deferred":
            deferred.append(name)
        if "different" in (was, now) or (was != "deferred" and now != was):
            differences.append(dict(name=name, native=obs, prior=old, current=new))
    require(states == {"00000": 37 if ordinary else 31, "42703": 2654 if ordinary else 2660, "42809": 9},
            (mode, states))
    return dict(searchPath=search, effectivePath=path, nativeStates=states, outcomes=current,
                priorOutcomes=prior, priorDeferrals=diagnostics, transitions=transitions,
                fieldKinds=kinds, subsets=subsets, deferred=deferred, differences=differences,
                syntaxSha256=syntax, nativeSha256=fingerprint(observed), reportsSha256=fingerprint(after),
                priorReportsSha256=fingerprint(before), assuranceSha256=checked)


def projection(opts, key):
    source, lower = PROJECTIONS[key]
    definitions, table, _ = cases()
    tables = [] if source == VALUES else [table]
    if tables:
        definitions = []
    with TemporaryDirectory() as tmp, local_cluster(opts.local_bin) as db, db.transaction(force_rollback=True):
        names = inventory(db) + SYSTEM
        require(len(set(names)) == 2700, "overlapping source names")
        queries = [query(n, source, lower) for n in names]
        facts = lookup(db)
        if tables:
            db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        for ddl in definitions:
            db.execute(ddl)
        profiles = {}
        for mode, search in PATHS.items():
            schema = dict(tables=tables, routineRegistry=dict(searchPath=search, definitions=definitions))
            p = check_path(opts, db, Path(tmp) / "schema.json", mode, schema, names, queries, facts, lower)
            profiles[mode] = p
            print(key, mode, dict(p["outcomes"]), dict(p["transitions"]), flush=True)
    return dict(source=source, lower=lower, tables=tables, registryDefinitions=definitions,
                programs=len(names), contexts=len(names) * len(PATHS), sourcesSha256=fingerprint(queries),
                profiles=profiles)


def audit(opts):
    parser = digest(opts.binary)
    server = digest(opts.local_bin / "postgres")
    require(digest(opts.prior_binary) == PRIOR, "unexpected predecessor")
    with ProcessPoolExecutor(max_workers=opts.jobs) as pool:
        work = {k: pool.submit(projection, opts, k) for k in PROJECTIONS}
        projections = {k: job.result() for k, job in work.items()}
    require(digest(opts.binary) == parser and digest(opts.prior_binary) == PRIOR
            and digest(opts.local_bin / "postgres") == server, "executable changed")
    profiles = [(key, mode, p) for key, result in projections.items() for mode, p in result["profiles"].items()]
    programs = sum(r["programs"] for r in projections.values())
    contexts = sum(r["contexts"] for r in projections.values())
    states = sum((p["nativeStates"] for _, _, p in profiles), Counter())
    transitions = sum((p["transitions"] for _, _, p in profiles), Counter())
    prior = sum(sum(p["priorDeferrals"].values()) for _, _, p in profiles)
    deferred = sum(len(p["deferred"]) for _, _, p in profiles)
    differences = sum(len(p["differences"]) for _, _, p in profiles)
    hashes = {k: fingerprint([(key, mode, p[k]) for key, mode, p in profiles])
              for k in ("syntaxSha256", "nativeSha256", "priorReportsSha256", "reportsSha256", "assuranceSha256")}
    return dict(programs=programs, contexts=contexts, stockNames=2694, namesSha256=NAMES, systemNames=SYSTEM,
                projections=projections, states=states, transitions=transitions, priorDeferred=prior,
                priorDecided=contexts - prior, resolvedValid=transitions["deferred/accepted"],
                resolvedInvalid=transitions["deferred/rejected"], retainedValid=transitions["accepted/accepted"],
                retainedInvalid=transitions["rejected/rejected"], deferred=deferred, differences=differences,
                typedChecks=2 * contexts, priorTypedChecks=2 * contexts, nativeChecks=2 * contexts,
                assuranceSample=SAMPLE, assuranceChecks=4 * len(profiles) * len(SAMPLE),
                viewChecks=2 * states["00000"], binarySha256=parser, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), postgresSha256=server, serverVersion=160015,
                sourcesSha256=fingerprint({k: p["sourcesSha256"] for k, p in projections.items()}), **hashes)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--prior-binary", type=Path, required=True)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--report-json", type=Path, required=True)
    cli.add_argument("--jobs", type=int, choices=range(1, len(PROJECTIONS) + 1), default=1)
    args = cli.parse_args()
    args.local_bin = args.local_bin.resolve()
    report = audit(args)
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "contexts,", report["deferred"], "deferred,", report["differences"], "differences")
    require(not report["differences"] and not report["deferred"], "incomplete row projection comparison")
