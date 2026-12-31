#!/usr/bin/env python3
"""Replay application overloads on system columns in SQL and PL/pgSQL.

Seven calls per signature cover both search paths. For each query SQL
definitions are validated at registration, PL/pgSQL definitions at first
use on an empty table and inline blocks during execution. Each probe rolls
back. No user-supplied definitions or programs are installed.
"""
import argparse
from collections import Counter
from itertools import groupby
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_system_applications_cli as matrix
import check_visible_system_call_bodies_cli as stock
from audit_visible_row_notation import observe
from audit_visible_system_applications import PATHS, SIGNATURES
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_nominal_bodies_cli import body_contract
from check_visible_row_bodies_cli import observe_program, wrappers
from check_visible_table_expressions_cli import table_snapshot

PRIOR = "0ca80eedda6a3e8b31d909ea5854b6da95c4873fe364d9af3a44cf27b91f2e30"
SOURCES = "f02f78239321e11c2bb997a472d28394f08024b112d599dac479fe58b328c928"
SYNTAX = "f21c26f6e62c58c3b12ed9a27b456010f2d8ea5024fed5394678bde4cb8db42d"
BEFORE = "a0aba76d718b7c06c6bc810d9746510752e9d043ab3e14d9459c76a32074af0e"
NATIVE = "26afd9cdbff9a1918aa8e0bf155188d7f5a3c20a711215d4def9260bd10c2709"
REASONS = {"whole_row_function": 702, "function_signature": 558}

# Repeat the exact xid and tid programs for their defaulted and variadic
# counterparts. This isolates differences in selection from SQL syntax.
CASES = {
    "tid": ("abs:ctid", "public.sys_score:ctid", "text:ctid", "tid:ctid", "pg_typeof:ctid",
            "public.age:xmin", "age:xmin"),
    "xid": ("abs:xmin", "public.sys_score:xmax", "text:xmax", "age:xmin", "public.age:xmin",
            "pg_typeof:tableoid", "public.abs:ctid"),
    "cid": ("abs:cmin", "public.sys_score:cmax", "text:cmax", "tid:cmin", "pg_catalog.age:xmin",
            "pg_catalog.text:cmin", "public.abs:tableoid"),
    "oid": ("abs:tableoid", "public.sys_score:tableoid", "text:tableoid", "age:tableoid",
            "quote_literal:tableoid", "pg_typeof:tableoid", "public.sys_score:cmin"),
    "regclass": ("abs:tableoid", "public.sys_score:tableoid", "text:tableoid", "quote_literal:tableoid",
                 "pg_typeof:tableoid", "public.quote_literal:tableoid", "public.abs:xmin"),
    "integer": ("abs:tableoid", "public.sys_score:tableoid", "text:tableoid", "age:tableoid",
                "quote_literal:tableoid", "pg_typeof:tableoid", "public.abs:cmax"),
    "anyelement": ("abs:cmin", "public.sys_score:xmin", "text:cmin", "tid:ctid", "quote_literal:xmax",
                   "pg_typeof:tableoid", "public.pg_typeof:tableoid"),
    "anycompatible": ("abs:cmax", "public.sys_score:xmax", "age:xmin", "quote_literal:ctid",
                      "pg_typeof:cmin", "public.quote_literal:ctid", "pg_catalog.abs:cmax"),
}
CASES["xid, integer DEFAULT 1"] = CASES["xid"]
CASES["VARIADIC tid[]"] = CASES["tid"]


def programs(signature):
    for item in CASES[signature]:
        name, attr = item.split(":")
        query = f"SELECT {name}(m.{attr})::text AS v FROM public.measurements AS m"
        for kind, sql in wrappers(query, True):
            yield name, attr, kind, sql


def inventory(table):
    for signature in SIGNATURES:
        definitions = matrix.definitions(signature)
        items = list(programs(signature))
        for search in PATHS:
            yield dict(tables=[table], routineRegistry=dict(searchPath=search, definitions=definitions)), items


def replay(binary, path, batches):
    result, syntax = [], []
    for context, items in batches:
        rows = typed(binary, path, [item[-1] for item in items], context)
        printed = typed(binary, path, [a["canonical"] for a in rows], context)
        syntax.extend((a["ast"], a["canonical"]) for a in rows)
        for (_, _, _, source), a, b in zip(items, rows, printed, strict=True):
            require(a["source"] == source and b["source"] == a["canonical"].removesuffix(";")
                    and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                    and body_contract(a["static"]) == body_contract(b["static"]), ("round trip", source))
        result.append(list(zip(rows, printed, strict=True)))
    require(fingerprint(syntax) == SYNTAX, "application body syntax changed")
    return result


def run(binary, bins, path, prior):
    exe, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    native, reports = [], []
    states, stages, native_stages = Counter(), Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("""
            SELECT current_setting('check_function_bodies'), count(*)
              FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == ("on", 0), "expected fresh PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        batches = list(inventory(table_snapshot(db)))
        require(fingerprint(batches) == SOURCES and len(batches) == 20
                and all(len(items) == len({i[-1] for i in items}) == 63 for _, items in batches)
                and db.execute("SELECT count(*) FROM public.measurements").fetchone() == (0,),
                "unexpected application body inputs")
        if prior:
            old = replay(prior, path, batches)
            before = [(a["static"], b["static"]) for batch in old for a, b in batch]
            bodies = [body_contract(a) for a, _ in before]
            require(fingerprint(before) == BEFORE and all(r["status"] == "unsupported" for r in bodies)
                    and Counter(r["diagnostic"]["code"] for r in bodies) == REASONS, "prior body decisions changed")
        rows = replay(binary, path, batches)
        signatures = [sig for sig in SIGNATURES for _ in PATHS]
        for sig, (context, items), batch in zip(signatures, batches, rows, strict=True):
            path.write_text(json.dumps(context))
            registry = context["routineRegistry"]
            search = registry["searchPath"]
            with db.transaction(force_rollback=True):
                matrix.install(db, sig, registry["definitions"])
                db.execute("SET LOCAL search_path TO " + ", ".join(search))
                effective, = db.execute("SELECT current_schemas(true)").fetchone()
                require(effective == (search if "pg_catalog" in search else ["pg_catalog"] + search), effective)
                for (callee, attr), group in groupby(zip(items, batch, strict=True), key=lambda x: x[0][:2]):
                    # Read the uncast result before a wrapper's ::text hides
                    # the difference between application and stock results.
                    raw = observe(db, f"SELECT {callee}(m.{attr}) AS v FROM public.measurements AS m")
                    native.append(raw)
                    state = raw[0]
                    schema, _, name = callee.rpartition(".")
                    calls = matrix.binding(sig, search, name, attr, schema or None, raw)
                    for (_, _, kind, source), (a, b) in group:
                        target = ("00000", state) if kind.startswith("plpgsql") else (state, None)
                        for row, sql in ((a, source), (b, a["canonical"])):
                            result = observe_program(db, kind, sql)
                            require(result == target, (sig, search, sql, target, result))
                            native.append(result)
                            stage = "do" if kind == "do" else "plpgsql-creation" if result[1] else "sql-creation"
                            native_stages[stage + "/" + result[0]] += 1
                            if result[1]:
                                native_stages["plpgsql-first-use/" + result[1]] += 1
                            doc = direct(binary, path, sql, "contract")
                            checked = direct(binary, path, sql, "checked")
                            stock.verify(row, doc, checked, kind, state, calls, None)
                            reports.append((row["static"], doc, checked))
                        states[state] += 1
                        stages[kind + "/" + state] += 1
    total = sum(states.values())
    require(fingerprint(native) == NATIVE and len(native) == 2 * total + 140 and len(reports) == 2 * total
            and states == {"00000": 954, "42883": 216, "42725": 90}, (states, native_stages))
    require(digest(binary) == exe and digest(bins / "postgres") == pg
            and (not prior or digest(prior) == PRIOR), "executable changed during replay")
    return dict(serverVersion=160015, postgresSha256=pg, driverSha256=digest(Path(__file__)),
                matrixDriverSha256=digest(Path(matrix.__file__)), bodyDriverSha256=digest(Path(stock.__file__)),
                binarySha256=exe, priorBinarySha256=PRIOR, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeSha256=NATIVE, priorReportsSha256=BEFORE, reportsSha256=fingerprint(reports),
                contexts=total, distinctSources=len({i[-1] for _, items in batches for i in items}),
                priorReasons=REASONS, resolvedStates=states, stages=stages, deferred=0, nativeStages=native_stages,
                typedChecks=2 * total, nativeChecks=2 * total, descriptorChecks=140, assuranceChecks=4 * total)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp) / "context.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "system application bodies", report["resolvedStates"])
