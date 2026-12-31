#!/usr/bin/env python3
"""Check unary system-column calls across nine SQL and PL/pgSQL wrappers.

Only pinned scripts reach the server. Each installation rolls back after
SQL validation, PL/pgSQL first use on an empty table or DO execution.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import generate_postgresql_row_stock as stock
import generate_postgresql_system_stock as system
from array_json_overloads import typed_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_nominal_bodies_cli import body_contract
from check_visible_row_bodies_cli import observe_program, verify_registration, wrappers
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_row_calls_cli import TYPES, evidence
from check_visible_table_expressions_cli import table_snapshot

PRIOR = "1c5d4be585e54e21f10d66d9a1a27978ebd56623f087834743bd54e72f0fe204"
SOURCES = "13ecf5972a9a6af6aedf222b9d73b8bc8508adc24311fdd510f41ee8274d0c90"
SYNTAX = "55ad79d3b5055ceaa536efeac2810ae110198dcd7b57602c1b98ab0b9d458e1d"
BEFORE = "4e89e470525b88e7c57c925f2e3adf7bfeac40c63aafbe3fd59bbc82d6637305"
NATIVE_BODIES = "6560645fbc4708f94691850ad991fb26ddfbdeced168a62dd5a85d7943d3a42a"
REASONS = {"system_column": 1002, "aggregate": 54}
NAMES = ("pg_typeof", "quote_nullable", "to_json", "concat", "count", "any_value", "array_agg",
         "any_out", "lag", "mode", "rank", "text", "name", "max", "age", "row_to_json", "lower", "unnest")


def programs():
    for prefix in ("", "pg_catalog."):
        for attr in ("ctid", "xmin", "cmin"):
            for name in NAMES + (TYPES[attr] + "out", TYPES[attr]):
                if name == "age" and attr != "xmin":  # already rejected by the predecessor
                    continue
                query = f"SELECT {prefix}{name}({attr})::text AS v FROM public.measurements AS {attr}"
                if name in ("name", "text"):
                    yield name, attr, bool(prefix), "select", query
                for kind, sql in wrappers(query, True):
                    yield name, attr, bool(prefix), kind, sql


def replay(binary, path, context, items):
    sources = [p[-1] for p in items]
    rows = typed(binary, path, sources, context)
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "system call syntax")
    printed = typed(binary, path, [r["canonical"] for r in rows], context)
    for sql, a, b in zip(sources, rows, printed, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                and body_contract(a["static"]) == body_contract(b["static"]), ("round trip", sql))
    return list(zip(rows, printed, strict=True))


def expected(facts, name, attr, qualified):
    info = evidence(name, attr, qualified)
    fact = facts.get((name, system.SYSTEM[TYPES[attr]]))
    if not fact:
        return "42883", dict(visibleMissing=info)
    info.pop("variadicNotation")
    kind = "function" if fact["kind"] == "scalar" else fact["kind"]
    info.update(schema="pg_catalog", stockOid=fact["oid"] or None, kind=kind, inputOid=fact["input"],
                declaredResultOid=fact["output"], resultOid=fact["result"], variadic=fact["variadic"],
                returnsSet=fact["many"])
    state = "42809" if kind in ("ordered", "hypothetical", "window") else "00000"
    return state, dict(visibleSystemCalls=[info])


def collation(db, sql, name):
    # Wrappers expose no output columns. Inspect the SELECT separately
    # to distinguish the intrinsic C collation of name even after ::text.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW probe AS " + sql)
        result = db.execute("""
            SELECT a.attname, a.atttypid, c.collname FROM pg_catalog.pg_attribute a
              JOIN pg_catalog.pg_collation c ON a.attcollation=c.oid
             WHERE a.attrelid='pg_temp.probe'::regclass AND a.attnum=1""").fetchone()
        require(result == ("v", 25, "C" if name == "name" else "default"), (sql, result))
        return result[2]


def verify(row, doc, checked, kind, state, calls, coll, *, registered=False):
    sql = row["source"]
    visible = {k: v for k, v in doc.items() if k.startswith("visible")}
    require(doc["profile"] == PROFILE and doc["assurance"] == "declarative" and doc["externalConditions"]
            and visible == dict(calls, visibleRoutines=[]), (sql, calls, doc))
    if kind != "select":
        stage = "plpgsql-inline" if kind == "do" else "plpgsql-body" if kind.startswith("plpgsql") else "sql-body"
        require(doc["stage"] == stage, (sql, doc))
    if state == "00000":
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                and doc["typePrecision"] == "exact" and "diagnostic" not in doc
                and doc["outputColumns"] == ([dict(name="v", type="text", nullable=True)] if coll else [])
                and doc["outputCollations"] == ([coll] if coll else []), (sql, doc))
        target = dict(doc, assurance="executable", status="checked", evidence="checker-acceptance",
                      typePrecision="family")
    else:
        require(doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + state
                and not {"outputColumns", "outputCollations"}.intersection(doc), (sql, state, doc))
        target = dict(doc, assurance="executable", status="rejected")
    if registered and kind == "plpgsql-function":
        verify_registration(row, doc, checked, target)
        return
    typed_report(kind, "resolved", row, doc)
    if kind.startswith("plpgsql"):
        creation = doc["creationAssurance"]
        require(creation["stage"] == "plpgsql-creation" and creation["assurance"] == "declarative"
                and creation["evidence"] == "none", (sql, creation))
        target["creationAssurance"] = dict(creation, assurance="executable")
    require(checked == target, (sql, checked, target))


def run(binary, bins, path, prior):
    start = digest(binary)
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    items, facts = list(programs()), system.inventory()
    states, stages, views, native_stages = Counter(), Counter(), Counter(), Counter()
    native, reports = [], []
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO public")
        require(db.execute("""
            SELECT current_schemas(true), current_setting('check_function_bodies'), count(*)
            FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == (["pg_catalog", "public"], "on", 0), "expected fresh PostgreSQL 16.15")
        system.validate_catalog(db)
        stock.validate_row(db)
        context = dict(tables=[table_snapshot(db)], routineRegistry=dict(searchPath=["public"], definitions=[]))
        require(db.execute("SELECT count(*) FROM public.measurements").fetchone() == (0,)
                and {p[0] for p in items} <= set(system.spellings(db))
                and len(items) == len({p[-1] for p in items}) == 1056
                and fingerprint([context, items]) == SOURCES, "unexpected system body inventory")
        if prior:
            old = replay(prior, path, context, items)
            bodies = [body_contract(a["static"]) for a, _ in old]
            require(fingerprint([(a["static"], b["static"]) for a, b in old]) == BEFORE
                    and all(d["status"] == "unsupported" for d in bodies)
                    and Counter(d["diagnostic"]["code"] for d in bodies) == REASONS, "predecessor drift")
        rows = replay(binary, path, context, items)
        for item, (a, b) in zip(items, rows, strict=True):
            name, attr, qualified, kind, source = item
            state, calls = expected(facts, name, attr, qualified)
            for row, sql in ((a, source), (b, a["canonical"])):
                coll = None
                if kind == "select":
                    coll = collation(db, sql, name)
                    views[coll] += 1
                else:
                    result = observe_program(db, kind, sql)
                    target = ("00000", state) if kind.startswith("plpgsql") else (state, None)
                    require(result == target, (sql, result, target))
                    native.append(result)
                    step = "do" if kind == "do" else "plpgsql-creation" if result[1] else "sql-creation"
                    native_stages[step + "/" + result[0]] += 1
                    if result[1]:
                        native_stages["plpgsql-first-use/" + result[1]] += 1
                doc = direct(binary, path, sql, "contract")
                checked = direct(binary, path, sql, "checked")
                verify(row, doc, checked, kind, state, calls, coll, registered=True)
                reports.append((row["static"], doc, checked))
            if kind != "select":
                states[state] += 1
                stages[kind + "/" + state] += 1
    require(fingerprint(native) == NATIVE_BODIES and views == {"C": 12, "default": 12}
            and states == {"00000": 684, "42809": 162, "42883": 198}, (states, views))
    require(start == digest(binary) and (not prior or digest(prior) == PRIOR), "binary changed")
    total = len(items)
    return dict(serverVersion=160015, postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)),
                binarySha256=start, priorBinarySha256=PRIOR, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                nativeBodiesSha256=NATIVE_BODIES, priorReportsSha256=BEFORE, reportsSha256=fingerprint(reports),
                contexts=total, bodyContexts=sum(states.values()), selectContexts=total - sum(states.values()),
                priorReasons=REASONS, bodyStates=states, stages=stages, deferred=0, collationChecks=views,
                resolvedStates=states + Counter({"00000": total - sum(states.values())}), nativeStages=native_stages,
                typedChecks=2*total, nativeChecks=len(native) + sum(views.values()), assuranceChecks=4*total)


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
    print(report["bodyContexts"], "system-column calls in SQL and PL/pgSQL bodies", report["bodyStates"])
