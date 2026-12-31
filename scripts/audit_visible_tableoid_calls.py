#!/usr/bin/env python3
"""Check PostgreSQL 16.15 stock calls whose argument is tableoid.

Use each routine or type name both bare and pg_catalog-qualified with
a table alias shadowed by the system attribute. Parse and describe only.
Temporary views identify the function, cast and result collation without
executing potentially side-effecting functions.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import generate_postgresql_oid_stock as oid
import generate_postgresql_row_stock as stock
import generate_postgresql_system_stock as system
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_row_results_cli import verify
from check_visible_stock_row_misses_cli import CONTEXT, check, tiers
from check_visible_system_row_calls_cli import programs, replay
from check_visible_table_expressions_cli import table_snapshot

PRIOR = "1c5d4be585e54e21f10d66d9a1a27978ebd56623f087834743bd54e72f0fe204"
SOURCES = "0ee73dc345ada9967e3aae7fdc37e58b8b1fc61f91b620caf73446cd833c160d"
RENDERED = "ece59bb0e63d548f1a4fdc767b47d863b1d19c4f6940b6cbfcf9a2ddd812ab2c"
SYNTAX = "7d1ce25a3d7a00122f09934b8ff16598cd8ed4662cffc689ec5800b95b2b426c"
BEFORE = "f6b8795faa4013f8149ade9be854d50af93ca0a0ec25bac9e3d59eaf25f996b7"
NATIVE = "6b857d59fa43667a88d78773e38600cd4e06347e509a710c274ec7e0d74db70a"
COLLATIONS = "06c2702182bb9ec1d9ff6c4c7b2a5f821011281a880d1c83dccdc0b3282bc2c3"
FACTS = "6b2bbdb7871a6142697b9df5a24da0dd1d114f746880bc760c298acd476dd7a4"
BACKEND = {"pg_notify", "pg_advisory_xact_lock"}
SAMPLE = BACKEND | {"abs", "age", "sum", "record", "cid", "tid", "_int4", "pg_class", "unnest", "lower"}


def syntax(binary, path, context, sources):
    rows = replay(binary, path, context, sources)
    require(fingerprint([r["canonical"] for r in rows]) == RENDERED and
            fingerprint([fingerprint([r["ast"], r["canonical"]]) for r in rows]) == SYNTAX,
            "changed tableoid syntax or canonical rendering")
    return rows


def prior_reasons(prior, path, context, items):
    # The predecessor deferred both spellings of these two routines at
    # backend argument analysis, before typing the hidden column.
    reasons = ["backend_arguments" if e["name"] in BACKEND else "system_column" for _, e in items]
    if prior:
        old = syntax(prior, path, context, [sql for sql, _ in items])
        require(fingerprint([r["static"] for r in old]) == BEFORE, "changed predecessor reports")
        for row, reason in zip(old, reasons, strict=True):
            report = row["static"]
            require(report["status"] == "unsupported" and report["diagnostic"]["code"] == reason,
                    (row["source"], report))
    return Counter(reasons)


def check_call(db, binary, path, row, expected, fact, validator, labels):
    forms = row["source"], row["canonical"]
    name, report = expected["name"], row["static"]
    state, fields, coll = oid.native(db, forms[0], fact, validator)
    require(oid.native(db, forms[1], fact, validator) == (state, fields, coll), ("native round trip", forms))
    if not fact:
        require("visibleSystemCalls" not in report, (forms, report))
        check(report, expected)
        if name in SAMPLE:
            for form in forms:
                tiers(binary, path, form, report)
    else:
        kind = "function" if fact["kind"] == "scalar" else fact["kind"]
        witness = dict(expected, schema="pg_catalog", kind=kind, stockOid=fact["oid"] or None,
                       inputOid=fact["input"], declaredResultOid=fact["output"], resultOid=fact["result"],
                       variadic=fact["variadic"], returnsSet=fact["many"])
        del witness["variadicNotation"]
        require(report.get("visibleSystemCalls") == [witness], (forms, witness, report))
        native = dict(sqlstate=state)
        if fields:
            native.update(type=labels[fields[0][1]], collation=coll)
        for form in forms:
            contract = direct(binary, path, form, "contract")
            require(contract == report, ("direct contract", form, report, contract))
            verify("table", "stock", name, (report, contract, direct(binary, path, form, "checked")), native)
    return state, fields, coll


def audit(binary, bins, path, prior=None):
    start, postgres = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected predecessor")
    facts = oid.inventory()
    require(fingerprint(list(facts.values())) == FACTS, "changed OID candidates")
    families, outputs, type_only_states = Counter(), Counter(), Counter()
    native, collations = [], []
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO public")
        require(db.execute("""
            SELECT current_schemas(true), count(*) FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == (["pg_catalog", "public"], 0), "unexpected search path or public routines")
        catalog = oid.validate_catalog(db)
        names = system.spellings(db)
        type_only = set(names) - set(stock.inventory()[1])
        stock.validate_row(db)
        context = dict(tables=[table_snapshot(db)], routineRegistry=dict(searchPath=["public"], definitions=[]))
        require(fingerprint(context) == CONTEXT, ("unexpected context", context))
        items = list(programs(names, attrs=("tableoid",)))
        sources = [sql for sql, _ in items]
        require(fingerprint(sources) == SOURCES and len(set(sources)) == 6208
                and SAMPLE <= set(names) - {n for n, _ in facts}, "changed tableoid cases")
        reasons = prior_reasons(prior, path, context, items)
        rows = syntax(binary, path, context, sources)
        labels = dict(db.execute("""
            SELECT oid, pg_catalog.format_type(oid, NULL) FROM pg_catalog.pg_type WHERE oid=ANY(%s)""",
                                 (sorted({f["result"] for f in facts.values()}),)).fetchall())
        labels.update({16: "bool", 23: "int32", 1042: "bpchar", 1043: "varchar"})
        for (_, expected), row in zip(items, rows, strict=True):
            fact = facts.get((expected["name"], 26))
            state, fields, coll = check_call(db, binary, path, row, expected, fact, catalog["validatorOid"], labels)
            families[oid.family(fact) if fact else "absent"] += 1
            if expected["name"] in type_only:
                type_only_states[state] += 1
            native.append((state, fields))
            collations.append(coll)
            if fields:
                outputs[fields[0][1]] += 1
    states = Counter(state for state, _ in native)
    require(fingerprint(native) == NATIVE and fingerprint(collations) == COLLATIONS
            and states == {"00000": 458, "42809": 18, "42883": 5732}, states)
    require(native[:len(names)] == native[len(names):] and collations[:len(names)] == collations[len(names):],
            "qualification changed the native binding")
    require(digest(binary) == start and digest(bins / "postgres") == postgres
            and (not prior or digest(prior) == PRIOR), "executable changed during replay")
    total = len(items)
    return dict(serverVersion=160015, postgresSha256=postgres, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), generatorSha256=digest(Path(oid.__file__)),
                namesSha256=system.SPELLINGS, context=context, sourcesSha256=SOURCES, renderedSha256=RENDERED,
                syntaxSha256=SYNTAX, priorReportsSha256=BEFORE, candidatesSha256=FACTS, nativeSha256=NATIVE,
                reportsSha256=fingerprint([r["static"] for r in rows]), collationsSha256=COLLATIONS,
                names=len(names), contexts=total, families=families, nativeStates=states, priorReasons=reasons,
                typeOnlyNames=len(type_only), typeOnlyStates=type_only_states,
                outputTypes=[dict(oid=t, type=labels[t], contexts=n) for t, n in sorted(outputs.items())],
                priorDeferred=total, resolvedValid=states["00000"], resolvedInvalid=total-states["00000"],
                deferred=0, typedChecks=2*total, nativeChecks=2*total, viewChecks=2*states["00000"],
                assuranceChecks=8*(len(facts)+len(SAMPLE)), sample=sorted(SAMPLE))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--prior-binary", type=Path, help="Replay the predecessor's original and canonical reports")
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    with TemporaryDirectory() as tmp:
        report = audit(args.binary, args.local_bin, Path(tmp) / "schema.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "tableoid contexts", report["resolvedValid"], "valid,",
          report["resolvedInvalid"], "invalid,", report["deferred"], "deferred")
