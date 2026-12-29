#!/usr/bin/env python3
"""Verify visible overloads with bare NULLs against PostgreSQL 16.15.

Compare both spellings under both routine paths with the published inventory
of deferred calls. A temporary view supplies the chosen procedure and output
descriptor without executing the expression.
"""
import argparse
from collections import Counter, defaultdict
from functools import cache
import hashlib
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_visible_unknown_calls as oracle
import visible_unknown_bodies as bodies
from check_assurance_cli import EXE, ROOT
from check_domain_production_pairs_cli import typed
from check_exact_builtins_cli import LABELS
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import PATHS, PROFILE, sql_name

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-variadic-lookup/unknown-before.json"
BEFORE = "0034a5558c187bd1119ebdd40827b4be8fb2cc36cf28950c9e1cb8cd70f12b91"
PRIOR = "35febbfaabb278575fd8136558c949e50591ada5233af0b9064880d783e9b5e1"
PRIOR_INDEX = "f26707e1bcfeecb9d4afad53cd439f6e80bae4f3b64e54453cc6de796fc3cbc0"
PRIOR_REPORTS = "85cb0bd61a5aa956f9a9bad958dd47c0e1cad9b753f2d38dfc9fbde31fb17b2d"
SYNTAX = "db8f2d6067731e62522c1843b9ce793c017332d772c085b37dc013280a26f6a6"

# Preferred numeric input, known temporal peer, C and default collations,
# and ambiguity with both ordinary and explicitly marked final arguments.
DIRECT = (
    'SELECT "abs"(VARIADIC NULL) AS v',
    'SELECT "age"(NULL, CAST(NULL AS TIMESTAMP(3))) AS v',
    'SELECT "convert_from"(CAST(NULL AS BYTEA), NULL) AS v',
    'SELECT "string_to_array"(NULL, VARIADIC CAST(NULL AS TEXT)) AS v',
    'SELECT "age"(NULL) AS v',
    'SELECT "gcd"(NULL, NULL) AS v',
    'SELECT "age"(NULL, VARIADIC NULL) AS v',
    'SELECT "to_char"(NULL, VARIADIC CAST(NULL AS TEXT)) AS v',
)


def baseline():
    require(digest(BASE) == BEFORE, "published unknown-argument baseline changed")
    old = json.loads(BASE.read_bytes())
    require(old["binarySha256"] == PRIOR and digest(BASE.with_suffix(".tsv")) == old["indexSha256"] == PRIOR_INDEX
            and all(old["profiles"][mode]["reportsSha256"] == PRIOR_REPORTS for mode in PATHS),
            "wrong prior parser, reports or index")
    return old


def compare(old, now, index):
    for key in ("programs", "names", "definitions", "contexts", "nativeChecks", "typedChecks",
                "sourcesSha256", "canonicalSha256", "syntaxSha256", "byUnknownPositions", "inventorySha256"):
        require(now[key] == old[key], (key, old[key], now[key]))
    require(now["syntaxSha256"] == SYNTAX and now["programs"] == 7138 and now["contexts"] == 14276,
            "typed syntax or population changed")
    for mode in PATHS:
        a, b = old["profiles"][mode], now["profiles"][mode]
        for key in ("searchPath", "nativeStates", "nativeWinners", "nativeSha256"):
            require(a[key] == b[key], (mode, key, a[key], b[key]))
        require(a["decisions"] == {"unsupported": 7138} and a["deferredByReason"] == {"function_signature": 7138}
                and b["decisions"] == {"valid": 6944, "invalid": 194} and not b["deferredByReason"],
                (mode, a, b))
        b.update(priorReportsSha256=a["reportsSha256"], resolvedValid=6944, resolvedInvalid=194)
    # The ordered TSV identifies the old diagnostic and native answer for
    # each program, including the declared input OIDs of the winning routine.
    header, *before = BASE.with_suffix(".tsv").read_text().splitlines()
    current, *after = index.splitlines()
    require(header == current and len(before) == len(after) == 14276, "comparison index changed")
    for prior, row in zip(before, after, strict=True):
        prefix, status, reason = prior.rsplit("\t", 2)
        state = prefix.split("\t")[2]
        suffix = {"00000": "valid\t", "42725": "invalid\tpostgresql.42725"}[state]
        require((status, reason) == ("unsupported", "function_signature") and row == prefix + "\t" + suffix,
                ("unexpected transition", prior, row))


@cache
def candidates():
    # For these ambiguous calls every declaration matching all known inputs
    # survives, including the stock-only age(xid) and trunc(macaddr[8]) forms.
    # Replacing one cast by NULL generates the same SQL for these competing
    # vectors. Build the sets from the unfiltered stock rows, not the mirrors.
    names = {line.split('"')[1] for line in BASE.with_suffix(".tsv").read_text().splitlines()[1:]
             if line.split("\t")[2] == "42725"}
    groups = defaultdict(set)
    rows, *_ = oracle.catalog.stock_catalog()
    for row in rows:
        name = row["proname"]
        if row["pronamespace"] == "pg_catalog" and name in names:
            args = tuple(row["proargtypes"].split())
            fact = oracle.catalog.Fact(name, int(row["oid"]), args, row["prorettype"], False)
            for _, sql in oracle.queries([fact]):
                groups[sql].add(tuple(map(sql_name, args)))
    return groups


def verify_report(types, mode, sql, report, observed):
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report["externalConditions"], (mode, sql, report))
    path = ["pg_catalog", "public"] if mode == "implicit" else PATHS[mode]
    if observed[0] == "42725":
        expected = candidates()[sql]
        # Some unknown slots have identical targets in all finalists.
        # Read the actual CAST/NULL positions from the generated spelling.
        tags = re.findall(r"(?:\(|, )(?:VARIADIC )?(CAST\(|NULL)", sql)
        inputs = ["unknown" if tag == "NULL" else ts[0]
                  for tag, ts in zip(tags, zip(*expected, strict=True), strict=True)]
        ambiguity = report.get("visibleAmbiguity", {})
        vectors = ambiguity.get("candidateInputs", [])
        require(len(expected) > 1 and "unknown" in inputs and ambiguity.get("inputs") == inputs
                and ambiguity.get("name") == sql.split('"')[1] and ambiguity.get("searchPath") == path
                and ambiguity.get("variadicNotation") == ("VARIADIC " in sql) and "stockOid" not in ambiguity
                and ambiguity.get("candidates") == len(vectors) == len(expected) and set(map(tuple, vectors)) == expected,
                ("wrong ambiguity", mode, sql, inputs, expected, report))
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql.42725" and "visibleRoutine" not in report
                and "outputColumns" not in report and "outputCollations" not in report, (mode, sql, report))
        return dict(report, assurance="executable", status="rejected")
    state, output, mod, coll, ns, name, args, stock = observed
    require(state == "00000" and mod == -1 and args and ns == path[0]
            and (stock is not None) == (ns == "pg_catalog"), (mode, sql, observed))
    binding = dict(schema=ns, name=name, kind="function", inputs=[sql_name(types[t]) for t in args],
                   searchPath=path, result=sql_name(types[output]), stockOid=stock, variadicNotation="VARIADIC " in sql)
    column = dict(name="v", type=LABELS[types[output]], nullable=True)
    require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
            and report["typePrecision"] == "exact" and report["catalogUnchanged"]
            and report["visibleRoutine"] == binding and "visibleAmbiguity" not in report
            and report["outputColumns"] == [column] and report["outputCollations"] == [coll]
            and "diagnostic" not in report, (mode, sql, binding, column, coll, report))
    return dict(report, assurance="executable", status="checked", evidence="checker-acceptance", typePrecision="family")


def check_direct(binary, snapshot, samples):
    definitions = defaultdict(list)
    for f in oracle.catalog.stock_identities():
        definitions[f.name].append(oracle.declaration(f))
    keys = [(mode, sql) for mode in PATHS for sql in DIRECT]
    contexts = [dict(tables=[], routineRegistry=dict(searchPath=PATHS[mode], definitions=definitions[sql.split('"')[1]]))
                for mode, sql in keys]
    rows = typed(binary, snapshot, [sql for _, sql in keys], dict(statementContexts=contexts))
    for key, context, row in zip(keys, contexts, rows, strict=True):
        contract, checked = samples[key]
        require(row["source"] == key[1] and row["static"] == contract, ("selective replay", key, row))
        snapshot.write_text(json.dumps(context))
        for sql in (key[1], row["canonical"]):
            for tier, expected in (("contract", contract), ("checked", checked)):
                actual = direct(binary, snapshot, sql, tier)
                require(actual == expected, (key[0], sql, tier, expected, actual))
    return dict(selectiveTypedChecks=len(keys), assuranceChecks=4 * len(keys),
                directReportsSha256=fingerprint([samples[key] for key in keys]))


def check(binary, bins, snapshot):
    start, old = digest(binary), baseline()
    samples, counts = {}, Counter()
    with local_cluster(bins) as db:
        types = dict(db.execute("""
            SELECT oid, typname FROM pg_catalog.pg_type
             WHERE typnamespace='pg_catalog'::regnamespace""").fetchall())

        def verify(mode, sql, report, native_row):
            checked = verify_report(types, mode, sql, report, native_row)
            counts[mode] += 1
            if sql in DIRECT:
                samples[mode, sql] = report, checked

        result, index = oracle.audit(db, binary, snapshot, verify=verify)
        result["bodyComparison"] = bodies.check(db, binary, snapshot)
        result["bodyComparison"]["driverSha256"] = digest(Path(bodies.__file__))
    require(counts == {mode: 7138 for mode in PATHS}, counts)
    compare(old, result, index)
    result.update(check_direct(binary, snapshot, samples))
    require(digest(binary) == start, "parser changed during replay")
    result.update(binarySha256=start, driverSha256=digest(Path(__file__)), oracleSha256=digest(Path(oracle.__file__)),
                  priorBinarySha256=PRIOR, priorReportSha256=BEFORE, priorIndexSha256=old["indexSha256"],
                  serverVersion=160015, postgresSha256=digest(bins / "postgres"),
                  indexSha256=hashlib.sha256(index.encode()).hexdigest(), resolvedValid=13888, resolvedInvalid=388)
    return result, index


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--index", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        report, index = check(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    if opts.index:
        opts.index.write_text(index)
    print(report["contexts"], "visible bare NULL contexts", report["resolvedValid"], "valid,",
          report["resolvedInvalid"], "ambiguous")
