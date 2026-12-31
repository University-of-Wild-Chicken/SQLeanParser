#!/usr/bin/env python3
"""Audit aggregate ownership and adjacent derived fields on PostgreSQL 16.15.

This supplemental sample overlaps other coverage runs. The two paths use
the same 2,354 statements and the same application definitions. Supplying
--prior-binary independently replays the frozen baseline without changing
the report.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_visible_system_correlated_cli as direct
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

PRIOR = "ce0a5dc9d7ccae9a12b97e27c005d05d86dc38cfa18259fe67a02d4a9cbd9bb7"
BEFORE = "fb38fc6699c33c465f38e11549917fee5312d10cdc2e7daf7f86170b72ca3fbb"
CONTEXTS = "90bd8a79aa34f748f112e5693e51861fbe0a16bc836587bb7cd3213c760b370f"
SOURCES = "aa2b7fc9cbbb6c06c29ce71ea373fd91ddcb43be6ceaabac7f3e020a4f43bc0a"
NATIVE = "59a3958b5a9ced2fc79a06c6b219f386d675f64363f60ce95abb1f06d95749ef"
SYNTAX = "f857de50bb89bacec19872dadb610e50adbc3c45fbbd390d57dc1fd82ede0638"
CANONICAL = "858004669b5f1fc72dff3602440b5af3e89c80c4a1e384c92a2cca6cd8edab4a"
PREVIOUS_IDS = "1e0a6c220d79e14d48b965392c4c1e5504bd8890d6b9757c6fa94980a16efbed"
OPEN_IDS = "99332573b7f9c0d406c5c273692c79bf6bb4b50b899dd96fa77c33a9516329e3"
REASONS = {"aggregate": 1824, "correlated_exists": 720, "subquery_correlation": 648,
           "function_signature": 326, "system_column": 96, "whole_row_function": 96}
RETAINED = {"42P01": 768, "42702": 192, "42804": 32, "42883": 6}
OPEN = {"00000": 16, "42803": 2496, "42804": 1168, "42883": 30}
LITERALS = {"'x'": 25, "NULL": 25, "FALSE": 16, "1": 23, "2.0": 1700}


@dataclass(frozen=True)
class Case:
    sql: str
    position: str
    depth: int
    name: str
    argument: str
    attr: str
    source: str


def programs():
    outer = "public.measurements AS t"
    for attr in calls.TYPES:
        sources = {"empty": "", "table": " FROM public.measurements AS k",
                   "field": f" FROM (SELECT 1 AS {attr}) AS k", "row": f" FROM (SELECT 1 AS i) AS {attr}"}
        for name, arg, src, negate in product(("pg_catalog.count", "count"), ("t." + attr, "k." + attr, attr),
                                              sources, ("", "NOT ")):
            term = f"{name}({arg})"
            for depth, predicate in enumerate((term, f"EXISTS (SELECT 1 WHERE {term})"), 1):
                layer = f"{negate}EXISTS (SELECT 1{sources[src]} WHERE {predicate})"
                for position, sql in (
                    ("target", f"SELECT {layer} AS v FROM {outer}"),
                    ("where", f"SELECT 1 AS v FROM {outer} WHERE {layer}"),
                    ("order", f"SELECT 1 AS v FROM {outer} ORDER BY {layer}"),
                    ("on", f"SELECT 1 AS v FROM {outer} JOIN public.measurements AS m ON {layer}"),
                ):
                    yield Case(sql, position, depth, name, arg, attr, src)
    names = ("pg_catalog.quote_literal", "pg_catalog.pg_typeof", "abs", "sys_score", "nosuchfun")
    for name, arg, literal in product(names, ("ctid", "d.ctid"), LITERALS):
        sql = f"SELECT EXISTS (SELECT 1 FROM (SELECT {literal} AS ctid) AS d WHERE {name}({arg})) AS v FROM {outer}"
        yield Case(sql, "literal", 1, name, arg, "ctid", literal)


def inventory():
    for case in programs():
        yield case.sql


def aggregate(case, common):
    # Name resolution precedes aggregate placement. A local whole-row
    # alias is a fallback only after checking the outer implicit columns.
    inner = case.source in ("table", "field")
    if case.argument.startswith("k.") and not inner:
        return "42P01", dict(visibleRoutines=[])
    if case.argument == case.attr and case.position == "on" and not inner:
        return "42702", dict(visibleRoutines=[])
    local = inner and not case.argument.startswith("t.")
    depth = case.depth - int(local)
    # The aggregate belongs to the level containing its argument. WHERE
    # and JOIN ON reject it there. In an outer target or sort it reaches
    # the inner Boolean check, where bigint is the wrong type.
    state = "42803" if local or case.position in ("where", "on") else "42804"
    fact = dict(common, kind="aggregate", schema="pg_catalog", stockOid=2147, inputOid=2276, resultOid=20,
                relationAlias="k" if local else "t", correlationDepth=depth)
    if local and case.source == "field":
        fact.update(argumentKind="column", columnName=case.attr, argumentOid=23)
        return state, dict(visibleRoutines=[], visibleArgumentCalls=[fact])
    fact.update(inputs=[calls.TYPES[case.attr]], systemColumn=case.attr,
                declaredResultOid=20, variadic=False, returnsSet=False)
    return state, dict(visibleRoutines=[], visibleSystemCalls=[fact])


def literal(case, schema, common):
    oid = LITERALS[case.source]
    arg = dict(common, argumentKind="column", argumentOid=oid, columnName="ctid",
               relationAlias="d", correlationDepth=0)
    if case.name == "pg_catalog.quote_literal":
        stock, formal, result = (1283, 25, 25) if oid == 25 else (1285, 2283, 25)
    elif case.name == "pg_catalog.pg_typeof":
        stock, formal, result = 1619, 2276, 2206
    elif case.name == "abs" and oid in (23, 1700):
        stock, formal, result = (1397 if oid == 23 else 1705), oid, oid
    elif schema == "public" and case.name in ("abs", "sys_score"):
        stock, formal, result = None, 2283, 16
    else:
        return "42883", dict(visibleRoutines=[], visibleMissing=dict(arg, variadicNotation=False))
    fact = dict(arg, schema="pg_catalog" if stock else "public", kind="function",
                stockOid=stock, inputOid=formal, resultOid=result)
    return ("00000" if result == 16 else "42804"), dict(visibleRoutines=[], visibleArgumentCalls=[fact])


def expected(case, schema):
    ns, _, name = case.name.rpartition(".")
    common = dict(name=name, callSchema=ns or None, searchPath=["pg_catalog", "public"]
                  if schema == "public" else ["pg_catalog"])
    return literal(case, schema, common) if case.position == "literal" else aggregate(case, common)


def retained(case, schema, state):
    if case.position != "literal":
        return state in ("42P01", "42702")
    return (case.name == "pg_catalog.pg_typeof" or (case.name == "pg_catalog.quote_literal" and
            LITERALS[case.source] == 25) or (case.name == "abs" and schema == "pg_catalog"))


def check(row, state, trace):
    sql, doc = row["source"], row["static"]
    status, code = doc["status"], doc.get("diagnostic", {}).get("code")
    if status == "valid":
        require(state == "00000" and code is None and doc["outputColumns"] == [
            dict(name="v", type="bool", nullable=False)] and doc["outputCollations"] == [None],
            ("incorrect output", sql, state, doc))
    else:
        require(status in ("invalid", "unsupported") and code and doc["evidence"] == "none"
                and "outputColumns" not in doc, ("incorrect diagnostic", sql, doc))
        if status == "invalid":
            require(state != "00000" and (code == "postgresql." + state or
                    (state == "42804" and code == "predicate_type")), ("wrong SQLSTATE", sql, state, doc))
    visible = {k: v for k, v in doc.items() if k.startswith("visible")}
    if status != "unsupported" and not visible:
        require(status == "invalid" and code in ("predicate_type", "postgresql.42883"),
                ("missing binding evidence", sql, doc))
    if status != "unsupported" and visible:
        require(visible == trace, ("wrong binding or aggregate ownership", sql, trace, doc))
    return status, code, visible


def audit(binary, bins, prior=None):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected aggregate-level predecessor")
    inputs, syntax, native, reports, before, bindings = [], [], [], [], [], []
    kept, pending, resolved, open_cases = [], [], [], []
    preserved, gains, deferred, reasons, prior_reasons = (Counter() for _ in range(5))
    paths, positions, depths = {}, {}, {}
    cases = list(programs())
    with TemporaryDirectory() as tmp, calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        table, _, _ = direct.setup(db)
        for schema, ctx, _ in direct.batches(table):
            db.execute("SET LOCAL search_path TO " + schema)
            effective, = db.execute("SELECT current_schemas(true)").fetchone()
            require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
                    and calls.table_snapshot(db) == ctx["tables"][0], ("changed fixture", schema, effective))
            path = paths[schema] = dict(statuses=Counter(), diagnostics=Counter(), nativeStates=Counter())
            catalog = Path(tmp) / f"{schema}.json"
            for offset in range(0, len(cases), 72):
                chunk = cases[offset:offset+72]
                texts = [case.sql for case in chunk]
                # replay checks the same AST, canonical text and static
                # report on a second pass over every printed statement.
                rows = calls.replay(binary, catalog, ctx, texts)
                old = calls.replay(prior, catalog, ctx, texts) if prior else None
                for i, (case, row) in enumerate(zip(chunk, rows, strict=True)):
                    state, witness = expected(case, schema)
                    source, printed = [calls.observe(db, q) for q in (case.sql, row["canonical"])]
                    require(source == printed == (state, [("v", 16)] if state == "00000" else []),
                            ("changed Parse/Describe", schema, case, source, printed))
                    ident = key(ctx, case.sql)
                    earlier = retained(case, schema, state)
                    if old:
                        prev = old[i]
                        status, code, _ = check(prev, state, witness)
                        require(earlier == (status != "unsupported") and prev["ast"] == row["ast"]
                                and prev["canonical"] == row["canonical"], ("prior decision or syntax drift", case))
                        if not earlier:
                            prior_reasons[code] += 1
                        before.append((ident, status, code, fingerprint(prev["static"])))
                    status, code, visible = check(row, state, witness)
                    if earlier:
                        require(status != "unsupported", ("lost previous decision", case))
                        preserved[state] += 1
                        kept.append(ident)
                    else:
                        pending.append(ident)
                        if status == "unsupported":
                            deferred[state] += 1
                            reasons[code] += 1
                            open_cases.append(dict(index=len(inputs), context=ident, searchPath=[schema],
                                                   reason=code, sqlstate=state, sql=case.sql))
                        else:
                            gains[state] += 1
                            resolved.append(ident)
                    path["statuses"][status] += 1
                    path["nativeStates"][state] += 1
                    if code:
                        path["diagnostics"][code] += 1
                    positions.setdefault(case.position, Counter())[state] += 1
                    if case.position != "literal":
                        depths.setdefault(str(case.depth), Counter())[state] += 1
                    inputs.append((ident, schema, case.sql))
                    syntax.append((row["ast"], row["canonical"]))
                    native.append(source)
                    reports.append((ident, status, code, fingerprint(row["static"])))
                    bindings.append(visible)
    ids = sorted(kept + pending)
    size = len(inputs)
    hashes = fingerprint(ids), fingerprint(inputs), fingerprint(native), fingerprint(syntax), fingerprint([q for _, q in syntax])
    require(size == len(set(ids)) == 4708 and len({case.sql for case in cases}) == 2354
            and hashes == (CONTEXTS, SOURCES, NATIVE, SYNTAX, CANONICAL), ("changed survey", size, hashes))
    require(fingerprint(sorted(kept)) == PREVIOUS_IDS and fingerprint(sorted(pending)) == OPEN_IDS
            and preserved == RETAINED and gains + deferred == OPEN,
            ("changed earlier population", preserved, gains, deferred))
    require(not prior or (fingerprint(before) == BEFORE and prior_reasons == REASONS),
            ("changed earlier reports", fingerprint(before), prior_reasons))
    require(start == digest(binary) and pg == digest(bins / "postgres") and (not prior or digest(prior) == PRIOR),
            "changed executable during survey")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), correlatedDriverSha256=digest(Path(direct.__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), supplemental=True,
                contexts=size, contextsSha256=CONTEXTS, distinctSources=len(cases), sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, canonicalSha256=CANONICAL, nativeSha256=NATIVE, bindingsSha256=fingerprint(bindings),
                reportsSha256=fingerprint(reports), typedChecks=2*size, nativeChecks=2*size, canonicalStateDifferences=0,
                priorReportsSha256=BEFORE, priorReasons=REASONS, priorDeferred=len(pending), priorDeferredStates=OPEN,
                priorDeferredContextsSha256=OPEN_IDS, retained=len(kept), retainedStates=preserved,
                retainedContextsSha256=PREVIOUS_IDS, resolved=len(resolved), resolvedStates=gains,
                resolvedContextsSha256=fingerprint(sorted(resolved)), nativeStates=preserved + gains + deferred,
                decided=len(kept)+len(resolved), decidedStates=preserved + gains,
                deferred=len(open_cases), deferredStates=deferred, reasons=reasons, deferredCases=open_cases,
                bySearchPath=paths, byPosition=positions, aggregateByNestingDepth=depths)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = audit(args.binary, args.local_bin, args.prior_binary)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "supplemental aggregate-level contexts,", result["retained"], "retained,",
          result["resolved"], "newly decided,", result["deferred"], "deferred")
