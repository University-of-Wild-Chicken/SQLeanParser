#!/usr/bin/env python3
"""Check wider stock signatures with identical application overloads on both search paths.

Replace each OID argument independently with SMALLINT, INTEGER, BIGINT or
bare NULL. Other arguments may also be NULL. Inspect the stored function
and output descriptor of a temporary view without executing its expression.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
from itertools import groupby, product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_visible_unknown_calls as oracle
import generate_postgresql_visible_candidates as ranking
from check_assurance_cli import EXE
from check_catalog_coercions_cli import type_sql
from check_exact_builtins_cli import LABELS
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import INVENTORY, PATHS, PROFILE, sql_name

PRIOR = "3ec204d9054d1cbd398f3e326848f0555267494b641f798584058b6377368083"
BEFORE = "4bb2559b7534a575ba0be527dbe0efc7d6f02d65eebb2519d860b9b243addaae"
SOURCES = "84d7a1303757d5abd83c523ef3c1d18fd32fd612e82c3aeae4d82985c8a2588c"
SYNTAX = "b9f46ce896d542069ad3579ef267f918aace895be21a80e1184aadd3c0ff2272"
NATIVE = "0b85b552f6a0244e9d9c430db1f4ce3284569aeeb794f9bf474d624e432f6a5d"
DIRECT = {
    ("age", ("xid",), False), ("age", (None,), True),
    ("length", ("lseg",), True), ("length", ("path",), False), ("length", ("tsvector",), False),
    ("trunc", ("macaddr",), False), ("trunc", ("macaddr8",), True), ("trunc", (None,), False),
    ("pg_get_viewdef", (None, "int4"), False), ("pg_get_viewdef", (None, None), True),
    ("pg_get_viewdef", ("oid", None), False), ("pg_get_viewdef", ("int8", None), True),
    ("pg_get_viewdef", ("int2", None), False), ("pg_get_viewdef", ("int4", None), True),
    ("has_table_privilege", ("oid", "oid", "text"), True),
    ("has_table_privilege", ("int4", "int8", None), False),
}


def typename(t):
    return "pg_catalog." + t if t in ranking.ATOMS - {"oid"} else type_sql(t)


def declaration(f):
    # The different return OID also makes a wrong path visible in the descriptor.
    target, body = ("integer", "1") if f.output == "bool" else ("boolean", "true")
    args = ", ".join(map(typename, f.inputs))
    return f'CREATE FUNCTION public."{f.name}"({args}) RETURNS {target} LANGUAGE SQL AS $$SELECT {body}$$'


def operand(t):
    if t is None:
        return "NULL"
    return "1" if t == "int4" else f"CAST(NULL AS {typename(t)})"


def cases(facts):
    seen = set()
    for f in sorted(facts, key=lambda f: (f.name, f.inputs)):
        choices = [("oid", "int2", "int4", "int8", None) if t == "oid" else (t, None) for t in f.inputs]
        for actual in product(*choices):
            if (f.name, actual) in seen:
                continue
            seen.add((f.name, actual))
            args = list(map(operand, actual))
            for marked in (False, True):
                if marked:
                    args[-1] = "VARIADIC " + args[-1]
                yield f.name, actual, marked, f"SELECT {f.name}({', '.join(args)}) AS v"


def population():
    _, reused, extra, _ = ranking.inventory()
    facts = sorted(reused + [f for group in extra.values() for f in group], key=lambda f: f.oid)
    definitions = defaultdict(list)
    for f in facts:
        definitions[f.name].append(declaration(f))
    items = list(cases(facts))
    require(len(facts) == 67 and len(definitions) == 19 and len(items) == len({i[-1] for i in items}) == 2508
            and fingerprint([definitions, items]) == SOURCES, "changed wider signatures or inputs")
    return facts, definitions, items


def replay(binary, snapshot, sources, contexts):
    left = oracle.replay(binary, snapshot, sources, contexts)
    canonical = [r["canonical"] for r in left]
    require(fingerprint([(r["ast"], r["canonical"]) for r in left]) == SYNTAX, "typed syntax drift")
    right = oracle.replay(binary, snapshot, canonical, contexts)
    for sql, a, b in zip(sources, left, right, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("round trip", sql))
    return canonical, [r["static"] for r in left]


def native(db, facts, definitions, items, canonical):
    rows = ranking.catalog.validate_stock_inventory(db)
    require(fingerprint(rows) == INVENTORY, "changed stock routines")
    types = dict(db.execute("SELECT oid, typname FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace"))
    results = {mode: [] for mode in PATHS}
    for name, batch in groupby(zip(items, canonical, strict=True), key=lambda x: x[0][0]):
        group = list(batch)
        with db.transaction(force_rollback=True):
            for ddl in definitions[name]:
                db.execute(ddl)
            for mode, search in PATHS.items():
                db.execute("SET LOCAL search_path = " + ", ".join(search))
                for (*_, sql), text in group:
                    a, b = oracle.native(db, sql), oracle.native(db, text)
                    require(a == b and (a[0] == "42725" or (a[0] == "00000" and a[5] == name)),
                            ("native drift", mode, sql, a, b))
                    results[mode].append(a)
    require(fingerprint(results) == NATIVE, "changed native signatures or descriptors")
    # Every wider declaration must win under each path at its exact input vector.
    exact = {(f.name, f.inputs): f.oid for f in facts}
    for mode, observations in results.items():
        for (name, inputs, _, sql), obs in zip(items, observations, strict=True):
            if (name, inputs) in exact:
                stock = mode == "implicit"
                require(obs[0] == "00000" and obs[4] == ("pg_catalog" if stock else "public")
                        and tuple(types[t] for t in obs[6]) == inputs
                        and obs[7] == (exact[name, inputs] if stock else None), (mode, sql, obs))
    return types, results


def ambiguity(name, actual):
    # These are the complete remaining vectors on the five native ties.
    # In particular, BIGINT can supply OID but cannot supply the missing
    # INTEGER slot, so it cannot break the boolean/integer tie.
    if name == "age" and actual == (None,):
        return {("xid",), ("timestamp",), ("timestamptz",)}
    if name == "trunc" and actual == (None,):
        return {("float8",), ("numeric",), ("macaddr",), ("macaddr8",)}
    require(name == "pg_get_viewdef" and actual in ((None, None), ("int8", None), ("oid", None)), (name, actual))
    return {("oid", "bool"), ("oid", "int4")} | ({("text", "bool")} if actual[0] is None else set())


def verify(mode, types, item, obs, report):
    name, actual, marked, sql = item
    path = ["pg_catalog", "public"] if mode == "implicit" else PATHS[mode]
    common = dict(name=name, searchPath=path, variadicNotation=marked)
    require(report["profile"] == PROFILE and report["assurance"] == "declarative" and report["externalConditions"],
            (mode, sql, report))
    if obs[0] == "42725":
        vectors = [list(map(sql_name, ts)) for ts in ambiguity(name, actual)]
        expected = dict(common, inputs=[sql_name(t) if t else "unknown" for t in actual],
                        candidates=len(vectors), candidateInputs=sorted(vectors, key=",".join))
        require(report["status"] == "invalid" and report["diagnostic"]["code"] == "postgresql.42725"
                and report["evidence"] == "none" and report.get("visibleAmbiguity") == expected
                and not {"visibleRoutine", "outputColumns", "outputCollations"}.intersection(report),
                ("ambiguity", mode, sql, expected, report))
        return dict(report, assurance="executable", status="rejected")
    _, output, typmod, collation, schema, _, arguments, oid = obs
    binding = dict(common, schema=schema, kind="function", stockOid=oid, result=sql_name(types[output]),
                   inputs=[sql_name(types[t]) for t in arguments])
    column = dict(name="v", type=LABELS.get(types[output], types[output]), nullable=True)
    require(typmod == -1 and report["status"] == "valid" and report["typePrecision"] == "exact"
            and report["catalogUnchanged"] and report["evidence"] == "declarative-derivation"
            and report.get("visibleRoutine") == binding and report["outputColumns"] == [column]
            and report["outputCollations"] == [collation] and "diagnostic" not in report
            and "visibleAmbiguity" not in report, (mode, sql, binding, column, collation, report))
    return dict(report, assurance="executable", status="checked", typePrecision="family", evidence="checker-acceptance")


def run(options, snapshot):
    binary, prior = options.binary, options.prior_binary
    start = digest(binary)
    require(prior is None or digest(prior) == PRIOR, "unexpected prior binary")
    facts, definitions, items = population()
    sources = [item[-1] for item in items]
    profiles, calls, index = {}, [], ["mode\tsql\tstate\toutputOid\tcollation\tschema\tinputOids\tstockOid\tstatus\tdiagnostic"]
    observations = None
    for mode, search in PATHS.items():
        contexts = [dict(tables=[], routineRegistry=dict(searchPath=search, definitions=definitions[name]))
                    for name, *_ in items]
        canonical, reports = replay(binary, snapshot, sources, contexts)
        if prior:
            printed, before = replay(prior, snapshot, sources, contexts)
            require(printed == canonical and fingerprint(before) == BEFORE and
                    all(r["status"] == "unsupported" and r["diagnostic"]["code"] == "function_signature"
                        for r in before), ("changed prior deferrals", mode))
        if observations is None:
            with local_cluster(options.local_bin.resolve()) as db:
                types, observations = native(db, facts, definitions, items, canonical)
        winners, decisions = Counter(), Counter()
        for item, text, ctx, obs, report in zip(items, canonical, contexts, observations[mode], reports, strict=True):
            checked = verify(mode, types, item, obs, report)
            sql = item[-1]
            if item[:3] in DIRECT:
                snapshot.write_text(json.dumps(ctx))
                for form in (sql, text):
                    for tier, expected in (("contract", report), ("checked", checked)):
                        got = direct(binary, snapshot, form, tier)
                        require(got == expected, (mode, form, tier, expected, got))
                        calls.append(got)
            decisions[report["status"]] += 1
            fields = [""] * 5
            if obs[0] == "00000":
                winners[obs[4]] += 1
                fields = [str(obs[1]), obs[3] or "", obs[4], ",".join(map(str, obs[6])), str(obs[7] or "")]
            index.append("\t".join([mode, sql, obs[0], *fields, report["status"], report.get("diagnostic", {}).get("code", "")]))
        require(decisions == {"valid": 2498, "invalid": 10}, (mode, decisions))
        profiles[mode] = dict(searchPath=search, nativeWinners=winners, priorReportsSha256=BEFORE,
                              priorDeferred=len(items), decisions=decisions, reportsSha256=fingerprint(reports))
    require(len(calls) == len(DIRECT) * len(PATHS) * 4 and digest(binary) == start
            and (prior is None or digest(prior) == PRIOR), "direct check count or parser changed")
    contexts = len(items) * len(PATHS)
    text = "\n".join(index) + "\n"
    report = dict(binarySha256=start, priorBinarySha256=PRIOR, priorReplayed=prior is not None,
                  postgresSha256=digest(options.local_bin / "postgres"), serverVersion=160015,
                  driverSha256=digest(Path(__file__)), oracleSha256=digest(Path(oracle.__file__)),
                  inventorySha256=INVENTORY, sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                  indexSha256=hashlib.sha256(text.encode()).hexdigest(), directReportsSha256=fingerprint(calls),
                  names=len(definitions), definitions=len(facts), programs=len(items), contexts=contexts,
                  nativeChecks=2 * contexts, typedChecks=2 * contexts, assuranceChecks=len(calls), profiles=profiles)
    return report, text


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--index", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as directory:
        result, index = run(opts, Path(directory) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    if opts.index:
        opts.index.write_text(index)
    print(result["contexts"], "wider overload contexts,", result["nativeChecks"], "native checks,",
          result["assuranceChecks"], "assurance checks")
