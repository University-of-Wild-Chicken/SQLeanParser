#!/usr/bin/env python3
"""Check competing visible routines requiring implicit PostgreSQL 16.15 casts.

All observations come from analyzing temporary views. No expression under
test is executed. Compare both path orders, the typed canonical round trip,
and the predecessor's deferred decisions and retained controls.
"""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import groupby, product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import generate_postgresql_scalar_catalog as scalar
import generate_postgresql_visible_candidates as catalog
from audit_visible_unknown_calls import native
from check_assurance_cli import EXE
from check_catalog_coercions_cli import type_sql
from check_domain_production_pairs_cli import typed
from check_exact_builtins_cli import LABELS
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import ARRAY_JSON, PATHS, PROFILE, declaration, sql_name

PRIOR = "3ec204d9054d1cbd398f3e326848f0555267494b641f798584058b6377368083"
VECTORS = "67756ff68da4e43f7c97b17b558b6d32ac62824dbfa1cda06a8afc4dfb1e2b8a"
SOURCES = "e9c77a1e236f58eb90f06f0a3a88c58e32de1c8d63d001cf488718c1ab39e64d"
SYNTAX = "b7646dae6a83a83041102aaf5ccb8e5cf36ac3e4276a895a0e9494b08b82a088"
PRIOR_REPORTS = "09b86002f8f957ed1035bd2df94408c217740e1efac04b61c724baad9a3299e7"
NATIVE = "38638d646249fe33a729c91dfb05ce64e2de89b173316a37a5bde60262dffa4c"
UNKNOWN = "unknown"


@dataclass(frozen=True)
class Call:
    name: str
    actual: tuple[str, ...]
    marked: bool
    sql: str
    group: str
    overloads: tuple[tuple[str, ...], ...] = ()


def call(name, actual, group, marked=False, overloads=()):
    args = ["NULL" if t == UNKNOWN else f"CAST(NULL AS {type_sql(t)})" for t in actual]
    if marked:
        args[-1] = "VARIADIC " + args[-1]
    return Call(name, actual, marked, f'SELECT "{name}"({", ".join(args)}) AS v', group, overloads)


def substitutions(fixed, pseudo, stock, edges):
    """Deduplicate Cartesian substitutions and omit any exact known-slot match."""
    incoming = defaultdict(list)
    for source, target in sorted(edges):
        if scalar.lean_type(source):
            incoming[target].append(source)
    vectors = {}
    for f in fixed:
        key = f.name, len(f.inputs)
        if key in pseudo:
            continue
        options = [(target, *incoming[target], UNKNOWN) for target in f.inputs]
        for args in product(*options):
            if args.count(UNKNOWN) > 1:
                continue
            changed = tuple((x, t) for x, t in zip(args, f.inputs) if x != t and x != UNKNOWN)
            if not changed or any(all(x == t or x == UNKNOWN for x, t in zip(args, target))
                                  for target in stock[key]):
                continue
            identity = f.name, args
            if identity not in vectors or len(changed) < len(vectors[identity]):
                vectors[identity] = changed
    return vectors


def witness_calls(vectors):
    # Keep a deterministic witness for each eligible name/arity, number of
    # changed slots (one vs several), and presence of a bare NULL. Include
    # every eligible cast edge and a marked example of each edge as well.
    seen, seen_edges = set(), set()
    for (name, args), changed in sorted(vectors.items()):
        mixed = UNKNOWN in args
        shape = name, len(args), len(changed) > 1, mixed
        new_edges = set(changed) - seen_edges
        if shape not in seen or new_edges:
            yield call(name, args, "mixed" if mixed else "known")
            seen.add(shape)
        if new_edges:
            yield call(name, args, "mixed" if mixed else "known", True)
            seen_edges.update(new_edges)


# Distinct vectors are not shadowed just because their namespace is later.
# Include more exact positions, preferred targets, ties and impossible casts.
APPLICATIONS = [
    ("power", (("int4", "float8"),), ("int4", "int2")),
    ("power", (("int4", "float8"),), ("int4", UNKNOWN)),
    ("power", (("int4", "float4"), ("int4", "numeric")), ("int4", "int2")),
    ("power", (("int4", "float4"), ("int4", "numeric")), ("int4", UNKNOWN)),
    ("power", (("float4", "float4"),), ("int2", "int2")),
    ("power", (("int4", "int8"), ("int8", "int4")), ("int4", "int4")),
    ("cos", (("int8",),), ("int2",)),
    ("cos", (("oid",),), ("int2",)),
    ("cos", (("int4",),), ("oid",)),
    ("to_hex", (("float8",),), ("int2",)),
    ("to_hex", (("numeric",),), ("int2",)),
    ("to_hex", (("int2",),), ("float8",)),
    ("date_trunc", (("varchar", "timestamp"),), ("varchar", "date")),
    ("string_to_array", (("varchar", "text"),), ("name", "varchar")),
    ("jsonb_delete_path", (("jsonb", "_int4"),), ("jsonb", "_int2")),
    ("jsonb_delete_path", (("jsonb", "_int4"),), (UNKNOWN, "_int2")),
]

MISSING = [
    ("abs", ("uuid",)), ("bit_count", ("date",)), ("cos", ("text",)), ("length", ("uuid",)),
    ("power", ("uuid", "int2")), ("power", ("uuid", UNKNOWN)), ("to_hex", ("jsonb",)),
    ("date_trunc", ("int4", UNKNOWN)), ("jsonb_delete_path", ("jsonb", "_int2")),
]


def cases(vectors):
    yield from witness_calls(vectors)
    for marked in (False, True):
        for name, actual in MISSING:
            yield call(name, actual, "missing", marked)
        for name, overloads, actual in APPLICATIONS:
            yield call(name, actual, "distinct", marked, overloads)
        for last, typ in [("NULL", UNKNOWN), ("2::smallint", "int2")]:
            marker = "VARIADIC " if marked else ""
            sql = f'SELECT "power"(1::smallint, {marker}{last}) AS v'
            yield Call("power", ("int2", typ), marked, sql, "literal")


def setup(db):
    fixed, _, _, pseudo = catalog.inventory()
    rows, types, casts = catalog.validate_inventory(db, fixed, pseudo)
    stock, definitions = defaultdict(list), defaultdict(list)
    for _, name, args, *_ in rows:
        stock[name, len(args)].append(tuple(args))
    for f in fixed:
        definitions[f.name, ()].append(declaration(f))
    for name, overloads, _ in APPLICATIONS:
        definitions[name, overloads] = [
            f'CREATE FUNCTION public."{name}"({", ".join(map(type_sql, args))}) '
            'RETURNS boolean LANGUAGE SQL AS $$SELECT true$$' for args in overloads]
    edges = {(a, b) for a, b, _ in casts}
    edges.update({("_" + a, "_" + b) for a, b, _ in casts
                  if a in scalar.LEAN_TYPE and b in scalar.LEAN_TYPE})
    vectors = substitutions(fixed, pseudo, stock, edges)
    items = sorted(cases(vectors), key=lambda c: (c.name, c.overloads, c.sql))
    return items, definitions, vectors, types, stock, edges


def replay(binary, snapshot, items, definitions, search):
    reports, syntax = [], []
    for start in range(0, len(items), 256):
        batch = items[start:start+256]
        schema = dict(statementContexts=[
            dict(tables=[], routineRegistry=dict(searchPath=search, definitions=definitions[c.name, c.overloads]))
            for c in batch])
        rows = typed(binary, snapshot, [c.sql for c in batch], schema)
        rendered = typed(binary, snapshot, [r["canonical"] for r in rows], schema)
        for case, a, b in zip(batch, rows, rendered, strict=True):
            require(a["source"] == case.sql and b["source"] == a["canonical"].removesuffix(";")
                    and all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("round trip", case))
            syntax.append((a["ast"], a["canonical"]))
            reports.append(a["static"])
    return fingerprint(syntax), [canonical for _, canonical in syntax], reports


def observations(db, items, definitions, canonical):
    results = {mode: [] for mode in PATHS}
    for key, group in groupby(zip(items, canonical, strict=True), key=lambda x: (x[0].name, x[0].overloads)):
        batch = list(group)
        with db.transaction(force_rollback=True):
            for ddl in definitions[key]:
                db.execute(ddl)
            for mode, search in PATHS.items():
                db.execute("SET LOCAL search_path = " + ", ".join(search))
                for case, rendered in batch:
                    a, b = native(db, case.sql), native(db, rendered)
                    require(a == b and (a[0] != "00000" or a[5] == case.name), (mode, case, a, b))
                    results[mode].append(a)
    return results


def spelling(t):
    return spelling(t[1:]) + "[]" if t.startswith("_") else sql_name(t)


def prior(case, report):
    if case.name == "power" and case.overloads and case.actual == ("int4", UNKNOWN):
        # These four controls already matched every known position. The
        # predecessor digest pins both successes and the two ambiguities.
        return report
    subject = "An array or JSON function" if case.name in ARRAY_JSON else "A scalar function"
    return dict(profile="sqlean-basic-select-v0.37", assurance="declarative", status="unsupported", evidence="none",
                diagnostic=dict(code="function_signature",
                                message=subject + " has a competing signature on the supplied search path"))


def possible(case, stock, edges):
    # The mirrored public signatures add no new type vectors. For these
    # particular 42725 cases, all coercible vectors tied for the most
    # exact positions survive the remaining preference tests.
    candidates = set(stock[case.name, len(case.actual)]).union(case.overloads)
    scores = {}
    for ts in candidates:
        pairs = list(zip(case.actual, ts, strict=True))
        if all(x == UNKNOWN or x == t or (x, t) in edges for x, t in pairs):
            scores[ts] = sum(x == t for x, t in pairs)
    best = max(scores.values(), default=0)
    return {ts for ts, score in scores.items() if score == best}


def verify(case, mode, report, observed, names, stock, edges):
    path = ["pg_catalog", "public"] if mode == "implicit" else PATHS[mode]
    context = dict(name=case.name, searchPath=path, variadicNotation=case.marked)
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report["externalConditions"], (mode, case, report))
    matches = possible(case, stock, edges)
    state = observed[0]
    if state != "00000":
        require(state in ("42725", "42883") and report["status"] == "invalid"
                and report["evidence"] == "none" and report["diagnostic"]["code"] == "postgresql." + state
                and "visibleRoutine" not in report and "outputColumns" not in report
                and "outputCollations" not in report, (mode, case, observed, report))
        context["inputs"] = list(map(spelling, case.actual))
        if state == "42725":
            vectors = sorted([list(map(spelling, ts)) for ts in matches], key=",".join)
            expected = dict(context, candidates=len(vectors), candidateInputs=vectors)
            require(len(vectors) > 1 and "visibleMissing" not in report and report["visibleAmbiguity"] == expected,
                    (mode, case, expected, report))
        else:
            require(not matches and "visibleAmbiguity" not in report and report["visibleMissing"] == context,
                    (mode, case, context, report))
        return dict(report, assurance="executable", status="rejected")
    _, oid, mod, coll, ns, name, args, procedure = observed
    vector = tuple(names[t] for t in args)
    require(name == case.name and mod == -1 and vector in matches and ns in path
            and (procedure is not None) == (ns == "pg_catalog"), (mode, case, observed, matches))
    expected = dict(context, kind="function", schema=ns, inputs=list(map(spelling, vector)),
                    stockOid=procedure, result=spelling(names[oid]))
    column = dict(name="v", type=LABELS.get(names[oid], spelling(names[oid])), nullable=True)
    require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
            and report["typePrecision"] == "exact" and report["catalogUnchanged"]
            and "visibleMissing" not in report and "visibleAmbiguity" not in report and "diagnostic" not in report
            and report["visibleRoutine"] == expected and report["outputColumns"] == [column]
            and report["outputCollations"] == [coll], (mode, case, expected, column, coll, report))
    return dict(report, assurance="executable", status="checked", evidence="checker-acceptance", typePrecision="family")


def check_mode(mode, items, canonical, rows, old, native_rows, names, stock, edges, binary, snapshot, definitions):
    from check_session_parameters_cli import direct

    transitions, winners, states = Counter(), Counter(), Counter()
    samples = 0
    for case, rendered, report, before, observed in zip(items, canonical, rows, old, native_rows, strict=True):
        checked = verify(case, mode, report, observed, names, stock, edges)
        state = observed[0]
        states[state] += 1
        action = "resolved" if before["status"] == "unsupported" else "retained"
        transitions[action + "/" + state] += 1
        if state == "00000":
            winners[observed[4]] += 1
        if ((case.group == "literal" and case.marked == (UNKNOWN in case.actual))
                or (case.group == "distinct" and case.name == "cos" and case.marked and state == "42725")
                or (case.group == "missing" and case.actual == ("uuid", UNKNOWN) and not case.marked)):
            schema = dict(tables=[], routineRegistry=dict(searchPath=PATHS[mode],
                                                         definitions=definitions[case.name, case.overloads]))
            snapshot.write_text(json.dumps(schema))
            for sql in (case.sql, rendered):
                require(direct(binary, snapshot, sql, "contract") == report, (mode, sql, report))
                require(direct(binary, snapshot, sql, "checked") == checked, (mode, sql, checked))
                samples += 2
    require(samples == 16 and states == {"00000": 1856, "42725": 22, "42883": 22}
            and transitions == {"resolved/00000": 1854, "resolved/42725": 20, "resolved/42883": 22,
                                "retained/00000": 2, "retained/42725": 2}, (mode, samples, states, transitions))
    return dict(nativeStates=states, nativeWinners=winners, transitions=transitions, assuranceChecks=samples,
                reportsSha256=fingerprint(rows), priorReportsSha256=fingerprint(old))


def check(binary, bins, snapshot, prior_binary=None):
    start = digest(binary)
    reports, before = {}, {}
    if prior_binary:
        require(digest(prior_binary) == PRIOR, "unexpected predecessor")
    with local_cluster(bins) as db:
        items, definitions, vectors, types, stock, edges = setup(db)
        require(fingerprint(sorted(vectors.items())) == VECTORS and len(vectors) == 31928, "cast population changed")
        sources = fingerprint([(c.sql, definitions[c.name, c.overloads]) for c in items])
        require(sources == SOURCES and len(items) == len({(c.sql, c.overloads) for c in items}) == 1900,
                "witnesses or registry changed")
        for mode, path in PATHS.items():
            syntax, canonical, reports[mode] = replay(binary, snapshot, items, definitions, path)
            require(syntax == SYNTAX, ("typed syntax changed", mode))
            before[mode] = [prior(c, r) for c, r in zip(items, reports[mode], strict=True)]
            if prior_binary:
                require(replay(prior_binary, snapshot, items, definitions, path) == (syntax, canonical, before[mode]),
                        ("unexpected prior reports", mode))
        require(fingerprint(before) == PRIOR_REPORTS, "prior reports or retained controls changed")
        observed = observations(db, items, definitions, canonical)
        require(fingerprint(observed) == NATIVE, "native outcomes or descriptors changed")
    names = {oid: name for oid, name, *_ in types}
    profiles = {mode: check_mode(mode, items, canonical, reports[mode], before[mode], observed[mode],
                                 names, stock, edges, binary, snapshot, definitions) for mode in PATHS}
    require(digest(binary) == start and (not prior_binary or digest(prior_binary) == PRIOR), "parser changed")
    sampled = [(c.name, c.actual) for c in items if c.group in ("known", "mixed")]
    represented = {edge for key in sampled for edge in vectors[key]}
    require({(n, len(a)) for n, a in sampled} == {(n, len(a)) for n, a in vectors}
            and represented == {edge for values in vectors.values() for edge in values},
            "an eligible name, arity or cast has no witness")
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                postgresSha256=digest(bins / "postgres"), serverVersion=160015, inventorySha256=catalog.INVENTORY,
                typesSha256=catalog.TYPES, castsSha256=catalog.CASTS, vectorsSha256=VECTORS, sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, priorReportsSha256=PRIOR_REPORTS, nativeSha256=NATIVE,
                population=len(vectors), castEdges=len(represented), eligibleNames=len({n for n, _ in vectors}),
                eligibleArities=len({(n, len(args)) for n, args in vectors}),
                programs=len(items), distinctSql=len({c.sql for c in items}), marked=sum(c.marked for c in items),
                groups=Counter(c.group for c in items), names=len({c.name for c in items}),
                contexts=len(items) * len(PATHS), paths=PATHS, profiles=profiles,
                nativeChecks=2 * len(items) * len(PATHS), typedChecks=2 * len(items) * len(PATHS),
                assuranceChecks=sum(p["assuranceChecks"] for p in profiles.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = check(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json", opts.prior_binary)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "visible implicit contexts",
          {k: v["transitions"] for k, v in report["profiles"].items()})
