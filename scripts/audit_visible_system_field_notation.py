#!/usr/bin/env python3
"""Audit 1,536 field-notation contexts on PostgreSQL 16.15.

This supplemental inventory separates duplicate output names from direct
projections and reports their intersection. The zero-based indices in
deferredGroups select entries from inventory(table) for further work.
"""
import argparse
from collections import Counter, defaultdict
from itertools import product
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from typing import NamedTuple

import check_visible_system_correlated_notation_cli as notation
import check_visible_system_correlated_scopes_cli as scopes
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

CONTEXTS = "c496f18362c7be62225b3c603da0785a58542a420ea5000de09f051595afbfba"
SOURCES = "fa6dcf3a236a6eb89d67dd9189bf03073a840dcce26cd87ea145fd8e294b71d5"
NATIVE = "f93cc80ea9a7961ac5badd62505075cb9be6fb0fc8faf437b760c22aa55d0b0c"
PENDING = "344c43cbf07b32800d52d4ff827358e4bf40be4ab458a8e763a0bd4c15ec4319"
STATES = {"00000": 405, "42702": 276, "42703": 192, "42803": 88, "42804": 458, "42883": 117}
OPEN = {"00000": 83, "42702": 181, "42883": 12}
REASONS = {"correlated_exists": 154, "system_column": 66, "function_signature": 54, "whole_row_function": 2}
GROUPS = {"duplicateExists": 168, "duplicateDirect": 13, "ordinaryDirect": 93, "computedDirect": 2}

# Effective ctid position and type after applying any column alias list.
# A zero position represents the whole anonymous record for d.ctid.
DERIVED = {
    "sameName": ("(SELECT 1 AS d) AS d", 0, 2249),
    "renamed": ("(SELECT 1 AS i) AS d(ctid)", 1, 23),
    "integer": ("(SELECT 1 AS ctid) AS d", 1, 23),
    "second": ("(SELECT 1 AS d, 2 AS ctid) AS d", 2, 23),
    "text": ("(SELECT 'text' AS ctid) AS d", 1, 25),
    "boolean": ("(SELECT true AS ctid) AS d", 1, 16),
    "duplicate": ("(SELECT 1 AS ctid,2 AS ctid) AS d", None, None),
    "hidden": ("(SELECT 1 AS ctid) AS d(i)", 0, 2249),
}
ROUTINES = ("sys_score", "public.sys_score", "pg_catalog.quote_literal", "pg_catalog.count",
            "abs", "pg_catalog.pg_typeof")
TYPES = {16: "bool", 20: "bigint", 23: "int32", 25: "text", 2206: "regtype"}


class Case(NamedTuple):
    source: str
    argument: str
    routine: str
    form: str
    sql: str


def programs():
    for source, arg, routine in product(DERIVED, ("d.ctid", "ctid"), ROUTINES):
        relation = DERIVED[source][0]
        pred = f"{routine}({arg})"
        local = f"EXISTS (SELECT 1 FROM {relation} WHERE {pred})"
        remote = f"EXISTS (SELECT 1 WHERE {pred})"
        crossed = scopes.SRC + " CROSS JOIN " + relation
        for form, sql in (
            ("local", f"SELECT {local} AS v FROM {scopes.SRC}"),
            ("outer", f"SELECT {remote} AS v FROM {crossed}"),
            ("direct", f"SELECT {pred} AS v FROM {crossed}"),
            ("filter", f"SELECT 1 AS v FROM {crossed} WHERE {remote}"),
            ("intermediate", f"SELECT EXISTS (SELECT 1 FROM {relation} WHERE {remote}) AS v FROM {scopes.SRC}"),
            ("deep", f"SELECT EXISTS (SELECT 1 WHERE {remote}) AS v FROM {crossed}"),
            ("localList", f"SELECT {local} AS v FROM {scopes.COMMA}"),
            ("outerList", f"SELECT {remote} AS v FROM {scopes.SRC}, {relation}"),
        ):
            yield Case(source, arg, routine, form, sql)


def batches(table):
    cases = list(programs())
    for schema in ("public", "pg_catalog"):
        registry = dict(searchPath=[schema], definitions=notation.matrix.definitions("anyelement") + scopes.extra_functions())
        yield schema, dict(tables=[dict(table, exposeUnqualified=schema == "public")], routineRegistry=registry), cases


def inventory(table):
    for _, ctx, cases in batches(table):
        for case in cases:
            yield ctx, case.sql


def category(case):
    if case.source == "duplicate":
        return "duplicateDirect" if case.form == "direct" else "duplicateExists"
    require(case.form == "direct", ("unexpected residual class", case))
    return "ordinaryDirect" if DERIVED[case.source][1] else "computedDirect"


def variable(case):
    """The sole Var explicitly referenced by a successful query."""
    _, attno, oid = DERIVED[case.source]
    require(attno is not None, ("accepted duplicate fields", case))
    if case.argument == "ctid" and attno == 0:
        # Bare names can reach a physical attribute in a comma list or
        # across query levels. A CROSS JOIN hides implicit attributes.
        require(case.form in ("local", "intermediate", "outerList"), case)
        return 1, -1, 27, 2 if case.form == "intermediate" else 1
    varno = 1 if case.form in ("local", "localList", "intermediate") else 2
    depth = {"local": 0, "localList": 0, "direct": 0, "deep": 2}.get(case.form, 1)
    return varno, attno, oid, depth


def expected_calls(schema, case, var):
    _, attno, oid, depth = var
    ns, _, name = case.routine.rpartition(".")
    if attno == -1:
        require(name in ("sys_score", "abs"), case)
        bound = notation.matrix.binding("anyelement", [schema], name, "ctid", ns or None, ("00000", [("v", 16)]))
        fact, = bound["visibleSystemCalls"]
        return [dict(fact, relationAlias="src", correlationDepth=depth)]
    entries = []
    if attno == 0:
        require(schema == "public", ("hidden field routine", case))
        entries.append(notation.argument("ctid", "record", oid, depth=depth))
        oid = 16
    # Exact stock declarations beat the polymorphic application overload.
    stock, formal, result = {
        "quote_literal": (1283, 25, 25) if oid == 25 else (1285, 2283, 25),
        "pg_typeof": (1619, 2276, 2206),
        "count": (2147, 2276, 20),
        "abs": (1397, 23, 23) if oid == 23 else (None, 2283, 16),
    }.get(name, (None, 2283, 16))
    require(stock or ns == "public" or schema == "public", ("hidden application", case))
    entry = notation.argument(name, "result" if entries else "column", oid, depth=depth,
                              column=None if entries else "ctid", result=result, stock=stock)
    entry.update(inputOid=formal, callSchema=ns or None, kind="aggregate" if name == "count" else "function",
                 searchPath=["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
    return entries + [entry]


def view(db, sql, apps, var, facts, output, count):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        columns = db.execute("""
            SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
             WHERE attrelid='pg_temp.observed'::regclass AND attnum>0""").fetchall()
        rows = db.execute("SELECT v FROM observed").fetchall()
    # Generated join aliases have negative locations. Only the expression's
    # explicit Var carries a source location and witnesses the call argument.
    variables = [tuple(map(int, v)) for v in re.findall(
        r":varno (\d+) :varattno (-?\d+) :vartype (\d+) [^{}]*?:varlevelsup (\d+) "
        r":varnosyn \d+ :varattnosyn -?\d+ :location \d+", tree)]
    functions = [tuple(map(int, f)) for f in re.findall(r":funcid (\d+) :funcresulttype (\d+)", tree)]
    aggregates = [tuple(map(int, f)) for f in re.findall(r":aggfnoid (\d+) :aggtype (\d+)", tree)]
    expected, aggs = [], []
    for fact in reversed(facts):
        proc = fact["stockOid"] or apps[fact["name"]]
        (aggs if fact["kind"] == "aggregate" else expected).append((proc, fact["resultOid"]))
    require(variables == [var] and functions == expected and aggregates == aggs
            and columns == [("v", output, 100 if output == 25 else 0)]
            and len(rows) == count and all(v is not None for v, in rows),
            ("unexpected stored query", sql, variables, functions, aggregates, columns, rows))
    return rows


def success(db, schema, case, row, native, apps):
    var = variable(case)
    facts = expected_calls(schema, case, var)
    direct = case.form == "direct"
    output = facts[-1]["resultOid"] if direct else (23 if case.form == "filter" else 16)
    require(native == ("00000", [("v", output)]) and (direct or facts[-1]["resultOid"] == 16), (case, native))
    count = 1 if output == 20 else (4 if case.form == "localList" else 2)
    left, right = [view(db, sql, apps, var, facts, output, count) for sql in (case.sql, row["canonical"])]
    require(left == right, ("changed rows on rendering", case))
    doc = row["static"]
    if doc["status"] == "valid":
        # The basic and aggregate profiles can already describe a direct
        # stock call on an ordinary field without registry-specific JSON.
        if direct and var[1] > 0:
            require(facts[-1]["stockOid"] is not None, case)
            profile = "sqlean-pg16-aggregate-v0.1" if output == 20 else "sqlean-basic-select-v0.37"
            expected = {}
        else:
            profile = notation.PROFILE
            expected = {"visibleRoutines": [], "visibleSystemCalls" if var[1] == -1 else "visibleArgumentCalls": facts}
            require(doc.get("externalConditions"), case)
        visible = {k: v for k, v in doc.items() if k.startswith("visible")}
        nullable = direct and (var[1] == 0 or output == 25)
        require(doc["profile"] == profile and doc["assurance"] == "declarative" and doc["catalogUnchanged"]
                and doc["typePrecision"] == "exact" and doc["evidence"] == "declarative-derivation"
                and doc["outputColumns"] == [dict(name="v", type=TYPES[output], nullable=nullable)]
                and doc["outputCollations"] == ["default" if output == 25 else None]
                and visible == expected and "diagnostic" not in doc, (case, expected, doc))
    return var, facts, output, count


def check(case, doc, state):
    status = doc["status"]
    if status == "valid":
        require(state == "00000", ("unsafe acceptance", case, state, doc))
        return status, None
    diagnostic = doc["diagnostic"]
    code = diagnostic["code"]
    require(status in ("unsupported", "invalid") and code and doc["evidence"] == "none"
            and "outputColumns" not in doc and "outputCollations" not in doc, ("unexpected report", case, doc))
    if status == "invalid":
        generic = (code == "column_binding" and case.source == "duplicate" and case.form == "direct"
                   and diagnostic["message"] == "Column 'ctid' must resolve to exactly one visible binding"
                   and state == "42702")
        require(state != "00000" and (code == "postgresql." + state or generic),
                ("incorrect rejection", case, state, diagnostic))
    return status, code


def audit(binary, bins):
    start, pg = digest(binary), digest(bins / "postgres")
    inputs, native, syntax, reports, bindings = [], [], [], [], []
    statuses, decided, deferred, reasons, classes, diagnostics = (Counter() for _ in range(6))
    paths, by_call, by_source, by_form, profiles = {}, Counter(), Counter(), Counter(), Counter()
    unresolved = defaultdict(list)
    with TemporaryDirectory() as tmp, calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        table = notation.setup(db)
        apps = notation.install(db)
        for schema, ctx, cases in batches(table):
            db.execute("SET LOCAL search_path TO " + schema)
            effective, = db.execute("SELECT current_schemas(true)").fetchone()
            require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
                    and calls.table_snapshot(db) == ctx["tables"][0], (schema, effective))
            counts = paths[schema] = dict(statuses=Counter(), deferredStates=Counter(), reasons=Counter())
            catalog = Path(tmp) / f"{schema}.json"
            for offset in range(0, len(cases), 96):
                chunk = cases[offset:offset+96]
                rows = calls.replay(binary, catalog, ctx, [case.sql for case in chunk])
                for case, row in zip(chunk, rows, strict=True):
                    ident = key(ctx, case.sql)
                    doc = row["static"]
                    observed = calls.observe(db, case.sql)
                    state, columns = observed
                    require(observed == calls.observe(db, row["canonical"]) and (state == "00000" or not columns),
                            ("native round trip", case, observed))
                    status, code = check(case, doc, state)
                    statuses[status] += 1
                    counts["statuses"][status] += 1
                    if state == "00000":
                        bindings.append((ident, success(db, schema, case, row, observed, apps)))
                    if status == "unsupported":
                        group = category(case)
                        unresolved[group, state, code].append(len(inputs))
                        classes[group] += 1
                        reasons[code] += 1
                        deferred[state] += 1
                        counts["deferredStates"][state] += 1
                        counts["reasons"][code] += 1
                        by_call[case.routine] += 1
                        by_source[case.source] += 1
                        by_form[case.form] += 1
                    else:
                        decided[state] += 1
                        if status == "valid":
                            profiles[doc["profile"]] += 1
                        else:
                            diagnostics[code] += 1
                    inputs.append((ident, schema, *case))
                    native.append(observed)
                    syntax.append((row["ast"], row["canonical"]))
                    reports.append((ident, status, code, fingerprint(doc)))
    groups = []
    for (group, state, code), indices in sorted(unresolved.items()):
        ident, schema, *_, sql = inputs[indices[0]]
        groups.append(dict(category=group, reason=code, sqlstate=state, contexts=len(indices), indices=indices,
                           example=dict(context=ident, searchPath=[schema], sql=sql)))
    pending = sorted(inputs[i][0] for group in groups for i in group["indices"])
    ids, texts = {item[0] for item in inputs}, {item[-1] for item in inputs}
    hashes = tuple(map(fingerprint, [sorted(ids), inputs, native, pending]))
    require(len(ids) == len(inputs) == 1536 and len(texts) == 768 and hashes == (CONTEXTS, SOURCES, NATIVE, PENDING),
            ("changed field notation sample", hashes))
    require(statuses == {"valid": 322, "invalid": 938, "unsupported": 276} and diagnostics["column_binding"] == 11
            and len(bindings) == 405 and profiles[notation.PROFILE] == 297 and decided + deferred == STATES
            and deferred == OPEN and reasons == REASONS and classes == GROUPS
            and len(pending) == len(set(pending)) == sum(deferred.values()) == sum(classes.values())
            == sum(by_form.values()) == sum(by_source.values()) == sum(by_call.values()),
            ("changed audit counts", statuses, diagnostics, profiles, decided, deferred, classes, reasons))
    require(start == digest(binary) and pg == digest(bins / "postgres"), "changed executable during audit")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, driverSha256=digest(Path(__file__)),
                notationDriverSha256=digest(Path(notation.__file__)), scopeDriverSha256=digest(Path(scopes.__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), matrixDriverSha256=digest(Path(notation.matrix.__file__)),
                supplemental=True, contexts=len(ids), distinctSources=len(texts), contextsSha256=CONTEXTS,
                sourcesSha256=SOURCES, nativeSha256=NATIVE, syntaxSha256=fingerprint(syntax),
                reportsSha256=fingerprint(reports), bindingsSha256=fingerprint(bindings),
                typedChecks=2*len(ids), nativeChecks=2*len(ids), canonicalStateDifferences=0,
                viewChecks=2*len(bindings), rowChecks=2*len(bindings), validProfiles=profiles,
                nativeStates=decided+deferred, statuses=statuses, decided=sum(decided.values()), decidedStates=decided,
                rejectionDiagnostics=diagnostics, deferred=len(pending), deferredStates=deferred, reasons=reasons,
                deferredContextsSha256=PENDING, deferredGroups=groups, deferredByCategory=classes,
                deferredByCall=by_call, deferredByForm=by_form, deferredBySource=by_source, bySearchPath=paths,
                deferredOverlap=dict(duplicateLabels=by_source["duplicate"], directProjections=by_form["direct"],
                                     both=classes["duplicateDirect"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    result = audit(args.binary, args.local_bin)
    if args.report_json:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "supplemental field-notation contexts,", result["decided"], "decided,",
          result["deferred"], "deferred")
