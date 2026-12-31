#!/usr/bin/env python3
"""Compare explicit composite calls with PostgreSQL 16.15 on two search paths.

Check the actual routine OIDs and input variables stored in temporary views.
No function bodies are executed. Check rejected queries with Parse/Describe
and check the original controls for namespace, record and system-column binding.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_visible_row_notation import observe
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_nominal_fields_cli import COLUMNS, TABLES, sources
from check_visible_row_fields_cli import inspect, lookup, verify
from check_visible_table_expressions_cli import replay, visible_functions
from check_visible_variadic_cli import TYPES
from fixed_scalar_overloads import prior_guard

PRIOR = "8be8ba8f1f4232982c765a9e75edfa855ba3fbd0569271c339ff99bf508e7c02"
SOURCES = "b403faa8e834d90b2741e09cd483fd253ebeb35ba189ea5d1439da446cbf5b65"
SYNTAX = "43e7857c4288daf7385261a46158152484d5d89113eef038d9b6ea408ba2a389"
NATIVE = "0942a37e57685a21b790186827d663beac1643ba0bd02ec6fafe553a9d30fefe"
BEFORE = "017f0e08052356310041d2b9e143a5f2d719944edd02656452a52afdd94fe121"
PATHS = {"implicit": ["public", "alt"], "altFirst": ["alt", "public", "pg_catalog"]}
PRIMARY = "public.measurements AS m"
SHADOW = "public.measurements AS m(m, flag, label, score)"
ROW = '"public"."measurements"'
DEFERRED = {
    "missingQualified": ("SELECT alt.score(m.*) FROM public.measurements AS m", "42883"),
    "derived": ("SELECT public.score(v) FROM (VALUES (1)) AS v(i)", "42846"),
    "identity": ("SELECT public.score(m.*) FROM public.readings AS m", "42883"),
    "system": ("SELECT abs(ctid) FROM public.measurements AS ctid", "42883"),
}


def definitions():
    for signature, result in (
        ("public.score(public.measurements)", "integer"),
        ("hidden.score(public.measurements)", "text"),
        ("public.weight(public.measurements)", "bigint"),
        ("public.weight(public.readings)", "text"),
        ("public.active(public.measurements)", "boolean"),
        ("public.abs(integer)", "integer"),
        ("public.abs(public.measurements)", "text"),
        ("public.lower(text)", "text"),
        ("public.count(public.measurements)", "integer"),
        ("public.array_agg(public.measurements)", "text"),
        ("public.rank(public.measurements)", "integer"),
        ("public.to_json(public.measurements)", "boolean"),
        ("public.adjusted(public.measurements, integer DEFAULT 1, text DEFAULT NULL)", "integer"),
        ("public.pack(VARIADIC public.measurements[])", "text"),
        ("public.pack(public.measurements)", "integer"),
        ("alt.pack(VARIADIC public.measurements[])", "bigint"),
        ("public.price(public.measurements, integer DEFAULT 0)", "integer"),
        ("alt.price(public.measurements)", "text"),
        ("public.split(public.measurements, integer DEFAULT 1)", "integer"),
        ("public.split(public.measurements, text DEFAULT NULL)", "text"),
        ("alt.split(public.measurements)", "bigint"),
        ("public.frame(public.measurements)", "integer"),
    ):
        window = " WINDOW" if signature.startswith("public.frame(") else ""
        yield f"CREATE FUNCTION {signature} RETURNS {result} LANGUAGE SQL{window} AS $$SELECT NULL::{result}$$"
    yield "CREATE PROCEDURE public.log_row(public.measurements) LANGUAGE SQL AS $$SELECT 1$$"


def cases():
    # The metadata specifies the spelling. PostgreSQL's stored view supplies
    # the selected function independently, including default and variadic use.
    for key, expression, source, schema, argument in (
        ("row", "weight(m)", PRIMARY, None, "row"),
        ("star", "weight(m.*)", PRIMARY, None, "star"),
        ("qualified", "public.weight(m)", PRIMARY, "public", "row"),
        ("qualifiedStar", "public.weight(m.*)", PRIMARY, "public", "star"),
        ("offPath", "hidden.score(m.*)", PRIMARY, "hidden", "star"),
        ("qualifiedSource", "public.score(public.measurements.*)", "public.measurements", "public", "star"),
        ("sameShape", "weight(m)", "public.readings AS m", None, "row"),
        ("nested", "lower(weight(m.*))", "public.readings AS m", None, "star"),
        ("sameNameAsColumn", "score(m)", PRIMARY, None, "row"),
        ("starForcesRow", "abs(m.*)", SHADOW, None, "star"),
        ("systemStar", "abs(ctid.*)", "public.measurements AS ctid", None, "star"),
        ("columnWins", "abs(m)", SHADOW, None, None),
        ("alias", "score(r)", "public.measurements AS r", None, "row"),
        ("unaliased", "public.score(measurements.*)", "public.measurements", "public", "star"),
        ("scalarSibling", "lower(abs(m))", PRIMARY, None, "row"),
        ("cast", "lower(weight(m.*)::text)", PRIMARY, None, "star"),
        ("predicate", "m.i", PRIMARY + " WHERE active(m.*)", None, "star"),
        ("sort", "m.label", PRIMARY + " ORDER BY score(m)", None, "row"),
        ("aggregateName", "count(m)", PRIMARY, None, "row"),
        ("aggregateNameStar", "array_agg(m.*)", PRIMARY, None, "star"),
        ("aggregateInFilter", "m.i", PRIMARY + " WHERE count(m.*) > 0", None, "star"),
        ("windowName", "rank(m)", PRIMARY, None, "row"),
        ("polymorphic", "to_json(m.*)", PRIMARY, None, "star"),
        ("defaults", "adjusted(m)", PRIMARY, None, "row"),
        ("fixedVsVariadic", "pack(m)", PRIMARY, None, "row"),
        ("fixedQualified", "public.pack(m.*)", PRIMARY, "public", "star"),
        ("variadicQualified", "alt.pack(m)", PRIMARY, "alt", "row"),
        ("defaultPath", "price(m.*)", PRIMARY, None, "star"),
        ("defaultQualified", "public.price(m)", PRIMARY, "public", "row"),
        ("otherQualified", "alt.price(m.*)", PRIMARY, "alt", "star"),
        ("ambiguousPath", "split(m)", PRIMARY, None, "row"),
        ("ambiguousQualified", "public.split(m.*)", PRIMARY, "public", "star"),
        ("uniqueQualified", "alt.split(m)", PRIMARY, "alt", "row"),
        ("window", "frame(m)", PRIMARY, None, "row"),
        ("procedure", "public.log_row(m.*)", PRIMARY, "public", "star"),
        ("badPredicate", "m.i", PRIMARY + " WHERE weight(m)", None, "row"),
        ("grouped", "weight(m), m.json_agg", PRIMARY, None, "row"),
    ):
        yield key, f"SELECT {expression} FROM {source}", schema, argument


def catalog(db, path, identities):
    facts = {}
    labels = {oid: f'"public"."{name}"' for name, oid in identities.items()}
    records = db.execute("""
        SELECT p.oid, n.nspname, p.proname, p.prokind, p.proargtypes::oid[],
               p.provariadic, p.pronargdefaults, p.prorettype
          FROM pg_catalog.pg_proc p JOIN pg_catalog.pg_namespace n ON n.oid=p.pronamespace
         WHERE n.nspname IN ('public','alt','hidden')""").fetchall()
    require(len(records) == len(list(definitions())), records)
    for oid, ns, name, kind, args, variadic, defaults, result in records:
        if not variadic and args[0] not in labels:
            continue
        if variadic:
            require(len(args) == 1 and db.execute("SELECT typarray FROM pg_type WHERE oid=%s",
                                                   (variadic,)).fetchone() == (args[0],), args)
            inputs = [labels[variadic] + "[]"]
        else:
            require(len(args) == defaults + 1, (name, args, defaults))
            inputs = [labels[args[0]], *(TYPES[t] for t in args[1:])]
        facts[oid] = dict(name=name, schema=ns, searchPath=path, stockOid=None, inputs=inputs,
                          kind={"f": "function", "p": "procedure", "w": "window"}[kind],
                          result=TYPES[result] if kind != "p" else None, variadic=bool(variadic))
        if defaults:
            facts[oid]["omittedDefaults"] = defaults
    return facts


def native(db, path, tables, items):
    identities = sources(db, tables)
    facts = {**lookup(db), **catalog(db, path, identities)}
    functions = visible_functions(db, path)
    failures = {"ambiguousQualified": "42725", "procedure": "42809", "window": "42809",
                "badPredicate": "42804", "grouped": "42803"}
    if path.index("public") < path.index("alt"):
        failures["ambiguousPath"] = "42725"
    result = {}
    for key, _, ns, argument in cases():
        sql = items[key]
        state, columns = observe(db, sql)
        require(state == failures.get(key, "00000"), (key, sql, state))
        calls, rows, outputs, variables = [], [], [], []
        if state == "42725":
            split = [f for f in facts.values() if f["name"] == "split" and f["schema"] == "public"]
            require(len(split) == 2 and all(f["omittedDefaults"] == 1 for f in split), split)
            rows = [dict(kind="ambiguous", name="split", schema="public", qualifier="m",
                         searchPath=path, inputs=[ROW], candidates=2)]
        elif state == "42809":
            name = "frame" if key == "window" else "log_row"
            fact, = [f for f in facts.values() if f["name"] == name]
            rows = [dict(fact, qualifier="m")]
        elif state == "42803":
            # Read each binding in isolation because the complete target
            # list mixes a free row with an aggregate of its entire group.
            for term in ("weight(m)", "m.json_agg"):
                probe = "SELECT " + term + " FROM " + PRIMARY
                ok, fields = observe(db, probe)
                require(ok == "00000", probe)
                _, bound, _, _ = inspect(db, probe, fields, functions, facts, identities["measurements"])
                rows.extend(bound)
            require([r["kind"] for r in rows] == ["function", "aggregate"], rows)
        else:
            # Project the offending predicate separately to observe its type.
            if state == "42804":
                sql = "SELECT weight(m) FROM " + PRIMARY
                ok, columns = observe(db, sql)
                require(ok == "00000" and columns == [("weight", 20)], (key, columns))
            table = "readings" if key in ("sameShape", "nested") else "measurements"
            calls, rows, outputs, variables = inspect(db, sql, columns, functions, facts, identities[table])
            variables = [(i, table if i == 0 else t) for i, t in variables]
            if key == "columnWins":
                require(not rows and variables == [(1, 23)], (key, variables))
            else:
                require(len(rows) == 1 and (0, table) in variables, (key, rows, variables))
            if state == "42804":
                outputs = []
        for row in rows:
            if row.get("stockOid") is None:
                row.update(callSchema=ns, argument=argument)
                if key == "qualifiedSource":
                    row["sourceSchema"] = "public"
        result[key] = dict(sqlstate=state, calls=calls, rowFields=rows, columns=outputs, variables=variables)
    return result


def previous(key, argument):
    """Recover the old deferral separately from checked-tier fallbacks."""
    if key in ("nested", "starForcesRow", "systemStar", "scalarSibling", "cast", "system"):
        return prior_guard("select", {})
    profile = ("sqlean-pg16-aggregate-v0.1" if key in ("aggregateName", "aggregateNameStar")
               else "sqlean-basic-select-v0.37")
    if key == "polymorphic":
        code = "function_signature"
        message = "An array or JSON function has a competing signature on the supplied search path"
    elif key == "derived":
        code = "function_signature"
        message = "User-defined functions and other built-ins require a separate signature profile"
    elif key == "aggregateInFilter":
        code = "aggregate"
        message = "Independent aggregate and grouped-query rules are not implemented yet"
    elif argument == "star":
        code = "pg_scalar_operands"
        message = "Additional PostgreSQL type or literal conversion evidence is required"
    else:
        code = "whole_row_reference"
        message = "This whole-row reference requires a named or function result descriptor"
    contract = dict(assurance="declarative", status="unsupported", profile=profile, evidence="none",
                    diagnostic=dict(code=code, message=message))
    if key in ("polymorphic", "aggregateNameStar"):
        checked = dict(contract, assurance="executable")
    else:
        checked = dict(assurance="executable", status="rejected", profile="sqlean-expanded-v0", evidence="none",
                       diagnostic=dict(code="expanded.rejected",
                                       message="schema-aware catalogs require the independent SELECT contract"))
    return contract, contract, checked


def run(binary, bins, snapshot, prior=None):
    start = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "unexpected predecessor")
    ddl = list(definitions())
    tables = [dict(name=t, schema="public", exposeUnqualified=True,
                   columns=[dict(name=n, type=ty, nullable=True) for n, ty in COLUMNS]) for t in TABLES]
    items = {k: sql for k, sql, _, _ in cases()} | {k: sql for k, (sql, _) in DEFERRED.items()}
    require(fingerprint([ddl, tables, list(cases()), DEFERRED]) == SOURCES
            and len(items) == len(set(items.values())) == 41, "changed explicit call inputs")
    before, after, observed, profiles = {}, {}, {}, {}
    resolved, reasons = Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE SCHEMA alt")
        db.execute("CREATE SCHEMA hidden")
        for table in TABLES:
            db.execute(f"CREATE TABLE public.{table} (" + ", ".join(f"{n} {t}" for n, t in COLUMNS) + ")")
        for definition in ddl:
            db.execute(definition)
        for mode, search in PATHS.items():
            db.execute("SET LOCAL search_path TO " + ", ".join(search))
            path = search if "pg_catalog" in search else ["pg_catalog", *search]
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,), path)
            schema = dict(tables=tables, routineRegistry=dict(searchPath=search, definitions=ddl))
            canonical, after[mode] = replay(binary, snapshot, schema, items, SYNTAX)
            observed[mode] = native(db, path, tables, items)
            require(native(db, path, tables, canonical) == observed[mode], (mode, "native spelling mismatch"))
            before[mode] = []
            changes, kinds = Counter(), Counter()
            for key, _, _, argument in cases():
                i = len(before[mode])
                fact = observed[mode][key]
                verify(key, fact, after[mode][i])
                state = fact["sqlstate"]
                if key == "columnWins":
                    before[mode].extend(after[mode][i:i+2])
                    changes["retained/" + state] += 1
                else:
                    old = previous(key, argument)
                    before[mode].extend([old, old])
                    changes["resolved/" + state] += 1
                    resolved[state] += 1
                    reasons[old[1]["diagnostic"]["code"]] += 1
                    kinds.update(f["kind"] for f in fact["rowFields"])
            # A missing qualified routine cannot silently use a different
            # schema. A derived row and a different table cannot stand in
            # for the nominal input. The system column wins over a bare alias.
            for key, (sql, state) in DEFERRED.items():
                i = len(before[mode])
                require(observe(db, sql) == observe(db, canonical[key]) == (state, []), (key, state))
                _, report, checked = after[mode][i]
                require(report["status"] == "invalid" and report["diagnostic"]["code"] == "postgresql." + state
                        and checked == dict(report, assurance="executable", status="rejected"), (key, report, checked))
                if key == "derived":
                    field, = report["visibleRowFields"]
                    require(field["inputs"] == [ROW] and field["recordInputs"] == ["integer"]
                            and field["schema"] == field["callSchema"] == "public"
                            and field["name"] == "score" and field["argument"] == "row", (key, field))
                else:
                    if key == "system":
                        expected = dict(name="abs", callSchema=None, systemColumn="ctid", inputs=["tid"])
                    else:
                        table, ns = ("readings", "public") if key == "identity" else ("measurements", "alt")
                        expected = dict(name="score", qualifier="m", argument="star", callSchema=ns,
                                        inputs=[f'"public"."{table}"'])
                    require(report["visibleMissing"] == dict(expected, searchPath=path, variadicNotation=False)
                            and "visibleRowFields" not in report, (key, report))
                old = previous(key, "star" if key in ("identity", "missingQualified") else None)
                reasons[old[1]["diagnostic"]["code"]] += 1
                before[mode].extend([old, old])
                changes["resolved/" + state] += 1
                resolved[state] += 1
            if prior:
                require(replay(prior, snapshot, schema, items, SYNTAX) == (canonical, before[mode]),
                        (mode, "unexpected predecessor replay"))
            profiles[mode] = dict(searchPath=path, transitions=changes, fieldKinds=kinds, observations=observed[mode])
    require(fingerprint(observed) == NATIVE, "changed native bindings or result descriptors")
    require(fingerprint(before) == BEFORE, "changed predecessor reports")
    require(resolved == {"00000": 61, "42725": 3, "42809": 4, "42804": 2, "42803": 2, "42883": 6, "42846": 2}, resolved)
    require(digest(binary) == start and (not prior or digest(prior) == PRIOR), "binary changed during replay")
    total = len(items) * len(PATHS)
    return dict(programs=len(items), contexts=total, tables=tables, registryDefinitions=ddl,
                statements=items, profiles=profiles, unresolvedControls={}, priorReasons=reasons,
                priorDeferred=total-len(PATHS), resolvedStates=resolved, resolvedValid=resolved["00000"],
                resolvedInvalid=sum(resolved.values())-resolved["00000"], retainedValid=len(PATHS),
                retainedInvalid=0, deferred=0, typedChecks=2*total,
                assuranceChecks=4*total, nativeChecks=2*total, witnessChecks=2*(resolved["42804"]+2*resolved["42803"]),
                sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE, priorReportsSha256=BEFORE,
                reportsSha256=fingerprint(after), priorBinarySha256=PRIOR, binarySha256=start,
                driverSha256=digest(Path(__file__)), postgresSha256=digest(bins / "postgres"), serverVersion=160015)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path, help="Verify the pinned reports against the previous binary")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args.binary.resolve(), args.local_bin.resolve(), Path(folder) / "schema.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "explicit row-call contexts,", result["resolvedValid"], "new valid,",
          result["resolvedInvalid"], "new invalid,", result["retainedValid"], "unchanged,",
          result["deferred"], "deferred")
