#!/usr/bin/env python3
"""Check field notation for exact named table arguments on PostgreSQL 16.15.

Two ordinary tables have identical columns but distinct composite identities.
Use the bound calls and whole-row variables in PostgreSQL views to distinguish
them from each other, real columns and polymorphic system declarations.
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
from check_visible_row_fields_cli import inspect, lookup, verify
from check_visible_scalar_catalog_cli import PATHS
from check_visible_table_expressions_cli import replay, visible_functions
from check_visible_variadic_cli import TYPES
from fixed_scalar_overloads import prior_guard

PRIOR = "0904e36a51df3fade647bdf968580feff3dd28738a69d914df06290d6473d111"
SOURCES = "a22c9d3efc2e361f771542a62704824234fb5cdfa0995fed4315f0ee2874bd67"
SYNTAX = "9de98dbf7792b8596648dc25107f849d6fbbc8de6bba78708de19256483c6a94"
BEFORE = "55a0c7b76e3c4e9c2fdc4275d7fe3f6728f43cf5153e1d1717c50902c2a871f4"
NATIVE = "5caf39c7384bd70bd76e68f9b0fe5f6f2fcd7ac95700df6896cf5f6af509a9e9"

COLUMNS = [("i", "integer"), ("flag", "boolean"), ("label", "text"), ("score", "text")]
TABLES = ["measurements", "readings"]
PRIMARY = "measurements AS m"
RENAMED = "measurements AS m(i, flag, label, old_score)"
OTHER = "readings AS m"


def cases():
    tables = [dict(name=name, schema="public", exposeUnqualified=True,
                   columns=[dict(name=n, type=t, nullable=True) for n, t in COLUMNS]) for name in TABLES]
    definitions = []
    for name, inputs, result in (
        ("score", "public.measurements", "integer"),
        ("weight", "public.measurements", "bigint"),
        ("weight", "public.readings", "text"),
        ("active", "public.measurements", "boolean"),
        ("caption", "public.measurements", "text"),
        ("adjusted", "public.measurements, integer DEFAULT 2", "integer"),
        ("to_json", "public.measurements", "text"),
        ("count", "public.measurements", "integer"),
        ("array_agg", "public.measurements", "text"),
        ("rank", "public.measurements", "integer"),
        ("mode", "public.measurements", "boolean"),
        ("first_value", "public.measurements", "text"),
        ("ctid", "public.measurements", "boolean"),
        ("tableoid", "public.measurements", "integer"),
        ("abs", "public.measurements", "integer"),
        ("abs", "integer", "integer"),
        ("lower", "text", "text"),
    ):
        definitions.append(f'CREATE FUNCTION public."{name}"({inputs}) RETURNS {result} '
                           f'LANGUAGE SQL AS $$SELECT NULL::{result}$$')
    items = {}
    for key, expr, source in (
        ("realScore", "lower(m.score)", PRIMARY),
        ("hiddenScore", "m.score, m.old_score", RENAMED),
        ("aliasWins", "lower(m.caption)", "measurements AS m(i, flag, caption)"),
        ("fieldWins", "lower(m.caption)", PRIMARY),
        ("systemCtid", "lower(m.ctid::text)", PRIMARY),
        ("systemTableoid", "lower(m.tableoid::text)", PRIMARY),
        ("bare", "m.weight", PRIMARY),
        ("alternateAlias", "r.weight AS scaled", "public.measurements AS r"),
        ("unaliased", "measurements.weight", "measurements"),
        ("qualified", "public.measurements.weight", "public.measurements"),
        ("otherType", "m.weight", OTHER),
        ("otherNested", "lower(r.weight)", "public.readings AS r"),
        ("otherMissing", "lower(m.caption)", OTHER),
        ("otherStock", "lower(m.to_json::text)", OTHER),
        ("otherAggregate", "lower(m.count::text)", OTHER),
        ("otherWindow", "lower(m.first_value::text)", OTHER),
        ("otherOrdered", "lower(m.mode::text)", OTHER),
        ("otherHypothetical", "lower(m.rank::text)", OTHER),
        ("scalarSibling", "abs(m.i), m.abs", PRIMARY),
        ("sameName", "abs(m.abs)", PRIMARY),
        ("default", "m.adjusted", PRIMARY),
        ("nestedDefault", "abs(m.adjusted)", PRIMARY),
        ("predicate", "m.caption AS title", PRIMARY + " WHERE m.active"),
        ("sort", "lower(m.caption)", PRIMARY + " ORDER BY m.weight"),
        ("predicateAndSort", "m.weight", PRIMARY + " WHERE m.mode ORDER BY m.adjusted"),
        ("wrongPredicate", "m.caption", PRIMARY + " WHERE m.weight"),
        ("scalar", "m.to_json, lower(m.to_json)", PRIMARY),
        ("aggregate", "m.i, m.count, m.array_agg", PRIMARY),
        ("window", "m.first_value, m.rank, m.mode", PRIMARY),
        ("aggregateNameInFilter", "m.i", PRIMARY + " WHERE m.count > 0"),
        ("mixedStock", "m.caption, m.to_jsonb", PRIMARY),
        ("wrongAlias", "lower(measurements.caption)", PRIMARY),
        ("missing", "lower(m.missing_field)", PRIMARY),
    ):
        require(key not in items, key)
        items[key] = f"SELECT {expr} FROM {source}"
    return definitions, tables, items


def sources(db, tables):
    identities = {}
    for table in tables:
        rel, oid = db.execute("""
            SELECT oid, reltype FROM pg_catalog.pg_class
             WHERE relnamespace='public'::regnamespace AND relname=%s
               AND relkind='r' AND pg_catalog.pg_table_is_visible(oid)""", (table["name"],)).fetchone()
        attrs = db.execute("""
            SELECT a.attname, pg_catalog.format_type(a.atttypid, a.atttypmod), NOT a.attnotnull, c.collname
              FROM pg_catalog.pg_attribute a LEFT JOIN pg_catalog.pg_collation c ON c.oid=a.attcollation
             WHERE a.attrelid=%s AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum""", (rel,)).fetchall()
        require(attrs == [(c["name"], c["type"], c["nullable"], "default" if c["type"] == "text" else None)
                          for c in table["columns"]], (table, attrs))
        identities[table["name"]] = oid
    require(len(set(identities.values())) == len(tables), "shared row type")
    return identities


def declarations(db, path, identities):
    facts = lookup(db)
    rows = db.execute("""
        SELECT oid, proname, proargtypes::oid[], pronargdefaults, prorettype
          FROM pg_catalog.pg_proc
         WHERE pronamespace='public'::regnamespace AND prokind='f' AND NOT proretset AND provariadic=0
         ORDER BY oid""").fetchall()
    row_types = {t: f'"public"."{name}"' for name, t in identities.items()}
    require(len(rows) == 17 and sum(args[0] in row_types for _, _, args, _, _ in rows) == 15,
            "unexpected application signatures")
    for oid, name, args, defaults, result in rows:
        if args[0] not in row_types:
            continue
        require(len(args) == defaults + 1, (name, args, defaults))
        inputs = [row_types[args[0]], *(TYPES[t] for t in args[1:])]
        facts[oid] = dict(name=name, schema="public", searchPath=path, kind="function", stockOid=None,
                          inputs=inputs, result=TYPES[result], variadic=False)
        if defaults:
            facts[oid]["omittedDefaults"] = defaults
    return facts


def native(db, path, tables, items):
    identities = sources(db, tables)
    facts = declarations(db, path, identities)
    functions = visible_functions(db, path)
    wrong = {"otherWindow": "first_value", "otherOrdered": "mode", "otherHypothetical": "rank"}
    stock = {f["name"]: dict(f, qualifier="m") for f in facts.values() if f["stockOid"]}
    observed = {}
    for key, sql in items.items():
        state, descriptor = observe(db, sql)
        table = "readings" if key.startswith("other") else "measurements"
        calls, rows, columns, variables = [], [], [], []
        if state == "00000":
            calls, rows, columns, variables = inspect(db, sql, descriptor, functions, facts, identities[table])
            # inspect normalizes the verified cluster-local row OID. Retain
            # the actual table identity separately for these two sources.
            require(all(isinstance(t, str) for i, t in variables if i == 0), (key, variables))
            variables = [(i, table if i == 0 else t) for i, t in variables]
        elif state == "42809":
            rows = [stock[wrong[key]]]
        elif state == "42804" and key == "wrongPredicate":
            # The rejected predicate cannot be stored in a view. Project
            # its value after the original target and check both bindings.
            witness = "SELECT m.caption, m.weight FROM measurements AS m"
            ok, fields = observe(db, witness)
            require(ok == "00000", witness)
            calls, rows, _, _ = inspect(db, witness, fields, functions, facts, identities[table])
        else:
            require(state == {"wrongAlias": "42P01", "missing": "42703", "otherMissing": "42703"}.get(key),
                    (key, sql, state))
        observed[key] = dict(sqlstate=state, calls=calls, rowFields=rows, columns=columns, variables=variables)
    return observed


def previous(sql):
    # The predecessor stopped at the competing scalar name before checking
    # its argument. Otherwise the contract deferred whole-row resolution and
    # the separate checked tier fell back to its schema-aware rejection.
    if "lower(" in sql or "abs(" in sql:
        return prior_guard("select", {})
    message = "A missing qualified scalar column may denote PostgreSQL function-on-row notation"
    contract = dict(assurance="declarative", status="unsupported", evidence="none",
                    profile="sqlean-basic-select-v0.37", diagnostic=dict(code="whole_row_function", message=message))
    checked = dict(assurance="executable", status="rejected", evidence="none", profile="sqlean-expanded-v0",
                   diagnostic=dict(code="expanded.rejected",
                                   message="schema-aware catalogs require the independent SELECT contract"))
    return contract, contract, checked


EXAMPLES = {"realScore", "hiddenScore", "aliasWins", "systemCtid", "bare", "otherType", "otherWindow",
            "sameName", "nestedDefault", "wrongPredicate", "aggregate", "window", "mixedStock"}


def run(binary, bins, snapshot, prior=None):
    start = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "unexpected predecessor")
    ddl, tables, items = cases()
    require(fingerprint((ddl, tables, items)) == SOURCES and len(items) == len(set(items.values())) == 33
            and EXAMPLES <= items.keys(), "changed nominal field population")
    before = {mode: [previous(sql) for sql in items.values() for _ in range(2)] for mode in PATHS}
    require(fingerprint(before) == BEFORE, "changed predecessor reports")
    after, observed, profiles = {}, {}, {}
    states, reasons = Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        for table in TABLES:
            db.execute(f"CREATE TABLE public.{table} (" + ", ".join(f"{n} {t}" for n, t in COLUMNS) + ")")
        for definition in ddl:
            db.execute(definition)
        for mode, search in PATHS.items():
            db.execute("SET LOCAL search_path TO " + ", ".join(search))
            path = ["pg_catalog", "public"] if mode == "implicit" else search
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,), (mode, path))
            schema = dict(tables=tables, routineRegistry=dict(searchPath=search, definitions=ddl))
            canonical, after[mode] = replay(binary, snapshot, schema, items, SYNTAX)
            if prior:
                require(replay(prior, snapshot, schema, items, SYNTAX) == (canonical, before[mode]),
                        (mode, "unexpected predecessor replay"))
            observed[mode] = native(db, path, tables, items)
            require(native(db, path, tables, canonical) == observed[mode], (mode, "native canonical mismatch"))
            changes, selected, inputs = Counter(), Counter(), Counter()
            for i, (key, observation) in enumerate(observed[mode].items()):
                verify(key, observation, after[mode][2 * i])
                state = observation["sqlstate"]
                states[state] += 1
                changes["resolved/" + state] += 1
                reasons[before[mode][2 * i][1]["diagnostic"]["code"]] += 1
                for field in observation["rowFields"]:
                    selected[field["kind"]] += 1
                    if field["stockOid"] is None:
                        inputs[field["inputs"][0]] += 1
            examples = {k: dict(sql=items[k], **v) for k, v in observed[mode].items() if k in EXAMPLES}
            profiles[mode] = dict(searchPath=path, transitions=changes, fieldKinds=selected,
                                  nominalInputs=inputs, examples=examples)
    require(fingerprint(observed) == NATIVE, "changed nominal field binding or result descriptor")
    require(states == {"00000": 52, "42703": 4, "42P01": 2, "42804": 2, "42809": 6}
            and reasons == {"whole_row_function": 28, "function_signature": 38}, (states, reasons))
    require(digest(binary) == start and (not prior or digest(prior) == PRIOR), "parser changed during replay")
    total = len(items) * len(PATHS)
    return dict(programs=len(items), contexts=total, tables=tables, registryDefinitions=ddl,
                profiles=profiles, states=states, priorDeferred=total, priorReasons=reasons,
                resolvedValid=states["00000"], resolvedInvalid=total - states["00000"],
                retainedValid=0, retainedInvalid=0, deferred=0, nativeChecks=2 * total,
                typedChecks=2 * total, assuranceChecks=4 * total, witnessChecks=2 * states["42804"],
                sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE, priorReportsSha256=BEFORE,
                reportsSha256=fingerprint(after), priorBinarySha256=PRIOR, binarySha256=start,
                driverSha256=digest(Path(__file__)), postgresSha256=digest(bins / "postgres"), serverVersion=160015)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path, help="Verify the pinned baseline with the previous binary")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        result = run(args.binary.resolve(), args.local_bin.resolve(), Path(folder) / "schema.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "nominal field contexts,", result["resolvedValid"], "valid,",
          result["resolvedInvalid"], "invalid")
