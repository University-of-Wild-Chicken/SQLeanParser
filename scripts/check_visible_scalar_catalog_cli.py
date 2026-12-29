#!/usr/bin/env python3
"""Verify each fixed stock identity against an identical application signature.

The two search paths differ only in where pg_catalog is searched. Install
one name's declarations at a time to match the supplied registry exactly.
Inspect temporary views without invoking any call under test.
"""
import argparse
from collections import Counter, defaultdict
from itertools import groupby
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import generate_postgresql_scalar_catalog as catalog
from check_assurance_cli import EXE
from check_catalog_coercions_cli import type_sql
from check_domain_production_pairs_cli import typed
from check_exact_builtins_cli import LABELS
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

INVENTORY = "77a8229701eba2f0da167d156129a1a63728b26fe817cc1a65aceb609f4ae6c0"
SOURCES = "ff9ebaf89bee4475f10553ff586edeb2624fd9ad5a425c302d00429d40f49ee1"
SYNTAX = "97d2691750afc7dca9fb6a8bb9790dbaf1d5c98ab3713716b64181a5b4f5add8"
NATIVE = "46d77a4beaf780b44a01f78a461ec22d0b0cdcf582b7f96582dfac26811c46e0"
PRIOR = "f26687d9a81bd01000b76584b121e8e59709329dbf29c49732740b9f64b420f5"
PRIOR_REPORTS = "e1fc588fb5192ff88aee681411eb231d594b2819fa6a062c0a93212601c77f2c"
PATHS = {"implicit": ["public"], "publicFirst": ["public", "pg_catalog"]}
PROFILE = "sqlean-pg16-visible-scalar-v0.1"


def declaration(fact):
    target, body = ("integer", "1") if fact.output == "bool" else ("boolean", "true")
    inputs = ", ".join(map(type_sql, fact.inputs))
    return (f'CREATE FUNCTION public."{fact.name}"({inputs}) RETURNS {target} '
            f'LANGUAGE SQL AS $$SELECT {body}$$')


def cases(facts):
    for fact in facts:
        args = [f"CAST(NULL AS {type_sql(t)})" for t in fact.inputs]
        yield fact, False, f'SELECT "{fact.name}"({", ".join(args)}) AS v'
        if args:
            args[-1] = "VARIADIC " + args[-1]
            yield fact, True, f'SELECT "{fact.name}"({", ".join(args)}) AS v'


def replay(binary, path, items, definitions, search):
    contexts = [dict(tables=[], routineRegistry=dict(searchPath=search, definitions=definitions[f.name]))
                for f, _, _ in items]
    sources = [sql for _, _, sql in items]
    schema = dict(statementContexts=contexts)
    rows = typed(binary, path, sources, schema)
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "typed syntax changed")
    canonical = [r["canonical"] for r in rows]
    rendered = typed(binary, path, canonical, schema)
    for sql, a, b in zip(sources, rows, rendered, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("rendering changed", sql))
    return canonical, [r["static"] for r in rows]


def visibility(db, search, entries):
    stock = search == ["public"]
    effective = ["pg_catalog", "public"] if stock else search
    db.execute("SET LOCAL search_path TO " + ", ".join(search))
    require(db.execute("SELECT pg_catalog.current_schemas(true)").fetchone() == (effective,), search)
    rows = db.execute("""
        SELECT pg.oid, app.oid, out.typname, pg_catalog.pg_function_is_visible(pg.oid),
               pg_catalog.pg_function_is_visible(app.oid)
          FROM pg_catalog.pg_proc app JOIN pg_catalog.pg_proc pg
            ON pg.pronamespace='pg_catalog'::regnamespace
           AND pg.proname=app.proname AND pg.proargtypes=app.proargtypes
          JOIN pg_catalog.pg_type out ON out.oid=app.prorettype
         WHERE app.pronamespace='public'::regnamespace""").fetchall()
    require(len(rows) == len(entries) and {r[0] for r in rows} == entries.keys(), (search, rows, entries))
    winners = {}
    for pg, app, output, pg_visible, app_visible in rows:
        fact = entries[pg]
        require(pg_visible == stock and app_visible != stock
                and output == ("int4" if fact.output == "bool" else "bool"), (fact, search, rows))
        winners[pg] = (pg, fact.output) if stock else (app, output)
    return winners


def view(db, sql, winner):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW identity_call AS " + sql)
        # Also isolate the metadata query from the public substring overloads.
        db.execute("SET LOCAL search_path TO pg_catalog")
        row, = db.execute("""
            SELECT substring(r.ev_action::text FROM ':funcid ([0-9]+)')::oid,
                   t.typname, a.atttypmod, c.collname
              FROM pg_rewrite r JOIN pg_attribute a ON a.attrelid=r.ev_class
              JOIN pg_type t ON t.oid=a.atttypid LEFT JOIN pg_collation c ON c.oid=a.attcollation
             WHERE r.ev_class='pg_temp.identity_call'::regclass AND r.rulename='_RETURN'
               AND a.attnum>0 AND NOT a.attisdropped AND a.attname='v'""").fetchall()
        require(row[:3] == (*winner, -1), (sql, winner, row))
        return row[-1]


def native(db, items, definitions, canonical):
    results = {mode: [] for mode in PATHS}
    pairs = zip(items, canonical, strict=True)
    for name, group in groupby(pairs, key=lambda pair: pair[0][0].name):
        calls = list(group)
        entries = {f.oid: f for (f, _, _), _ in calls}
        with db.transaction(force_rollback=True):
            for ddl in definitions[name]:
                db.execute(ddl)
            for mode, search in PATHS.items():
                winners = visibility(db, search, entries)
                for (fact, _, sql), rendered in calls:
                    winner = winners[fact.oid]
                    a, b = [view(db, text, winner) for text in (sql, rendered)]
                    require(a == b, (sql, a, b))
                    # Compare allocated OIDs live. Only stock OIDs are stable across clusters.
                    oid = fact.oid if winner[0] == fact.oid else None
                    results[mode].append((fact.oid, oid, winner[1], a))
    require(fingerprint(list(results.values())) == NATIVE, "native procedure choice or descriptor changed")
    return results


# Reconstruct the earlier reports to keep the before/after check reproducible
# without installing a second parser in CI. The old reports agree across paths.
CONTEXTUAL = {
    "current_database", "current_schema", "current_schemas", "current_user", "json_array_length",
    "json_typeof", "jsonb_array_length", "jsonb_typeof", "now", "pg_backend_pid", "pi", "session_user",
    "statement_timestamp", "system_user", "to_timestamp", "transaction_timestamp",
}
NONNULL = {"current_database", "current_user", "now", "pg_backend_pid", "pi", "session_user",
           "statement_timestamp", "transaction_timestamp"}
ARRAY_JSON = {"jsonb_delete_path", "jsonb_exists", "jsonb_object", "jsonb_pretty",
              "jsonb_strip_nulls", "string_to_array"}


def previous(fact, marked, stock_collation):
    base = dict(assurance="declarative", profile="sqlean-basic-select-v0.37")
    if fact.name in CONTEXTUAL and not marked:
        column = dict(name="v", type=LABELS[fact.output], nullable=fact.name not in NONNULL)
        return dict(base, catalogUnchanged=True, evidence="declarative-derivation", status="valid",
                    typePrecision="exact", outputColumns=[column], outputCollations=[stock_collation])
    if fact.name in CONTEXTUAL:
        diagnostic = dict(code="pg_scalar_operands",
                          message="Additional PostgreSQL type or literal conversion evidence is required")
    else:
        subject = "An array or JSON function" if fact.name in ARRAY_JSON else "A scalar function"
        diagnostic = dict(code="function_signature",
                          message=subject + " has a competing signature on the supplied search path")
    return dict(base, status="unsupported", evidence="none", diagnostic=diagnostic)


def sql_name(t):
    return {"int4": "integer", "bool": "boolean"}.get(t, LABELS.get(t, t))


def verify(mode, items, reports, observations, prior):
    effective = ["pg_catalog", "public"] if mode == "implicit" else PATHS[mode]
    counts = Counter()
    for item, report, observation, old in zip(items, reports, observations, prior, strict=True):
        f, marked, sql = item
        identity, oid, output, collation = observation
        expected = dict(name=f.name, schema=effective[0], inputs=list(map(sql_name, f.inputs)),
                        searchPath=effective, stockOid=oid, result=sql_name(output), kind="function",
                        variadicNotation=marked)
        require(identity == f.oid and (oid == f.oid) == (mode == "implicit"), (sql, observation))
        require(report["status"] == "valid" and report["typePrecision"] == "exact"
                and report["profile"] == PROFILE and report["assurance"] == "declarative"
                and report["evidence"] == "declarative-derivation" and report["catalogUnchanged"]
                and report["externalConditions"] and report["visibleRoutine"] == expected,
                (mode, sql, report, expected))
        column, = report["outputColumns"]
        require(column["name"] == "v" and column["type"] == LABELS.get(output, output)
                and isinstance(column["nullable"], bool) and (oid is not None or column["nullable"])
                and report["outputCollations"] == [collation], (mode, sql, report, observation))
        if old["status"] == "unsupported":
            counts["resolved"] += 1
        elif old["outputColumns"][0]["type"] != column["type"]:
            counts["correctedType"] += 1
        else:
            require(old["outputCollations"] == [collation] and old["outputColumns"] == [column],
                    ("retained result changed", sql, old, report))
            counts["retainedDescriptor"] += 1
    expected = {"resolved": 1927, "retainedDescriptor" if mode == "implicit" else "correctedType": 17}
    require(counts == expected, (mode, counts))
    return dict(valid=len(items), transitions=counts, reportsSha256=fingerprint(reports))


def check(binary, bins, path, prior_binary=None):
    before = digest(binary)
    facts = catalog.stock_identities()
    definitions = defaultdict(list)
    for fact in facts:
        definitions[fact.name].append(declaration(fact))
    items = list(cases(facts))
    require(fingerprint([(f.oid, definitions[f.name], sql) for f, _, sql in items]) == SOURCES,
            "changed routine declarations or call inputs")
    require(len(facts) == 989 and len(definitions) == 808 and len(items) == len({x[2] for x in items}) == 1944,
            "changed exact signature inventory")
    reports = {}
    for mode, search in PATHS.items():
        canonical, reports[mode] = replay(binary, path, items, definitions, search)
    with local_cluster(bins) as db:
        rows = catalog.validate_stock_inventory(db)
        require(fingerprint(rows) == INVENTORY, "stock routine inventory changed")
        observations = native(db, items, definitions, canonical)
    prior = [previous(f, marked, obs[3]) for (f, marked, _), obs
             in zip(items, observations["implicit"], strict=True)]
    require(fingerprint(prior) == PRIOR_REPORTS, "earlier reports changed")
    if prior_binary:
        require(digest(prior_binary) == PRIOR, "unexpected baseline binary")
        for search in PATHS.values():
            rendered, old = replay(prior_binary, path, items, definitions, search)
            require(old == prior and rendered == canonical, "earlier reports or syntax changed")
        require(digest(prior_binary) == PRIOR, "baseline binary changed")
    result = {mode: verify(mode, items, reports[mode], observations[mode], prior) for mode in PATHS}
    require(digest(binary) == before, "parser changed during checks")
    return dict(binarySha256=before, priorBinarySha256=PRIOR, priorReportsSha256=PRIOR_REPORTS,
                driverSha256=digest(Path(__file__)), postgresSha256=digest(bins / "postgres"), serverVersion=160015,
                generatorSha256=digest(Path(catalog.__file__)), stockSha256=digest(catalog.STOCK),
                inventorySha256=INVENTORY, sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                stockRows=len(rows), signatures=len(facts), names=len(definitions), programs=len(items),
                marked=sum(marked for _, marked, _ in items), paths=PATHS, contexts=len(items) * len(PATHS),
                typedChecks=2 * len(items) * len(PATHS), nativeChecks=2 * len(items) * len(PATHS), profiles=result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = check(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json",
                       opts.prior_binary)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "visible routine contexts", {k: v["transitions"] for k, v in report["profiles"].items()})
