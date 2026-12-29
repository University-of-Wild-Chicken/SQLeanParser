#!/usr/bin/env python3
"""Check type names used as row fields against PostgreSQL 16.15.

Parse/describe every pg_catalog type spelling on a named and an anonymous
row. Inspect the stored expression below IS NULL to distinguish an identity
coercion from a function call without executing the projection.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import PATHS, PROFILE
from check_visible_table_expressions_cli import table_snapshot, visible_functions

PRIOR = "0904e36a51df3fade647bdf968580feff3dd28738a69d914df06290d6473d111"
INVENTORY = "ffdd56248401884d18759f355182183e8468025ccafefed6b646efce5f3ab1df"
PROGRAMS = "d723a12ffdb06d234e8abb28fc65548cde586d81ac37ccd9be0c73a2a6e31daf"
SYNTAX = {"table": "8b38f4a646dbfbb8e65a786d8a30656d6d6528e66af610bbf30c912c4bd1829a",
          "shadow": "b9fbf64770c500e1f3f4c2853144f53b5efb25f4d9e35456d0a639ac7c68f99a",
          "values": "547c9862d93e8209d846b91e59c9b28030685bad4f0d5ad98fbb426d6ae522fa"}
BEFORE = "0cf0d146f84d24dcd8499f51e8deb6a9f510606e48f799853e686ade46bcd07a"
NATIVE = "8f52bd83e2d731a409e0d501fe2bc6c88f0116997e6841f90abcecf6b6083f3c"
TABLE = dict(schema="public", name="measurements", exposeUnqualified=True,
             columns=[dict(name="i", type="integer", nullable=True), dict(name="label", type="text", nullable=True)])
SOURCES = {"table": "measurements AS m", "values": "(VALUES (1, 'a')) AS m"}
COERCIONS = {"record", "alias", "cast", "lower"}
COLUMNS = {"renamed", "renamedCast", "renamedLower"}
FOCUS = COERCIONS | COLUMNS | {"varchar", "pg_type", "_record"}


def inventory(db):
    # Type names and kinds are stable, while some catalog row OIDs depend
    # on initdb. Check the stock record OID separately.
    rows = db.execute("""
        SELECT typname::text COLLATE "C", typtype FROM pg_catalog.pg_type
         WHERE typnamespace = 'pg_catalog'::regnamespace ORDER BY 1""").fetchall()
    require(len(rows) == 465 and fingerprint(rows) == INVENTORY, "stock PostgreSQL type names changed")
    require(db.execute("SELECT 'pg_catalog.record'::regtype::oid").fetchone() == (2249,), "record OID drift")
    return [n for n, _ in rows]


def programs(names, source):
    base = SOURCES[source]
    items = {n: 'SELECT m."' + n.replace('"', '""') + '" FROM ' + base + "(i,label)" for n in names}
    for key, expr in (("alias", "m.record AS v"), ("cast", "m.record::text"), ("lower", "lower(m.record::text)"),
                      ("renamed", "m.record"), ("renamedCast", "m.record::text"),
                      ("renamedLower", "lower(m.record::text)")):
        require(key not in items, key)
        items[key] = "SELECT " + expr + " FROM " + base + ("(i,record)" if key in COLUMNS else "(i,label)")
    require(len(items) == len(set(items.values())) == 471 and FOCUS <= items.keys(), source)
    return items


def contexts(db=None, names=None):
    if names is None:
        names = inventory(db)
    groups = {source: programs(names, source) for source in SOURCES}
    groups["shadow"] = {n: q for n, q in groups["values"].items() if n in COERCIONS}
    tables = {"table": [TABLE], "values": [], "shadow": [dict(TABLE, name="record")]}
    for source, items in groups.items():
        for mode, search in PATHS.items():
            schema = dict(tables=tables[source], routineRegistry=dict(searchPath=search, definitions=[]))
            yield mode, source, schema, items


def prepare(db, source, mode, schema):
    if source == "table":
        db.execute("CREATE TABLE public.measurements(i integer, label text)")
    elif source == "shadow":
        db.execute("CREATE TABLE public.record(i integer, label text)")
    search = schema["routineRegistry"]["searchPath"]
    path = ["pg_catalog", "public"] if mode == "implicit" else search
    db.execute("SET LOCAL search_path TO " + ", ".join(search))
    require(db.execute("SELECT current_schemas(true)").fetchone() == (path,), (source, mode))
    if source == "table":
        require(table_snapshot(db) == TABLE, TABLE)
    if source == "shadow":
        # An earlier schema can put a named composite before pg_catalog.record.
        stock, named = db.execute("""
            SELECT 'record'::regtype::oid = 2249, 'record'::regtype = 'public.record'::regtype""").fetchone()
        require((stock, named) == (mode == "implicit", mode == "publicFirst"), (mode, stock, named))
    return path


def replay(binary, snapshot, schema, items):
    rows = typed(binary, snapshot, list(items.values()), schema)
    syntax = fingerprint([(r["ast"], r["canonical"]) for r in rows])
    rendered = typed(binary, snapshot, [r["canonical"] for r in rows], schema)
    reports, canonical = {}, {}
    for (name, sql), a, b in zip(items.items(), rows, rendered, strict=True):
        canonical[name] = b["canonical"]
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical", "static")), (sql, b["source"]))
        reports[name] = [a["static"], b["static"]]
        if name in FOCUS:
            for text in (sql, canonical[name]):
                contract = direct(binary, snapshot, text, "contract")
                checked = direct(binary, snapshot, text, "checked")
                require(contract == a["static"], (name, contract, a["static"]))
                reports[name].extend([contract, checked])
            require(reports[name][2:4] == reports[name][4:], (name, reports[name]))
    return syntax, canonical, reports


def observe(db, queries, functions):
    observed = {}
    for key, sql in queries.items():
        with db.transaction(force_rollback=True):
            state, fields = describe(db, sql)
        if state == "42703":
            require(not fields, (sql, fields))
            observed[key] = dict(sqlstate=state)
            continue
        require(state == "00000" and key in COERCIONS | COLUMNS, (sql, state))
        (label, oid), = fields
        # Views cannot expose a record column. Keep the original expression
        # as the operand of a boolean test instead.
        probe, n = re.subn(r'(?: AS "?v"?)? FROM ', " IS NULL AS v FROM ", sql)
        require(n == 1, sql)
        with db.transaction(force_rollback=True):
            db.execute("CREATE TEMP VIEW projected AS " + probe)
            tree, = db.execute("""
                SELECT ev_action::text FROM pg_catalog.pg_rewrite
                 WHERE ev_class='pg_temp.projected'::regclass AND rulename='_RETURN'""").fetchone()
        target = tree.rpartition(":targetList ")[2].partition(" :override")[0]
        variables = re.findall(r":varattno (-?\d+) :vartype (\d+)", target)
        require(variables == ([("2", "25")] if key in COLUMNS else [("0", "2249")]), (key, target))
        calls = [int(x) for x in re.findall(r":funcid (\d+)", target)]
        require(calls == ([870] if key in ("lower", "renamedLower") else []), (key, target))
        require(("COERCEVIAIO" in target) == (key in ("cast", "lower")), (key, target))
        owner = "func" if calls else "result" if key == "cast" else "var"
        coll, = re.findall(":" + owner + r"collid (\d+)", target)
        require((oid, coll) in ((2249, "0"), (25, "100")), (key, fields, coll))
        observed[key] = dict(sqlstate=state, name=label, typeOid=oid, collation=None if coll == "0" else "default",
                             attribute=int(variables[0][0]), calls=[functions[oid] for oid in calls])
    return observed


def predecessor(source, reports, missing):
    # The original checker treated record on a derived row just like
    # _record: a missing column. The predecessor digest covers both
    # spellings, the typed output and every focused assurance report.
    before = dict(reports)
    if source != "table":
        for name in COERCIONS:
            before[name] = missing
    if source == "shadow":
        return before
    # A real text column already had the right declarative result. The
    # checked fallback alone rejected its explicitly cast projection.
    message = ("schema-aware catalogs require the independent SELECT contract" if source == "table" else
               "VALUES requires the independent query contract")
    rejected = dict(assurance="executable", evidence="none", profile="sqlean-expanded-v0", status="rejected",
                    diagnostic=dict(code="expanded.rejected", message=message))
    cast = reports["renamedCast"]
    before["renamedCast"] = cast[:2] + [cast[2], rejected] * 2
    return before


def verify(source, name, report, native):
    contract = report[0]
    key = (source, name)
    require(contract["assurance"] == "declarative" and "visibleRowFields" not in contract, (key, contract))
    if name in COLUMNS:
        require(contract["profile"] == "sqlean-basic-select-v0.37", (key, contract))
    else:
        # The empty registry has no competing lower overload. Its stock
        # binding is checked in the native tree above.
        require(contract["profile"] == PROFILE and contract["externalConditions"]
                and contract.get("visibleRoutines") == [], (key, contract))
    if native["sqlstate"] == "00000" and name in COERCIONS:
        field = dict(name="record", qualifier="m", resultOid=2249)
        require(contract.get("visibleRowCoercions") == [field], (key, contract))
    else:
        require("visibleRowCoercions" not in contract, (key, contract))
    if native["sqlstate"] == "00000":
        descriptor = dict(name=native["name"], type={2249: "record", 25: "text"}[native["typeOid"]],
                          nullable=name in COERCIONS or source == "table")
        require(contract["status"] == "valid" and contract["typePrecision"] == "exact"
                and contract["evidence"] == "declarative-derivation" and contract["catalogUnchanged"]
                and "diagnostic" not in contract and contract["outputColumns"] == [descriptor]
                and contract["outputCollations"] == [native["collation"]], (key, descriptor, contract))
        expected = dict(contract, assurance="executable", status="checked",
                        evidence="checker-acceptance", typePrecision="family")
    else:
        require(contract["status"] == "invalid" and contract["evidence"] == "none"
                and contract["diagnostic"]["code"] == "postgresql." + native["sqlstate"]
                and "outputColumns" not in contract and "outputCollations" not in contract, (key, native, contract))
        expected = dict(contract, assurance="executable", status="rejected")
    if name in FOCUS:
        require(report[3] == expected, (key, report[3], expected))


def run(binary, bins, snapshot, previous=None):
    start = digest(binary)
    if previous:
        require(digest(previous) == PRIOR, "unexpected predecessor")
    profiles, observed, before, after = {}, {}, {}, {}
    transitions = Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        names = inventory(db)
        inputs = list(contexts(names=names))
        require(fingerprint(inputs) == PROGRAMS, "changed SQL or table")
        for mode, source, schema, items in inputs:
            key = mode + "-" + source
            with db.transaction(force_rollback=True):
                path = prepare(db, source, mode, schema)
                syntax, canonical, reports = replay(binary, snapshot, schema, items)
                require(syntax == SYNTAX[source], (key, syntax))
                after[key] = reports
                missing = after[mode + "-values"]["_record"] if source == "shadow" else reports["_record"]
                before[key] = predecessor(source, reports, missing)
                if previous:
                    require(replay(previous, snapshot, schema, items) == (syntax, canonical, before[key]),
                            (key, "prior reports changed"))
                functions = visible_functions(db, path)
                observed[key] = observe(db, items, functions)
                require(observe(db, canonical, functions) == observed[key], (key, "native rendering mismatch"))
                for name, native in observed[key].items():
                    verify(source, name, reports[name], native)
                    transitions[before[key][name][0]["status"] + "/" + reports[name][0]["status"]] += 1
                examples = {n: dict(sql=items[n], **v) for n, v in observed[key].items() if n in COERCIONS | COLUMNS}
                profiles[key] = dict(searchPath=path, tables=schema["tables"], examples=examples,
                                     reportsSha256=fingerprint(reports))
    require(fingerprint(before) == BEFORE and fingerprint(observed) == NATIVE, "native or retained reports drifted")
    require(transitions == {"invalid/valid": 12, "invalid/invalid": 1868, "valid/valid": 12}, transitions)
    require(digest(binary) == start and (not previous or digest(previous) == PRIOR), "binary changed during replay")
    count = len({sql for _, _, _, items in inputs for sql in items.values()})
    total = sum(len(items) for _, _, _, items in inputs)
    focused = sum(len(FOCUS & items.keys()) for _, _, _, items in inputs)
    return dict(typeNames=len(names), programs=count, contexts=total, table=TABLE, profiles=profiles,
                priorInvalid=transitions["invalid/valid"] + transitions["invalid/invalid"], priorDeferred=0,
                correctedInvalid=transitions["invalid/valid"], retainedInvalid=transitions["invalid/invalid"],
                retainedValid=transitions["valid/valid"], checkedOnlyCorrections=len(PATHS) * len(SOURCES), deferred=0,
                nativeChecks=2 * total, typedChecks=2 * total, assuranceContexts=focused, assuranceChecks=4 * focused,
                inventorySha256=INVENTORY, sourcesSha256=PROGRAMS, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                priorReportsSha256=BEFORE, reportsSha256=fingerprint(after), priorBinarySha256=PRIOR,
                binarySha256=start, driverSha256=digest(Path(__file__)),
                postgresSha256=digest(bins / "postgres"), serverVersion=160015)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--prior-binary", type=Path, help="Reproduce the baseline reports with the previous binary")
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        result = run(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json", opts.prior_binary)
    if opts.report_json:
        opts.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "type-name contexts,", result["correctedInvalid"], "false rejections corrected,",
          result["checkedOnlyCorrections"], "checked-only corrections")
