#!/usr/bin/env python3
"""Check PostgreSQL 16.15 result types of bare row projections without executing them.

The registry is present and empty on both paths. A separate control repeats
each statement without a registry, where lookup may still be open.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_row_fields_cli import PRIOR, ROW_LOOKUP, ROW_SHA, lookup
from check_visible_scalar_catalog_cli import PATHS, PROFILE
from check_visible_table_expressions_cli import cases as table_cases, replay, table_snapshot

SOURCES = "242677023af6d36dd85ae56ec5d58615ec46f7dddf23289c306142cae9fa9eea"
SYNTAX = {"table": "2f8d13a490875b78838ccd6b52ebcb944e3d28b8a1833dbafbd737f62bf69b9b",
          "values": "c8bee74af25059bfc40c479638e921f08b761cdeb892ae1c270f309bb5f5bc3e"}
BEFORE = "ef26e5c802f8ac37fef2b6608ca72975626045c03cd13e87773cb5f5f94795f0"
NATIVE = "4293a8d9e0576fdde58daad79f892e0cddffd04628332edd28158883f713a039"
SYSTEM = {"ctid": -1, "tableoid": -6, "xmin": -2, "xmax": -4, "cmin": -3, "cmax": -5}
MISSING = ("abs", "lower", "sum")
SUPPLIED = {"pg_column_size", "pg_typeof", "quote_literal", "quote_nullable", "row_to_json", "to_json", "to_jsonb"}
TYPES = {17: "bytea", 20: "bigint", 23: "int32", 25: "text", 26: "oid", 27: "tid", 28: "xid", 29: "cid",
         114: "json", 2206: "regtype", 2249: "record", 2275: "cstring", 2287: "record[]", 3802: "jsonb"}


def programs():
    require(digest(ROW_LOOKUP) == ROW_SHA, "whole-row inventory changed")
    candidates = json.loads(ROW_LOOKUP.read_bytes())["rowLookup"]["candidates"]
    groups = {}
    for label, source in (("table", "measurements AS m"), ("values", "(VALUES (1, true, 'a')) AS m(i,flag,label)")):
        queries = {n: f'SELECT m."{n}" AS v FROM {source}' for n in (*candidates, *SYSTEM, *MISSING)}
        queries["whole"] = f"SELECT m AS v FROM {source}"
        groups[label] = queries
    return groups


def probe(db, sql, name, oid, row_oid, fact):
    # A view cannot store a cstring or a record column. IS NULL gives
    # the view a boolean column while preserving the expression node.
    query, n = re.subn(' AS "?v"? FROM ', ' IS NULL AS v FROM ', sql)
    require(n == 1, sql)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + query)
        tree, = db.execute("""
            SELECT ev_action::text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
    expr = tree.rpartition(":targetList ")[2].partition(" :override")[0]
    variables = re.findall(r":varattno (-?\d+) :vartype (\d+)", expr)
    require(variables == [(str(SYSTEM.get(name, 0)), str(oid if name in SYSTEM else row_oid))], (sql, expr))
    if fact:
        if fact["kind"] == "aggregate":
            pattern = r"{AGGREF :aggfnoid (\d+) :aggtype (\d+) :aggcollid (\d+)"
        else:
            pattern = r"{FUNCEXPR :funcid (\d+) :funcresulttype (\d+) [^{}]*?:funccollid (\d+)"
        (selected, result, coll), = re.findall(pattern, expr)
        require(int(selected) == fact["stockOid"] and int(result) == oid, (sql, fact, expr))
    else:
        coll, = re.findall(r":varcollid (\d+)", expr)
    if int(coll):
        (label,) = db.execute("SELECT collname FROM pg_catalog.pg_collation WHERE oid=%s", (int(coll),)).fetchone()
        return label
    return None


def native(db, items, facts, row_oid, array_oid):
    reports = {}
    for name, sql in items.items():
        with db.transaction(force_rollback=True):
            state, fields = describe(db, sql)
        fact = facts.get(name)
        if fact:
            expected = "00000" if fact["kind"] in ("function", "aggregate") else "42809"
        else:
            expected = "00000" if name == "whole" or (name in SYSTEM and row_oid != 2249) else "42703"
        require(state == expected, (sql, state, expected))
        report = dict(sqlstate=state)
        if fact:
            report["field"] = fact
        if state == "00000":
            (label, oid), = fields
            require(label == "v", (sql, fields))
            report["collation"] = probe(db, sql, name, oid, row_oid, fact)
            # Table row OIDs are cluster-local. Normalize only the two
            # descriptors looked up from the table's actual pg_type row.
            if row_oid != 2249 and oid in (row_oid, array_oid):
                report["typeIdentity"] = dict(name="measurements", schema="public", array=oid == array_oid)
                report["type"] = '"public"."measurements"' + ("[]" if oid == array_oid else "")
            else:
                report.update(typeOid=oid, type=TYPES[oid])
        else:
            require(not fields, (sql, fields))
        reports[name] = report
    return reports


def observe(bins, table, groups, canonical):
    observed = {}
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.execute("""
            SELECT count(*) FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
            """).fetchone() == (0,), "unexpected public routines")
        facts = {f["name"]: dict(f, qualifier="m") for f in lookup(db).values()}
        for source, items in groups.items():
            if source == "table":
                db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
                row_oid, array_oid = db.execute("""
                    SELECT t.oid,t.typarray FROM pg_catalog.pg_type t
                     WHERE t.typrelid='public.measurements'::regclass AND t.typtype='c'""").fetchone()
            else:
                db.execute("DROP TABLE public.measurements")
                row_oid, array_oid = 2249, 2287
            for mode, search in PATHS.items():
                path = ["pg_catalog", "public"] if mode == "implicit" else search
                db.execute("SET LOCAL search_path TO " + ", ".join(search))
                require(db.execute("SELECT current_schemas(true)").fetchone() == (path,), (source, mode))
                if source == "table":
                    require(table_snapshot(db) == table, table)
                key = mode + "-" + source
                observed[key] = native(db, items, facts, row_oid, array_oid)
                require(native(db, canonical[source], facts, row_oid, array_oid) == observed[key], (source, mode))
    return observed


def prior(source, mode, name, report):
    # Before result projection was supported, the independent contract
    # deferred field lookup and the checked path reported its own fallback.
    # Keep complete reports for all decisions that were already available.
    if mode == "noRegistry" or (mode == "implicit" and source == "table" and name in SUPPLIED):
        return report
    message = ("schema-aware catalogs require the independent SELECT contract" if source == "table" else
               "VALUES requires the independent query contract")
    checked = dict(status="rejected", assurance="executable", evidence="none", profile="sqlean-expanded-v0",
                   diagnostic=dict(code="expanded.rejected", message=message))
    if name == "whole" and source == "values":
        return report[0], report[1], checked
    if name == "whole":
        diag = dict(code="whole_row_reference",
                    message="This whole-row reference requires a named or function result descriptor")
    else:
        diag = dict(code="whole_row_function",
                    message="A missing qualified scalar column may denote PostgreSQL function-on-row notation")
    contract = dict(status="unsupported", assurance="declarative", profile="sqlean-basic-select-v0.37",
                    evidence="none", diagnostic=diag)
    return contract, contract, checked


def verify(source, mode, name, report, native):
    _, contract, checked = report
    key = (source, mode, name)
    state = native["sqlstate"]
    if source == "table" and mode == "implicit" and name in SUPPLIED:
        profile = "sqlean-pg16-supplied-field-v0.1"
        require(contract["qualifiedBinding"] == "builtin-row-function", (key, contract))
    elif source == "table" and (name in SYSTEM or name == "whole"):
        profile = "sqlean-pg16-base-projection-v0.1"
        if name in SYSTEM:
            attribute = dict(name=name, position=1, schema="public", table="measurements", typeOid=native["typeOid"])
            require(contract.get("systemAttributes") == [attribute], (key, contract, attribute))
    elif name == "whole":
        profile = "sqlean-basic-select-v0.37"
    else:
        profile = PROFILE
        require(contract.get("visibleRoutines") == [] and
                not {"visibleRoutine", "visibleAmbiguity", "visibleMissing"}.intersection(contract), (key, contract))
    require(contract["profile"] == profile and contract["assurance"] == "declarative", (key, contract))
    if profile == PROFILE and "field" in native:
        require(contract.get("visibleRowFields") == [native["field"]], (key, contract, native))
    else:
        require("visibleRowFields" not in contract, (key, contract))
    if profile != "sqlean-basic-select-v0.37":
        require(contract.get("externalConditions"), (key, contract))
    if state == "00000":
        column = dict(name="v", type=native["type"], nullable=profile == PROFILE)
        if "typeIdentity" in native:
            column["typeIdentity"] = native["typeIdentity"]
        require(contract["status"] == "valid" and contract["typePrecision"] == "exact"
                and contract["evidence"] == "declarative-derivation" and contract["catalogUnchanged"]
                and "diagnostic" not in contract and contract["outputColumns"] == [column]
                and contract["outputCollations"] == [native["collation"]], (key, column, contract))
        expected = dict(contract, assurance="executable", status="checked",
                        evidence="checker-acceptance", typePrecision="family")
    else:
        require(contract["status"] == "invalid" and contract["evidence"] == "none"
                and contract["diagnostic"]["code"] == "postgresql." + state
                and "outputColumns" not in contract and "outputCollations" not in contract, (key, state, contract))
        expected = dict(contract, assurance="executable", status="rejected")
    require(checked == expected, (key, checked, expected))


def run(binary, bins, snapshot, previous=None):
    start = digest(binary)
    if previous:
        require(digest(previous) == PRIOR, "unexpected predecessor")
    table, groups = table_cases()[1], programs()
    require(fingerprint((table, groups, PATHS)) == SOURCES and len(set().union(
        *(items.values() for items in groups.values()))) == 100, "changed result queries")
    canonical, before, after = {}, {}, {}
    guards = Counter()
    for source, items in groups.items():
        for mode, search in [*PATHS.items(), ("noRegistry", None)]:
            key = mode + "-" + source
            schema = dict(tables=[table] if source == "table" else [])
            if search:
                schema["routineRegistry"] = dict(searchPath=search, definitions=[])
            rendered, reports = replay(binary, snapshot, schema, items, SYNTAX[source])
            require(canonical.setdefault(source, rendered) == rendered, (key, "changed rendering"))
            before[key], after[key] = [], reports
            for index, name in enumerate(items):
                report = reports[2 * index]
                before[key].extend([prior(source, mode, name, report)] * 2)
                if not search:
                    guards[report[1]["status"]] += 1
            if previous:
                require(replay(previous, snapshot, schema, items, SYNTAX[source]) == (rendered, before[key]),
                        (key, "predecessor reports changed"))
    require(fingerprint(before) == BEFORE and guards == {"valid": 8, "unsupported": 92},
            ("retained or missing-registry reports changed", fingerprint(before), guards))
    observed = observe(bins, table, groups, canonical)
    require(fingerprint(observed) == NATIVE, "native row results changed")
    resolved, retained, profiles = Counter(), Counter(), {}
    for source, items in groups.items():
        for mode in PATHS:
            key = mode + "-" + source
            transitions = Counter()
            for index, name in enumerate(items):
                native = observed[key][name]
                verify(source, mode, name, after[key][2 * index], native)
                old = before[key][2 * index][1]["status"]
                (resolved if old == "unsupported" else retained)[native["sqlstate"]] += 1
                transitions[old + "/" + native["sqlstate"]] += 1
            profiles[key] = dict(transitions=transitions, reportsSha256=fingerprint(after[key]))
    require(resolved == {"00000": 131, "42809": 36, "42703": 24} and retained == {"00000": 9}, (resolved, retained))
    require(digest(binary) == start and (not previous or digest(previous) == PRIOR), "binary changed during replay")
    # Both paths have the same empty definitions. Share one copy of the
    # native descriptors, keeping independent comparison hashes above.
    descriptors = {source: observed["implicit-" + source] for source in groups}
    require(all(observed["publicFirst-" + k] == v for k, v in descriptors.items()), descriptors)
    count = sum(map(len, groups.values()))
    total = len(PATHS) * count
    return dict(programs=count, contexts=total, table=table, searchPaths=PATHS, definitions=[], profiles=profiles,
                results=descriptors, priorDeferred=sum(resolved.values()), resolvedValid=resolved["00000"],
                resolvedInvalid=sum(resolved.values()) - resolved["00000"], resolvedStates=resolved,
                deferred=0, retainedValid=retained["00000"], missingRegistry=dict(contexts=count, retained=guards),
                nativeChecks=2 * total, typedChecks=2 * (total + count), assuranceChecks=4 * (total + count),
                sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE, priorReportsSha256=BEFORE,
                reportsSha256=fingerprint(after), priorBinarySha256=PRIOR, binarySha256=start,
                driverSha256=digest(Path(__file__)), postgresSha256=digest(bins / "postgres"), serverVersion=160015)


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
    print(result["contexts"], "projection contexts,", result["resolvedValid"], "new valid,",
          result["resolvedInvalid"], "new invalid,", result["retainedValid"], "retained")
