#!/usr/bin/env python3
"""Check column precedence and function lookup on a whole table row.

Compare a column exposed under a routine name with the same column renamed
away. Observe both search paths in PostgreSQL 16.15 using view analysis and
DESCRIBE. None of these tests executes the expressions being checked.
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
from check_visible_expressions_cli import FIXTURE, PREVIOUS, postorder
from check_visible_scalar_catalog_cli import PATHS, PROFILE
from check_visible_table_expressions_cli import replay, visible_functions
from fixed_scalar_overloads import prior_guard

PRIOR = "163381c0fc1b86ae975a952762dfb90574cdb8f917bfa4865298de5e2a80f15e"
ROW_LOOKUP = FIXTURE.parents[1] / "2026-12-29-expression-lookup" / "row-notation.json"
ROW_SHA = "93f82ac777c97ef611a9924e9f45cda63b5b54b7349d4e6397bd2867fdb707f6"
SOURCES = "3ce36bacfe222dcdb9448955f2072eb3b58ca2db3f4bfa6be4eef97091752614"
SYNTAX = "626027b793f82a1f8cacf4c027a6592e9b038056ee80d68d9a3a7c8b15c8b31f"
BEFORE = "df5ab89b0caee3117be056aa4956a22f25425217d105319f58d3ec5c31838982"
NATIVE = "2a61826909e570a61137da6f736d8ffb732a0ee16088541e2273ab98a8ebd547"

COLUMNS = [("i", "integer"), ("label", "text"), ("flag", "boolean"),
           ("to_json", "integer"), ("count", "boolean"), ("abs", "integer"),
           ("rank", "text"), ("first_value", "text"), ("record_send", "text")]
PLAIN = "readings AS m"
RENAMED = "readings AS m(i,label,flag,item,enabled,amount,score,head,data)"


def cases():
    require(digest(FIXTURE) == PREVIOUS, "routine fixture changed")
    ddl = json.loads(FIXTURE.read_bytes())["schema"]["routineRegistry"]["definitions"]
    table = dict(name="readings", schema="public", exposeUnqualified=True,
                 columns=[dict(name=n, type=t, nullable=True) for n, t in COLUMNS])
    items = {}
    for key, expr, source in (
        ("toJsonField", "abs(m.to_json)", PLAIN),
        ("realJson", "lower(m.to_json::text)", PLAIN),
        ("realCount", "lower(m.count::text)", PLAIN),
        ("realRank", "lower(m.rank::text)", PLAIN),
        ("realFirst", "lower(m.first_value::text)", PLAIN),
        ("realSend", "lower(m.record_send::text)", PLAIN),
        ("realAbs", "abs(m.abs)", PLAIN),
        ("realFlag", "length(m.count)", PLAIN),
        ("realNested", "length(abs(m.to_json))", PLAIN),
        ("realList", "abs(m.to_json), length(m.count), lower(m.rank)", PLAIN),
        ("bareReal", "abs(to_json), length(count), lower(record_send)", PLAIN),
        ("renamedInput", "abs(m.item), length(m.enabled), lower(m.score)", RENAMED),
        ("hiddenLabel", "lower(m.to_json)", "readings m(id,to_json,b,item)"),
        ("hiddenCount", "length(m.count)", "readings m(id,count,b,item,enabled)"),
        ("sourceName", "abs(readings.to_json)", "readings"),
        ("qualified", "abs(public.readings.to_json)", "public.readings"),
        ("exposedByAlias", "lower(m.to_json::text)", RENAMED),
        ("partial", "lower(m.to_json::text)", "readings m(id,t,b,item)"),
        ("qualifiedSource", "lower(public.readings.row_to_json::text)", "public.readings"),
        ("recordName", "lower(readings.to_jsonb::text)", "readings"),
        ("altName", "lower(z.to_jsonb::text)", "public.readings z"),
        ("sameAlias", "lower(readings.to_jsonb::text)", "public.readings readings"),
        ("mixed", "length(m.to_json), lower(m.row_to_json::text)", PLAIN),
        ("multiple", "lower(m.row_to_json::text), length(m.to_jsonb::text)", PLAIN),
        ("concat", "lower(m.concat)", PLAIN),
        ("quote", "lower(m.quote_literal)", PLAIN),
        ("compress", "lower(m.pg_column_compression)", PLAIN),
        ("columnSize", "length(m.pg_column_size)", PLAIN),
        ("nulls", "length(m.num_nulls)", PLAIN),
        ("nonnulls", "abs(m.num_nonnulls)", PLAIN),
        ("hashRecord", "length(m.hash_record)", PLAIN),
        ("rowJson", "m.to_json, abs(m.i)", RENAMED),
        ("rowJsonb", "m.to_jsonb, lower(m.label)", PLAIN),
        ("rowText", "m.quote_nullable, lower(m.label)", PLAIN),
        ("rowBinary", "m.record_send, lower(m.label)", RENAMED),
        ("rowRegtype", "m.pg_typeof, length(m.flag)", PLAIN),
        ("rowNumeric", "m.pg_column_size, length(m.flag)", PLAIN),
        ("nestedSize", "length(abs(m.pg_column_size))", PLAIN),
        ("filter", "lower(m.label)", PLAIN + " WHERE m.pg_column_size > 0"),
        ("sort", "abs(m.i)", PLAIN + " ORDER BY m.to_jsonb"),
        ("filterSort", "length(m.pg_column_size)", PLAIN + " WHERE m.num_nulls = 0 ORDER BY m.quote_literal"),
        ("aggCount", "lower(m.count::text)", RENAMED),
        ("aggResult", "m.count, abs(1)", RENAMED),
        ("aggJson", "lower(m.json_agg::text)", PLAIN),
        ("aggArray", "lower(m.array_agg::text)", PLAIN),
        ("aggAny", "lower(m.any_value::text)", PLAIN),
        ("aggWhere", "lower(m.count::text)", RENAMED + " WHERE flag"),
        ("twoAgg", "lower(m.json_agg::text), lower(m.jsonb_agg::text)", PLAIN),
        ("aggFilter", "abs(m.i)", RENAMED + " WHERE m.count > 0"),
        ("aggFilterNested", "abs(m.i)", PLAIN + " WHERE length(m.json_agg::text) > 0"),
        ("aggColumn", "abs(m.i), m.count", RENAMED),
        ("aggColumnLast", "lower(m.count::text), m.label", RENAMED),
        ("aggSort", "length(i)", RENAMED + " ORDER BY m.count"),
        ("aggMixed", "lower(m.json_agg::text), lower(m.to_jsonb::text)", PLAIN),
        ("rank", "lower(m.rank::text)", RENAMED),
        ("window", "lower(m.first_value::text)", RENAMED),
        ("ordered", "lower(m.mode::text)", PLAIN),
        ("lead", "length(m.i), lower(m.lead::text)", PLAIN),
        ("badAbs", "abs(m.abs)", RENAMED),
        ("badSum", "length(m.sum)", PLAIN),
        ("badQualified", "lower(m.unknown_name::text)", PLAIN),
        ("badBare", "length(to_json)", RENAMED),
        ("badBareStock", "lower(to_jsonb::text)", PLAIN),
        ("badAlias", "abs(readings.to_json)", PLAIN),
        ("badTable", "lower(m.to_json::text)", "no_readings m"),
        ("systemCtid", "lower(m.ctid::text)", PLAIN),
        ("systemTableoid", "lower(m.tableoid::text)", PLAIN),
        ("systemXmin", "lower(m.xmin::text)", PLAIN),
        ("systemBare", "lower(ctid::text)", PLAIN),
        ("bareRow", "lower(m::text)", PLAIN),
        ("bareName", "lower(readings::text)", "readings"),
        ("values", "lower(v.to_json::text)", "(VALUES (1)) v(i)"),
        ("valuesReal", "lower(v.to_json::text)", "(VALUES (1)) v(to_json)"),
        ("wholeAlias", "m::text, lower(m::text)", PLAIN),
        ("wholeName", "readings::text, lower(readings::text)", "readings"),
        ("rowValues", "v.to_json::text, lower(v.to_json::text)", "(VALUES (1)) v(i)"),
    ):
        require(key not in items, key)
        items[key] = "SELECT " + expr + " FROM " + source
    for name in ("ctid", "tableoid", "xmin", "xmax", "cmin", "cmax"):
        items["cast-" + name] = f"SELECT m.{name}::text, lower(m.{name}::text) FROM {PLAIN}"
    return ddl, table, items


def lookup(db):
    require(digest(ROW_LOOKUP) == ROW_SHA, "whole-row inventory changed")
    inventory = json.loads(ROW_LOOKUP.read_bytes())["rowLookup"]
    catalog = db.execute("""
        SELECT p.proname::text, p.oid, p.prokind, a.aggkind, p.proretset,
               p.proargtypes::oid[], p.prorettype, p.pronargdefaults, p.provariadic
          FROM pg_catalog.pg_proc p LEFT JOIN pg_catalog.pg_aggregate a ON a.aggfnoid=p.oid
         WHERE p.pronamespace='pg_catalog'::regnamespace ORDER BY p.oid""").fetchall()
    require(len(catalog) == 3286 and fingerprint(catalog) == inventory["stockSha256"], "stock routines drifted")
    kinds = {"f": "function", "w": "window", "n": "aggregate", "h": "hypothetical", "o": "ordered"}
    return {fact["oid"]: dict(name=name, kind=kinds[fact["aggregate"] or fact["kind"]], stockOid=fact["oid"],
                             inputOid=fact["effectiveInput"], resultOid=fact["declaredResult"],
                             variadic=bool(fact["variadic"]))
            for name, fact in inventory["candidates"].items()}


def source_snapshot(db):
    row_oid, visible = db.execute("""
        SELECT reltype, pg_catalog.pg_table_is_visible(oid) FROM pg_catalog.pg_class
         WHERE oid='public.readings'::regclass AND relkind='r'""").fetchone()
    attrs = db.execute("""
        SELECT a.attname, pg_catalog.format_type(a.atttypid,a.atttypmod), a.attnotnull, c.collname
          FROM pg_catalog.pg_attribute a LEFT JOIN pg_catalog.pg_collation c ON c.oid=a.attcollation
         WHERE a.attrelid='public.readings'::regclass AND a.attnum>0 AND NOT a.attisdropped
         ORDER BY a.attnum""").fetchall()
    require(visible and attrs == [(n, t, False, "default" if t == "text" else None) for n, t in COLUMNS], attrs)
    return row_oid


def expressions(tree):
    # Aggregate arguments themselves contain TARGETENTRY nodes. Collect the
    # outer targets, then WHERE, then the extra ORDER BY expressions.
    source, _, targets = tree.rpartition(":targetList ")
    predicate = source.rpartition(":jointree ")[2].partition(" :mergeActionList")[0]
    targets = targets.partition(" :override")[0]
    project, order = [], []
    depth = 0
    for i, c in enumerate(targets):
        if c == "{":
            if depth == 0:
                start = i
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                entry = targets[start:i+1]
                require(entry.startswith("{TARGETENTRY "), entry)
                (order if entry.endswith(":resjunk true}") else project).append(entry)
    require(depth == 0 and project and predicate, tree)
    return " ".join([*project, predicate, *order])


def inspect(db, sql, fields, functions, lookup, row_oid):
    with db.transaction(force_rollback=True):
        aliases = ", ".join(f"c{i}" for i in range(len(fields)))
        db.execute(f"CREATE TEMP VIEW bound_row({aliases}) AS " + sql)
        attrs = db.execute("""
            SELECT a.atttypid, a.atttypmod, c.collname
              FROM pg_catalog.pg_attribute a LEFT JOIN pg_catalog.pg_collation c ON c.oid=a.attcollation
             WHERE a.attrelid='pg_temp.bound_row'::regclass AND a.attnum>0 ORDER BY a.attnum""").fetchall()
        tree, = db.execute("""
            SELECT ev_action::text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.bound_row'::regclass AND rulename='_RETURN'""").fetchone()
    columns = []
    for (name, oid), (typ, mod, coll) in zip(fields, attrs, strict=True):
        require(typ == oid and mod == -1, (sql, fields, attrs))
        columns.append((name, oid, coll))
    alias = re.search(r":eref \{ALIAS :aliasname (\w+)", tree)[1]
    terms = expressions(tree)
    calls = postorder(terms, functions)
    # Use the same child-before-parent traversal for aggregate nodes.
    nodes = terms.replace("{AGGREF :aggfnoid ", "{FUNCEXPR :funcid ")
    rows = [dict(f, qualifier=alias) for f in postorder(nodes, lookup)]
    variables = [(int(n), int(t)) for n, t in re.findall(r":varattno (-?\d+) :vartype (\d+)", terms)]
    whole = [t for n, t in variables if n == 0]
    require(all(oid in (row_oid, 2249) for oid in whole) and (not rows or len(whole) == len(rows)),
            (sql, variables, rows))
    require((":hasAggs true" in tree) == any(f["kind"] == "aggregate" for f in rows), (sql, rows))
    # OIDs for user-created composite types are local to a particular cluster.
    return calls, rows, columns, [(n, "readings" if t == row_oid else t) for n, t in variables]


def native(db, path, items, lookup):
    functions = visible_functions(db, path)
    row_oid = source_snapshot(db)
    by_name = {f["name"]: dict(f, qualifier="m") for f in lookup.values()}

    def describe_one(sql):
        with db.transaction(force_rollback=True):
            return describe(db, sql)

    def witness(expr, source):
        # A rejected query has no stored tree. Project its bound operands
        # separately to avoid the original grouping error.
        sql = f"SELECT {expr} FROM {source}"
        state, fields = describe_one(sql)
        require(state == "00000", (sql, state))
        return inspect(db, sql, fields, functions, lookup, row_oid)[:2]

    groups = {
        "aggFilter": (RENAMED, "abs(m.i)", "m.count"),
        # WHERE fails at the aggregate before invoking its enclosing length.
        "aggFilterNested": (PLAIN, "abs(m.i)", "m.json_agg"),
        "aggColumn": (RENAMED, "abs(m.i)", "m.count"),
        "aggColumnLast": (RENAMED, "lower(m.count::text)", "m.label"),
        "aggSort": (RENAMED, "length(i)", "m.count"),
        "aggMixed": (PLAIN, "lower(m.json_agg::text)", "lower(m.to_jsonb::text)"),
    }
    wrong = {"rank": "rank", "window": "first_value", "ordered": "mode", "lead": "lead"}
    result = {}
    for key, sql in items.items():
        state, fields = describe_one(sql)
        calls, rows, columns, variables = [], [], [], []
        if state == "00000":
            calls, rows, columns, variables = inspect(db, sql, fields, functions, lookup, row_oid)
            require(len(calls) == len(re.findall(r'\b(?:abs|length|lower)"?\(', sql)) > 0, (key, sql, calls))
        elif state == "42803":
            source, *parts = groups[key]
            for expr in parts:
                ordinary, selected = witness(expr, source)
                calls.extend(ordinary)
                rows.extend(selected)
        elif state == "42809":
            rows = [by_name[wrong[key]]]
            if key == "lead":
                calls, _ = witness("length(m.i)", PLAIN)
        else:
            require(state in ("42703", "42P01") and not fields, (sql, state))
        result[key] = dict(sqlstate=state, calls=calls, rowFields=rows, columns=columns, variables=variables)
    return result


# The previous binary already checked ordinary columns and missing names.
# Its report digest below includes both assurance levels on both spellings.
RETAINED = {
    "toJsonField", "realJson", "realCount", "realRank", "realFirst", "realSend", "realAbs", "realFlag",
    "realNested", "realList", "bareReal", "renamedInput", "hiddenLabel", "hiddenCount", "sourceName",
    "qualified", "badQualified", "badBare", "badBareStock", "badAlias", "badTable", "valuesReal",
}

EXAMPLES = {
    "realJson", "realCount", "hiddenLabel", "exposedByAlias", "partial", "qualifiedSource", "rowJson",
    "mixed", "filterSort", "aggCount", "aggFilterNested", "aggMixed", "window", "rank", "ordered",
    "badAbs", "cast-ctid", "wholeAlias", "valuesReal", "values",
}


def verify(key, observation, report):
    _, contract, checked = report
    require(contract.get("profile") == PROFILE and contract.get("externalConditions")
            and contract["assurance"] == "declarative" and contract.get("visibleRoutines") == observation["calls"]
            and not {"visibleRoutine", "visibleAmbiguity", "visibleMissing"}.intersection(contract),
            (key, observation, contract))
    if key not in ("values", "valuesReal", "rowValues"):
        require(any("table catalog" in c for c in contract["externalConditions"]), (key, contract))
    fields = observation["rowFields"]
    require(contract.get("visibleRowFields") == fields if fields else "visibleRowFields" not in contract,
            (key, fields, contract))
    state = observation["sqlstate"]
    if state == "00000":
        labels = {16: "bool", 17: "bytea", 20: "bigint", 23: "int32", 25: "text",
                  114: "json", 2206: "regtype", 3802: "jsonb"}
        # The checker makes a conservative nullability promise for these
        # results. The descriptor supplies labels, types and collations.
        columns = observation["columns"]
        outputs = [dict(name=n, type=labels[t], nullable=True) for n, t, _ in columns]
        require(contract["status"] == "valid" and contract["typePrecision"] == "exact"
                and contract["evidence"] == "declarative-derivation" and contract["catalogUnchanged"]
                and "diagnostic" not in contract and contract["outputColumns"] == outputs
                and contract["outputCollations"] == [c for _, _, c in columns], (key, outputs, contract))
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
    ddl, table, items = cases()
    require(fingerprint((ddl, table, items)) == SOURCES and len(items) == len(set(items.values())) == 82
            and RETAINED <= items.keys() and EXAMPLES <= items.keys(), "changed row test population")
    before, after, observed, profiles = {}, {}, {}, {}
    resolved, retained, states = Counter(), Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        db.execute("CREATE TABLE public.readings (" + ", ".join(f"{n} {t}" for n, t in COLUMNS) + ")")
        for definition in ddl:
            db.execute(definition)
        facts = lookup(db)
        for mode, search in PATHS.items():
            db.execute("SET LOCAL search_path TO " + ", ".join(search))
            path = ["pg_catalog", "public"] if mode == "implicit" else search
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,), (mode, path))
            schema = dict(tables=[table], routineRegistry=dict(searchPath=search, definitions=ddl))
            canonical, after[mode] = replay(binary, snapshot, schema, items, SYNTAX)
            observed[mode] = native(db, path, items, facts)
            require(native(db, path, canonical, facts) == observed[mode], (mode, "native rendering mismatch"))
            before[mode] = []
            changes, selected = Counter(), Counter()
            for index, (key, observation) in enumerate(observed[mode].items()):
                i = 2 * index
                verify(key, observation, after[mode][i])
                state = observation["sqlstate"]
                states[state] += 1
                selected.update(f["kind"] for f in observation["rowFields"])
                if key in RETAINED:
                    before[mode].extend(after[mode][i:i+2])
                    changes["retained/" + state] += 1
                    retained[state] += 1
                else:
                    before[mode].extend([prior_guard("select", {})] * 2)
                    changes["resolved/" + state] += 1
                    resolved[state] += 1
            if previous:
                require(replay(previous, snapshot, schema, items, SYNTAX) == (canonical, before[mode]),
                        (mode, "previous row reports changed"))
            examples = {k: dict(sql=items[k], **v) for k, v in observed[mode].items() if k in EXAMPLES}
            profiles[mode] = dict(searchPath=path, transitions=changes, fieldKinds=selected, examples=examples)
    require(fingerprint(before) == BEFORE and fingerprint(observed) == NATIVE,
            "native or predecessor row observations changed")
    require(resolved == {"00000": 96, "42803": 12, "42809": 8, "42703": 4}
            and retained == {"00000": 34, "42703": 6, "42P01": 4}, (resolved, retained))
    require(digest(binary) == start and (not previous or digest(previous) == PRIOR), "parser changed during replay")
    total = len(items) * len(PATHS)
    return dict(programs=len(items), contexts=total, table=table, profiles=profiles, states=states,
                priorDeferred=sum(resolved.values()), resolvedValid=resolved["00000"],
                resolvedInvalid=sum(resolved.values()) - resolved["00000"], deferred=0,
                retainedValid=retained["00000"], retainedInvalid=sum(retained.values()) - retained["00000"],
                nativeChecks=2 * total, typedChecks=2 * total, assuranceChecks=4 * total,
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
    print(result["contexts"], "row contexts,", result["resolvedValid"], "new valid,",
          result["resolvedInvalid"], "new invalid,", result["retainedValid"] + result["retainedInvalid"], "retained")
