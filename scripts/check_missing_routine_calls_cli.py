#!/usr/bin/env python3
"""Check missing SQL calls in supplied composite wrappers and named-call views."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_polymorphic_search_path_cli import statements
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA
from check_sql_signature_obligations_cli import pinned
from check_supplied_sql_arguments_cli import inspect


# Source, canonical SQL and AST are pinned before any native execution.
FORMS = "8f1fad66ac8fa4d380bab4a3b0ada81f0a44df180c62d5ada9782caf6be5b08b"
NATIVE = "23148eed818718c62f701f7395f540115f51fc51a0d4df4c8090e0a5769d6796"
PRIOR = "f03a3e3d46a9f7ba7c0758c109aea8700105f001ecf07dfbac9f188705b4b631"
RETAINED = "ecef2cecbc58ab2e31681d65a2a3a6b0e0d89c28175eaf514646aae78d6e6313"
BEFORE_WRAPPERS = "f0d015b8462011f4cf25beaf1976fbb558acd38a1d6425a1fe46d8c1fc9c1447"
WRAPPER_FORMS = "a99eb87bb15eb37b9c12fe48d759beac5e1c89f07042345311f6a46f25d824b4"
WRAPPER_BEFORE = "7c41d8bc812392d58b15ea2ace80c87c3a7f610a97b470571af47ca50a8ca7ea"
WRAPPER_HELD = "e2585d406e08938a4ddbfbe93c5705874fbf1a1f252c13dbd54e10dccc4b7852"
WRAPPER_NATIVE = "5e71ebef9999f0b481ed66340c1fcf59c4c0ff8bde41ce035990391accad051e"
PROFILE = "sqlean-pg16-supplied-absent-call-v0.1"
TARGETS = {"offset": 406, "plain": 408, "view": 348}
MISSING = (*TARGETS, "later")
# PostgreSQL 16.15 with no helpers, then with the matching helper installed.
STATES = {
    "offset": ("42883", "00000"), "plain": ("42883", "00000"), "view": ("42883", "00000"),
    "later": ("42883", "42703"), "earlier": ("42703", "42703"), "argument": ("42703", "42703"),
    "unbound": ("42703", "42703"), "attribute": ("00000", "00000"), "recursive": ("00000", "00000"),
    "builtin": ("00000", "00000"), "system": ("42883", "42883"), "qualified": ("42883", "00000"),
    "type_name": ("42883", "42883"),
}


def sources():
    keys, texts = pinned()
    helper, offset, plain = (texts[keys.index(i)] for i in (355, 356, 357))
    reg = dict(statements("src/test/regress/sql/polymorphism.sql"))
    dfunc, view = reg[934], reg[988]
    forms = dict(offset=offset, plain=plain, view=view,
                 later=view.replace("q1<q2", "q1<unknown1"),
                 earlier=view.replace("SELECT q1", "SELECT unknown1"),
                 argument=view.replace("q1>q2", "q1>unknown1"),
                 unbound=offset.replace("extractq2(t)", "extractq2(x)"),
                 attribute=offset.replace("extractq2(t)", "q2(t)"),
                 recursive=offset.replace("extractq2(t)", "extractq2_2(t)"),
                 builtin=offset.replace("extractq2(t)", "pg_column_size(t)"),
                 system=offset.replace("extractq2(t)", "ctid(t)"),
                 qualified=offset.replace("extractq2(t)", "public.extractq2(t)"),
                 type_name=offset.replace("extractq2(t)", "text(t)").replace("ret1 int8", "ret1 text"))
    require(forms.keys() == STATES.keys() and len(set(forms.values())) == len(forms), "changed call sites")
    # The supplied registry requires explicit schemas, as does the matching
    # native setup. Install just the helper being tested for each statement.
    forms["dfunc"] = dfunc.replace("function dfunc", "function public.dfunc")
    forms["extractq2"] = helper.replace("function extractq2", "function public.extractq2")
    return forms


def callee(key):
    return "dfunc" if key in ("view", "later", "earlier", "argument") else "extractq2"


def native(db, key, sql, helper, expected):
    # Keep installation and invocation errors outside the CREATE error handler.
    with db.transaction(force_rollback=True):
        if helper:
            db.execute(helper)
        found = db.execute("""SELECT proname FROM pg_proc WHERE pronamespace='public'::regnamespace
                              AND pg_function_is_visible(oid)""").fetchall()
        require(found == ([(callee(key),)] if helper else []), ("public inventory", key, found))
        try:
            db.execute(sql)
        except psycopg.Error as exc:
            require(exc.sqlstate == expected, (key, sql, expected, str(exc)))
            if key in MISSING and not helper:
                require(callee(key) in exc.diag.message_primary, ("wrong failed call", key, str(exc)))
            return [exc.sqlstate]
        require(expected == "00000", ("unexpected CREATE success", key, sql))
        # Never invoke an unbounded recursive definition.
        if key in ("offset", "plain", "qualified", "attribute"):
            fn = "extractq2_2_opt" if key == "plain" else "extractq2_2"
            result = db.execute(f"SELECT * FROM public.{fn}(ROW(19,43)::public.int8_tbl)")
            columns, data = [("ret1", 20)], [(43,)]
        elif key == "view":
            result = db.execute("SELECT * FROM public.dfview")
            columns, data = [(n, 20) for n in ("q1", "q2", "c3", "c4")], [(19, 43, 43, 19)]
        else:
            return ["00000"]
        require([(field.name, field.type_code) for field in result.description] == columns
                and result.fetchall() == data, ("wrong call result", sql))
        return ["00000", columns, data]


def postgres(bins, schema, forms):
    records = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        require(db.execute("SELECT current_schemas(true), current_setting('check_function_bodies')").fetchone()
                == (["pg_catalog", "public"], "on"), "stock path and SQL validator required")
        for table in schema["tables"]:
            attrs = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({attrs})")
        db.execute("INSERT INTO public.int8_tbl VALUES (19,43)")
        for key, states in STATES.items():
            records[key] = []
            for installed, expected in enumerate(states):
                outcomes = [native(db, key, forms[key][i], forms[callee(key)][i] if installed else None, expected)
                            for i in (0, 1)]
                require(outcomes[0] == outcomes[1], ("PostgreSQL round trip", key, outcomes))
                records[key].append(outcomes[0])
        require(db.execute("""SELECT NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
                              AND to_regclass('public.dfview') IS NULL""").fetchone() == (True,), "rollback")
    return records


def samples(schema, forms):
    registry = dict(searchPath=["public"], definitions=[])
    closed = dict(schema, routineRegistry=registry)
    public = dict(closed, tables=[dict(t, schema="public", exposeUnqualified=True) for t in schema["tables"]])
    yield "empty", closed, list(STATES), MISSING
    yield "public", public, MISSING, MISSING
    yield "open", schema, tuple(TARGETS), ()
    yield "installedFunction", dict(schema, routineRegistry=dict(registry, definitions=[forms["extractq2"][0]])), (
        "offset", "plain"), ()
    yield "installedViewHelper", dict(schema, routineRegistry=dict(registry, definitions=[forms["dfunc"][0]])), (
        "view",), ()
    # None of these contexts licenses a missing-call conclusion, even if
    # the SQL text is identical to one of the original regression cases.
    hidden = deepcopy(public)
    row, = [t for t in hidden["tables"] if t["name"] == "int8_tbl"]
    row["exposeUnqualified"] = False
    other = dict(schema, routineRegistry=dict(registry, definitions=[
        "CREATE FUNCTION public.unrelated(x integer) RETURNS integer LANGUAGE sql AS $$SELECT x$$"]))
    for mode, obj in [
        ("nonempty", other), ("path", dict(schema, routineRegistry=dict(registry, searchPath=["other"]))),
        ("extra", dict(closed, rawModeVariables=[])), ("hidden", hidden),
        ("noTable", dict(closed, tables=[t for t in schema["tables"] if t["name"] != "int8_tbl"])),
        ("malformed", dict(schema, routineRegistry=dict(registry, definitions=None))),
    ]:
        yield mode, obj, ("offset", "view"), ()


def changed(key, pair):
    stage = "view-definition" if callee(key) == "dfunc" else "sql-body"
    forbidden = {"viewColumns", "routineOutputColumns", "creationAssurance", "invocationAssurance"}
    for report, status in zip(pair, ("invalid", "rejected"), strict=True):
        require(report["status"] == status and report["diagnostic"]["code"] == "postgresql.42883"
                and report["profile"] == PROFILE and report["stage"] == stage
                and report["missingFunction"] == callee(key) and report["externalConditions"]
                and report["evidence"] == "none" and not any(k.startswith("output") for k in report)
                and forbidden.isdisjoint(report), (key, report))


def wrapper(pair, field="q2", callee_name="extractq2", label="ret1"):
    expected = dict(callee=callee_name, schema="public", input="int8_tbl", inputSchema="public",
                    fields=["q1", "q2"], argument="t", field=field, result=label, type="bigint")
    for row, status, evidence in zip(pair, ("valid", "checked"),
                                     ("declarative-derivation", "checker-acceptance"), strict=True):
        require(row["status"] == status and row["evidence"] == evidence
                and row["profile"] == "sqlean-pg16-routine-body-v0.1" and row["stage"] == "sql-body"
                and row["externalConditions"] and row["compositeCall"] == expected
                and row["outputColumns"] == row["outputCollations"] == []
                and {"diagnostic", "missingFunction", "creationAssurance", "invocationAssurance",
                     "outputRoutine", "outputRoutineRegistry", "outputCatalog"}.isdisjoint(row), row)


def wrapper_inputs(schema, forms):
    source = forms["offset"][0]
    table, = [t for t in schema["tables"] if t["name"] == "int8_tbl"]
    helper = forms["extractq2"][0]
    installed = dict(schema, routineRegistry=dict(searchPath=["public"], definitions=[helper]))
    twin = dict(installed, tables=[*schema["tables"], dict(table, name="wrapper_twin")])
    # Check the nominal input, including the two-column counterexample. The
    # same helper and caller text are used for the native installation below.
    yield "same_shape", twin, source.replace("t int8_tbl", "t wrapper_twin")
    yield "wrong_output", installed, source.replace("ret1 int8", "ret1 boolean")
    yield "position", installed, source.replace("extractq2(t)", "extractq2($1)")
    changed = helper.replace("extractq2", "project_field").replace("t.q2", "t.q1")
    yield "renamed", dict(schema, routineRegistry=dict(searchPath=["public"], definitions=[changed])), (
        source.replace("extractq2(t)", "project_field(t)").replace("ret1 int8", "value_out int8"))
    # The field, stock routine, same function and qualified cases also run
    # with the installed helper in the main native matrix.
    for key in ("attribute", "builtin", "recursive", "qualified", "unbound", "system"):
        yield key, installed, forms[key][0]
    yield "nonzero", installed, source.replace("offset 0", "offset 1")
    yield "extra", dict(installed, rawModeVariables=[]), source
    for key, props in [("hidden", dict(exposeUnqualified=False)), ("namespace", dict(schema="private"))]:
        yield key, dict(installed, tables=[dict(t, **props) if t == table else t for t in schema["tables"]]), source
    for key, definitions in [
        ("extra_helper", [helper, helper.replace("extractq2", "unrelated_project")]),
        ("field_absent", [helper.replace("t.q2", "t.not_a_field")]),
        ("expression", [helper.replace("t.q2", "t.q2 + 1")]),
        ("callee_schema", [helper.replace("public.extractq2", "other.extractq2")]),
    ]:
        yield key, dict(schema, routineRegistry=dict(searchPath=["public"], definitions=definitions)), source
    for key, name in [("field_collision", "q2"), ("stock_collision", "pg_column_size"),
                      ("self_collision", "extractq2_2")]:
        replacement = helper.replace("extractq2", name)
        yield key, dict(schema, routineRegistry=dict(searchPath=["public"], definitions=[replacement])), (
            source.replace("extractq2(t)", f"{name}(t)"))


def native_wrapper(db, key, schema, definition):
    # Do not execute recursive calls or negative mutations of the helper.
    expected = {"same_shape": "42883", "wrong_output": "42P13", "position": "00000", "renamed": "00000"}
    helper, = schema["routineRegistry"]["definitions"]
    with db.transaction(force_rollback=True):
        db.execute(helper)
        try:
            db.execute(definition)
        except psycopg.Error as exc:
            require(exc.sqlstate == expected[key], (key, str(exc)))
            return [exc.sqlstate]
        require(expected[key] == "00000", (key, definition))
        function = "extractq2_2"
        result = db.execute(f"SELECT * FROM public.{function}(ROW(19,43)::public.int8_tbl)")
        columns = [(field.name, field.type_code) for field in result.description]
        rows = result.fetchall()
        require((columns, rows) == (([("value_out", 20)], [(19,)]) if key == "renamed" else
                                    ([("ret1", 20)], [(43,)])), (key, columns, rows))
        return ["00000", columns, rows]


# The earlier checker deferred both ways a resolved projection can fail.
WRAPPER_PRIOR = "fb5aa4ea75510eac6f7419197fa81512a702b4eb5134f014e59a8c809182161d"
FAILURE_FORMS = "af00197bec5263fb112821c0d500b4bf6f550a3e6dfe8aef56a995a69da20179"
FAILURE_HELD = "ecf5c5f2c1cb6a4ca8753eb3be8cf05e0717e3ba9f8be0f0a8dfc0aeb11640bb"
FAILURE_NATIVE = "6f962606e4fd5493b26d12f2768ecc6b00b3a9bccd009e408e7fcdbd600ef78e"


def unresolved_wrapper():
    return [dict(assurance=level, status="unsupported", evidence="none",
                 profile="sqlean-pg16-routine-body-v0.1",
                 diagnostic=dict(code="routine_signature",
                                 message="Routine argument names or declared types exceed the supported signature profile"))
            for level in ("declarative", "executable")]


def refusal(pair, code, *, actual="int8_tbl", formal="int8_tbl", field="q2", helper_type="bigint",
            declared="bigint", name="extractq2", result="ret1"):
    expected = dict(callee=name, schema="public", input=actual, inputSchema="public", expectedInput=formal,
                    expectedInputSchema="public", field=field, helperType=helper_type, result=result, declaredType=declared)
    reason = "nominal-row-mismatch" if actual != formal else "wrapper-result-assignment"
    require(code == ("42883" if actual != formal else "42P13"), (expected, code))
    for tier, status, row in zip(("declarative", "executable"), ("invalid", "rejected"), pair, strict=True):
        require(row["status"] == status and row["assurance"] == tier and row["evidence"] == "none"
                and row["profile"] == "sqlean-pg16-routine-body-v0.1" and row["stage"] == "sql-body"
                and row["diagnostic"]["code"] == "postgresql." + code and row["diagnostic"]["message"]
                and row["refutation"] == reason and row["wrapperFailure"] == expected and row["externalConditions"]
                and not any(k.startswith("output") for k in row)
                and {"creationAssurance", "invocationAssurance", "compositeCall", "missingFunction"}.isdisjoint(row), row)


def failure_inputs(schema, forms):
    helper = forms["extractq2"][0]
    other = helper.replace("int8_tbl", "int4_tbl").replace("returns int8", "returns int4").replace("t.q2", "t.f1")
    text = helper.replace("returns int8", "returns text")
    table, = [t for t in schema["tables"] if t["name"] == "int8_tbl"]
    tables = [*schema["tables"], dict(table, name="wrapper_twin")]
    source = forms["offset"][0]

    def registry(*ddls, twin=False):
        return dict(tables=tables if twin else schema["tables"],
                    routineRegistry=dict(searchPath=["public"], definitions=list(ddls)))

    different = dict(formal="int4_tbl", field="f1", helper_type="integer")
    for k in ("plain", "offset"):
        yield k + "-argument", registry(other), forms[k][0], "42883", different
        yield k + "-assignment", registry(text), forms[k][0], "42P13", dict(helper_type="text")
    # The return type is also wrong, but the planner must bind the call first.
    both = source.replace("t int8_tbl", "t wrapper_twin").replace("ret1 int8", "ret1 boolean")
    yield "precedence", registry(helper, twin=True), both, "42883", dict(actual="wrapper_twin", declared="boolean")
    yield "position", registry(text), source.replace("extractq2(t)", "extractq2($1)"), "42P13", dict(helper_type="text")
    renamed = helper.replace("extractq2", "project_field").replace("t.q2", "t.q1")
    yield "renamed", registry(renamed), source.replace("extractq2(t)", "project_field(t)").replace(
        "ret1 int8", "value_out boolean"), "42P13", dict(field="q1", name="project_field",
                                                         result="value_out", declared="boolean")
    # A different overload, auxiliary data, or a different body requires its own evidence.
    yield "two-helpers", registry(other, helper), source, None, {}
    yield "two-overloads", registry(other, text), source, None, {}
    yield "extra", dict(registry(text), rawModeVariables=[]), source, None, {}
    yield "value", registry(text), source.replace("offset 0", "offset 1"), None, {}
    yield "unbound", registry(text), forms["unbound"][0], None, {}
    yield "other-path", registry(text.replace("public.", "elsewhere.")), source, None, {}
    yield "bad-helper", registry(text.replace("t.q2", "t.unknown_field")), source, None, {}


def failure_controls(binary, bins, path, schema, forms, before):
    cases = list(failure_inputs(schema, forms))
    path.write_text(json.dumps(schema))
    syntax = typed(binary, path, [s for _, _, s, _, _ in cases])
    entries = [[s, r["canonical"], r["ast"]] for (_, _, s, _, _), r in zip(cases, syntax, strict=True)]
    pin = fingerprint([cases, entries])
    require(pin == FAILURE_FORMS, ("wrapper failure syntax", pin))
    current, history, observations = {}, {}, {}
    with local_cluster(bins) as db:
        db.execute("SET search_path TO public")
        db.execute("CREATE TABLE public.int4_tbl (f1 integer)")
        for name in ("int8_tbl", "wrapper_twin"):
            db.execute(f"CREATE TABLE public.{name} (q1 bigint, q2 bigint)")
        for (key, env, _, code, facts), entry in zip(cases, entries, strict=True):
            path.write_text(json.dumps(env))
            (_, pair), = inspect(binary, path, [entry], [0])
            current[key] = pair
            if code is None:
                require(all("wrapperFailure" not in doc for doc in pair), (key, pair))
                history[key] = pair
                continue
            history[key] = unresolved_wrapper()
            if before:
                require(pair == history[key], (key, pair))
            else:
                refusal(pair, code, **facts)
            helper, = env["routineRegistry"]["definitions"]
            for sql in entry[:2]:
                with db.transaction(force_rollback=True):
                    db.execute(helper)
                    try:
                        db.execute(sql)
                    except psycopg.Error as exc:
                        require(exc.sqlstate == code, (key, sql, code, exc.sqlstate))
                        observations.setdefault(key, []).append(exc.sqlstate)
                    else:
                        raise AssertionError(("expected SQL body failure", key, sql))
    require(fingerprint(observations) == FAILURE_NATIVE, ("wrapper failure observations", fingerprint(observations)))
    require(fingerprint(history) == FAILURE_HELD, ("wrapper prior", fingerprint(history)))
    return dict(controls=len(cases), native=observations, priorSha256=FAILURE_HELD, formsSha256=FAILURE_FORMS,
                reportsSha256=fingerprint(current), nativeSha256=FAILURE_NATIVE, typedChecks=len(cases)*2,
                directAssuranceChecks=len(cases)*4)


def wrapper_controls(binary, bins, path, schema, forms, before=False, before_failures=False):
    cases = list(wrapper_inputs(schema, forms))
    path.write_text(json.dumps(schema))
    batch = typed(binary, path, [text for _, _, text in cases])
    all_forms = [[text, item["canonical"], item["ast"]] for (_, _, text), item in zip(cases, batch, strict=True)]
    source_pin = fingerprint([cases, all_forms])
    require(len(cases) == 21 and source_pin == WRAPPER_FORMS, ("wrapper syntax or input drift", source_pin))
    reports, native, held, prior = [], {}, [], []
    for (key, obj, _), entry in zip(cases, all_forms, strict=True):
        path.write_text(json.dumps(obj))
        (_, pair), = inspect(binary, path, [entry], [0])
        reports.append([key, pair])
        negative = key in ("same_shape", "wrong_output") and not (before or before_failures)
        prior.append([key, unresolved_wrapper()] if negative else reports[-1])
        if key not in ("position", "renamed"):
            held.append(prior[-1])
        if negative:
            if key == "same_shape":
                refusal(pair, "42883", actual="wrapper_twin")
            else:
                refusal(pair, "42P13", declared="boolean")
        elif key in ("position", "renamed") and not before:
            if key == "renamed":
                wrapper(pair, "q1", "project_field", "value_out")
            else:
                wrapper(pair)
        else:
            reason = "function_signature" if key == "stock_collision" else "routine_signature"
            require(pair[0]["status"] == "unsupported" and pair[0]["diagnostic"]["code"] == reason
                    and all("compositeCall" not in row for row in pair), (key, pair))
    require(fingerprint(held) == WRAPPER_HELD, ("changed wrapper boundaries", fingerprint(held)))
    require(fingerprint(prior) == (WRAPPER_BEFORE if before else WRAPPER_PRIOR),
            ("changed wrapper baseline", fingerprint(prior)))
    with local_cluster(bins) as db:
        for table in ("int8_tbl", "wrapper_twin"):
            db.execute(f"CREATE TABLE public.{table} (q1 bigint, q2 bigint)")
        for (key, obj, _), entry in zip(cases, all_forms, strict=True):
            if key in ("position", "renamed", "same_shape", "wrong_output"):
                left, right = [native_wrapper(db, key, obj, text) for text in entry[:2]]
                require(left == right, (key, left, right))
                native[key] = left
    require(fingerprint(native) == WRAPPER_NATIVE, ("wrapper observations changed", fingerprint(native)))
    return dict(contexts=len(cases), retained=len(held) if before or before_failures else len(held)-2,
                restoredSha256=fingerprint(prior), nativeChecks=2 * len(native),
                native=native, nativeSha256=WRAPPER_NATIVE, formsSha256=source_pin,
                priorSha256=WRAPPER_BEFORE, retainedSha256=WRAPPER_HELD,
                reportsSha256=fingerprint(reports), typedChecks=2*len(cases), directAssuranceChecks=4*len(cases))


def replay(binary, path, schema, forms, prior=False, before_wrappers=False):
    history, opened = [], {}
    reports, retained, changes, groups = [], [], [], {}
    for mode, obj, keys, new in samples(schema, forms):
        path.write_text(json.dumps(obj))
        counts = groups[mode] = Counter()
        batch = [forms[key] for key in keys]
        for i, pair in inspect(binary, path, batch, range(len(batch))):
            key = keys[i]
            doc = pair[0]
            counts[doc["status"]] += 1
            reports.append([mode, key, pair])
            if mode == "open":
                opened[key] = pair
            # Both installed wrappers previously had the same exact reports
            # as on the open table list. Reproduce all old pins using only
            # these two prior reports, and compare live tier results separately.
            if mode == "installedFunction":
                if prior or before_wrappers:
                    require(pair == opened[key], ("changed prior installed wrapper", key, pair))
                else:
                    wrapper(pair)
                    changes.append([mode, key])
                history.append([mode, key, opened[key]])
                retained.append(history[-1])
                continue
            history.append(reports[-1])
            if key in new:
                changes.append([mode, key])
                if prior:
                    reason = "named_function_signature" if callee(key) == "dfunc" else "routine_signature"
                    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == reason, (key, doc))
                else:
                    changed(key, pair)
            else:
                require("missingFunction" not in doc and doc["profile"] != PROFILE, (mode, key, doc))
                if mode == "installedViewHelper":
                    require(doc["status"] == "valid" and doc["polymorphicView"]["stage"] == "created"
                            and [c["name"] for c in doc["viewColumns"]] == ["q1", "q2", "c3", "c4"], doc)
                retained.append(reports[-1])
    added = 0 if prior or before_wrappers else 2
    require(len(changes) == 8 + added and len(retained) == 27 and fingerprint(retained) == RETAINED,
            ("changed boundary evidence", fingerprint(retained)))
    require(fingerprint(history) == (PRIOR if prior else BEFORE_WRAPPERS),
            ("changed historical reports", fingerprint(history)))
    return reports, dict(cohorts=groups, counts=sum(groups.values(), Counter()), contexts=len(reports),
                         retained=len(retained) - added, changed=changes, reportsSha256=fingerprint(reports),
                         typedChecks=2*len(reports), directAssuranceChecks=4*len(reports))


# Source lookup precedes target function lookup. Keep the stock index
# probes separate from the original composite and named-call cohort.
INDEXES = ("pg_class_oid_index", "pg_index_indexrelid_index")
SHADOW_FORMS = "6ce7d4015694def28514a30898c3f00c67fecf0a53aa6ed1279078ee760a5634"
SHADOW_NATIVE = "49ae4dfcda123cb0a69b925757a3d1f2e832fc80a2af36885ba383a0b594835b"
SHADOW_PRIOR = "46c82cdc214f4bd909d389558a14a9d59307f7ddc74c24a8a564450fe9d5d33c"
SHADOW_RETAINED = "0a7599508d349d0b013bcef6d4f8483922c9935e37b8516c702a88430f8e9671"


def shadow_forms(binary, path):
    sql = {f"{n}.{kind}": f"CREATE VIEW probe AS SELECT q1, missing({arg}) FROM {n};"
           for name in (*INDEXES, "pg_class") for n in (name, "public." + name)
           for kind, arg in (("positional", "q1"), ("named", "x := q1"))}
    syntax = typed(binary, path, list(sql.values()))
    return {key: [s, t["canonical"], t["ast"]] for (key, s), t in zip(sql.items(), syntax, strict=True)}


def shadow_native(bins, forms):
    results = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for n in (*INDEXES, "pg_class"):
            db.execute(f"CREATE TABLE public.{n}(q1 bigint, q2 bigint)")
        for key, (sql, printed, _) in forms.items():
            relation = key.rsplit(".", 1)[0]
            if relation.startswith("public."):
                expected = ("public", "r", "42883")
            elif relation in INDEXES:
                expected = ("pg_catalog", "i", "42809")
            else:
                expected = ("pg_catalog", "r", "42703")
            namespace, kind = db.execute("""SELECT n.nspname, c.relkind
                FROM pg_catalog.pg_class c JOIN pg_catalog.pg_namespace n ON n.oid=c.relnamespace
                WHERE c.oid=to_regclass(%s)""", (relation,)).fetchone()
            for text in (sql, printed):
                try:
                    with db.transaction(force_rollback=True):
                        db.execute(text)
                except psycopg.Error as exc:
                    observation = (namespace, kind, exc.sqlstate)
                    require(observation == expected and results.setdefault(key, observation) == observation,
                            (text, expected, observation, str(exc)))
                else:
                    raise AssertionError(("unexpected shadowed view", text))
    return results


def unknown_metadata(schema, name):
    for level in ("table", "column", "registry"):
        obj = deepcopy(schema)
        t, = [row for row in obj["tables"] if row["name"] == name]
        nested = {"table": t, "column": t["columns"][0], "registry": obj["routineRegistry"]}
        nested[level]["unknownTag"] = True
        yield level, obj


def shadow_samples(schema, forms, shadows):
    registry = dict(searchPath=["public"], definitions=[])
    seed, = [row for row in schema["tables"] if row["name"] == "int8_tbl"]
    for name in (*INDEXES, "pg_class"):
        tables = dict(tables=[dict(seed, name=name)])
        closed = dict(tables, routineRegistry=registry)
        keys = [f"{name}.{kind}" for kind in ("positional", "named")]
        both = keys + ["public." + k for k in keys]
        yield "closed", closed, {k: shadows[k] for k in both}, name if name in INDEXES else None
        if name in INDEXES:
            for level, obj in (("tables", tables), *unknown_metadata(closed, name)):
                yield level, obj, {k: shadows[k] for k in keys}, None
    for level, obj in unknown_metadata(dict(schema, routineRegistry=registry), "int8_tbl"):
        yield level, obj, {k: forms[k] for k in TARGETS}, None


def shadow_replay(binary, path, schema, forms, shadows, prior=False):
    reports, held, changes = [], [], []
    for mode, obj, batch, index in shadow_samples(schema, forms, shadows):
        path.write_text(json.dumps(obj))
        keys = list(batch)
        for i, pair in inspect(binary, path, list(batch.values()), range(len(keys))):
            key, doc = keys[i], pair[0]
            reports.append([mode, key, pair])
            for report in pair:
                require(not {"missingFunction", "viewColumns", "routineOutputColumns"}.intersection(report)
                        and not any(k.startswith("output") for k in report) and report["evidence"] == "none",
                        (mode, key, report))
            if index and not key.startswith("public."):
                changes.append([mode, key])
                if not prior:
                    for report, status in zip(pair, ("invalid", "rejected"), strict=True):
                        require(report["status"] == status and report["profile"] == PROFILE
                                and report["diagnostic"]["code"] == "postgresql.42809"
                                and report["stage"] == "view-definition" and report["sourceIndex"] == index
                                and report["externalConditions"], (mode, key, report))
                    continue
            else:
                held.append(reports[-1])
            if key in ("plain", "offset"):
                reason = "environment.routineRegistry" if mode == "registry" else "routine_signature"
            else:
                reason = "function_signature" if key.endswith(".positional") else "named_function_signature"
            require(doc["status"] == ("invalid" if reason == "environment.routineRegistry" else "unsupported")
                    and doc["diagnostic"]["code"] == reason and "sourceIndex" not in doc, (mode, key, doc))
    require(len(changes) == 4 and len(held) == 33 and fingerprint(held) == SHADOW_RETAINED,
            ("changed source boundaries", fingerprint(held)))
    if prior:
        require(fingerprint(reports) == SHADOW_PRIOR, ("changed prior source replay", fingerprint(reports)))
    return reports, dict(contexts=len(reports), counts=Counter(pair[0]["status"] for _, _, pair in reports),
                         retained=len(held), changed=changes, reportsSha256=fingerprint(reports),
                         typedChecks=2*len(reports), directAssuranceChecks=4*len(reports))


def index_inventory(binary, bins, path):
    # Every name is obtained from the stock server before creating any
    # user tables. The digest pins the complete PostgreSQL 16.15 list.
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        db.execute("SET search_path=public")
        names = sorted(n for n, in db.execute("""SELECT relname FROM pg_catalog.pg_class
            WHERE relnamespace='pg_catalog'::regnamespace AND relkind='i'"""))
        require(len(names) == 124 and fingerprint(names) ==
                "e20dde15efdbdd24cb780a758464e80420d5503758ecafeafc17fd8ef4670550", names)
        for name in names:
            db.execute(f'CREATE TABLE public."{name}" (q1 bigint)')
        tables = [dict(name=n, columns=[dict(name="q1", type="bigint", nullable=True)]) for n in names]
        path.write_text(json.dumps(dict(tables=tables, routineRegistry=dict(searchPath=["public"], definitions=[]))))
        sql = [f'CREATE VIEW probe AS SELECT missing(q1) FROM "{n}"' for n in names]
        original = typed(binary, path, sql)
        printed = typed(binary, path, [r["canonical"] for r in original])
        for name, text, a, b in zip(names, sql, original, printed, strict=True):
            require(all(a[k] == b[k] for k in ("ast", "canonical", "static")), (name, a, b))
            doc = a["static"]
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.42809"
                    and doc["sourceIndex"] == name and "missingFunction" not in doc, (name, doc))
            for form in (text, a["canonical"]):
                try:
                    with db.transaction(force_rollback=True):
                        db.execute(form)
                except psycopg.Error as exc:
                    require(exc.sqlstate == "42809", (form, exc.sqlstate))
                else:
                    raise AssertionError(("index accepted as view source", form))
        return dict(indexes=len(names), namesSha256=fingerprint(names), sqlstate="42809",
                    typedChecks=2*len(sql), nativeChecks=2*len(sql),
                    reportsSha256=fingerprint([r["static"] for r in original]))


def run(args, root):
    binary, postgres_bin = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed nine-table input")
    schema = json.loads(INPUT.read_bytes())["schema"]
    path = root / "schema.json"
    path.write_text(json.dumps(schema))
    sql = sources()
    syntax = typed(args.binary, path, list(sql.values()))
    forms = {key: [source, row["canonical"], row["ast"]]
             for (key, source), row in zip(sql.items(), syntax, strict=True)}
    require(fingerprint(forms) == FORMS, ("changed SQL, canonical forms or AST", fingerprint(forms)))
    observations = postgres(args.local_bin, schema, forms)
    require(fingerprint(observations) == NATIVE, ("changed native outcomes", fingerprint(observations)))
    shadows = shadow_forms(args.binary, path)
    require(fingerprint(shadows) == SHADOW_FORMS, ("source SQL or AST changed", fingerprint(shadows)))
    stock = shadow_native(args.local_bin, shadows)
    require(fingerprint(stock) == SHADOW_NATIVE, ("changed pg_catalog visibility", fingerprint(stock)))
    before = None
    if args.prior_binary:
        original = digest(args.prior_binary)
        before, prior = replay(args.prior_binary, path, schema, forms, prior=True)
        old_sources, old_info = shadow_replay(args.prior_binary, path, schema, forms, shadows, prior=True)
        require(digest(args.prior_binary) == original, "changed prior binary")
    after, result = replay(args.binary, path, schema, forms, before_wrappers=args.before_wrappers)
    result["wrapperControls"] = wrapper_controls(args.binary, args.local_bin, path, schema, forms, args.before_wrappers,
                                                  args.before_wrapper_failures)
    result["failureControls"] = failure_controls(args.binary, args.local_bin, path, schema, forms,
                                                 args.before_wrappers or args.before_wrapper_failures)
    result["beforeWrappersSha256"] = BEFORE_WRAPPERS
    new_sources, info = shadow_replay(args.binary, path, schema, forms, shadows)
    if before is not None:
        diff = [[mode, key] for (mode, key, old), (_, _, new) in zip(before, after, strict=True) if old != new]
        require(result["changed"] == diff, ("unexpected changes from 17af39d", diff))
        result["priorBinarySha256"] = original
        result["priorCounts"] = prior["counts"]
        diff = [[mode, key] for (mode, key, old), (_, _, new) in zip(old_sources, new_sources, strict=True)
                if old != new]
        require(info["changed"] == diff, ("unexpected source changes from 17af39d", diff))
        info["priorCounts"] = old_info["counts"]
    info.update(formsSha256=SHADOW_FORMS, nativeSha256=SHADOW_NATIVE,
                priorSha256=SHADOW_PRIOR, retainedSha256=SHADOW_RETAINED,
                nativeChecks=2*len(stock), nativeStates=Counter(row[2] for row in stock.values()),
                fixtureTypedChecks=len(shadows))
    result["sourceShadows"] = info
    result["indexInventory"] = index_inventory(args.binary, args.local_bin, path)
    require(binary == digest(args.binary) and postgres_bin == digest(args.local_bin / "postgres"), "changed executable")
    result.update(binarySha256=binary, postgresSha256=postgres_bin, driverSha256=digest(Path(__file__)),
                  postgresCommit=COMMIT, serverVersion=160015, formsSha256=FORMS, nativeSha256=NATIVE,
                  priorSha256=PRIOR, retainedSha256=RETAINED, regressionIndices=TARGETS,
                  nativeChecks=4*len(observations), fixtureTypedChecks=len(forms),
                  nativeStates={name: Counter(pair[k][0] for pair in observations.values())
                                for k, name in enumerate(("empty", "installed"))})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--before-wrapper-failures", action="store_true",
                        help="require the previous deferrals for incompatible SQL wrappers")
    parser.add_argument("--before-wrappers", action="store_true",
                        help="check the preceding executable including its two unresolved installed wrappers")
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        result = run(args, Path(root))
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Missing SQL routine calls", result["contexts"], result["counts"], len(result["changed"]), "resolved")


if __name__ == "__main__":
    main()
