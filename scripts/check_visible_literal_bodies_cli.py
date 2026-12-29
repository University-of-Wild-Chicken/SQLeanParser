#!/usr/bin/env python3
"""Check visible overloads with bare strings in SELECT, SQL and PL/pgSQL.

Use the same supplied declarations under both routine paths. PostgreSQL
checks SQL bodies at creation and prepares these PL/pgSQL expressions on
first invocation. Each DO block runs as part of its own statement.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from array_json_overloads import typed_report
from check_array_dimensions_cli import programs
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_range_literal_bodies_cli import native as native_body
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import PATHS, PROFILE
from check_visible_variadic_cli import TYPES, observe
from fixed_scalar_overloads import prior_guard

PRIOR = "3ec204d9054d1cbd398f3e326848f0555267494b641f798584058b6377368083"
PRIOR_REPORTS = "7e3eef51cb351f0b38daf9e92b2a7112e50a781be7a73d648b04258d14fcb724"
SOURCES = "58756e09444a6c730ec60631c7e8df1785e3f139efd9c78ff7a3e65d9e4eba83"
SYNTAX = "1e37e086489e3e4c3705a16b92724851476b0f54d1a7cda5f0a79481ec664d7b"
NATIVE = {
    "implicit": "115aa2307189147021d93176982b6321bab38d0a127ed61a2868e24935cb4dd4",
    "publicFirst": "854716bc6f2fa3ab93e470889c98ce90280b572b98478d62e238a59866fd746a",
}


def definitions():
    return [f"CREATE FUNCTION public.{spec} RETURNS {typ} LANGUAGE SQL AS $$SELECT NULL::{typ}$$"
            for spec, typ in (("abs(integer)", "integer"), ("length(text)", "integer"),
                              ("lower(text)", "text"), ("to_hex(integer)", "text"),
                              ("mod(integer,integer)", "integer"), ("mod(integer,boolean)", "integer"),
                              ("gcd(text,VARIADIC text[])", "integer"))]


def cases():
    # Each failing conversion follows a valid call with the same supplied
    # types. Changing the unknown literal's contents cannot change lookup.
    for name, args, result, state in (
        ("abs", ("'1'",), "double precision", "00000"),
        ("abs", ("'bad'",), "double precision", "22P02"),
        ("abs", ("VARIADIC '2'",), "double precision", "00000"),
        ("abs", ("VARIADIC 'bad'",), "double precision", "22P02"),
        ("length", ("'123'",), "integer", "00000"),
        ("lower", ("'It''s É'",), "text", "00000"),
        ("to_hex", ("'1'",), "text", "42725"),
        ("to_hex", ("VARIADIC '1'",), "text", "42725"),
        ("mod", ("1", "'2'"), "integer", "00000"),
        ("mod", ("1", "'bad'"), "integer", "22P02"),
        ("gcd", ("'1'", "'2'"), "integer", "00000"),
        ("gcd", ("'1'", "VARIADIC ARRAY['2']"), "integer", "00000"),
    ):
        call = f"{name}({', '.join(args)})"
        for kind, sql in programs(result, call):
            yield name, len(args), args[-1].startswith("VARIADIC "), result, state, kind, sql


def failed_query(db, path, name, marked, sql, state, winners):
    try:
        with db.transaction(force_rollback=True):
            db.execute("CREATE TEMP VIEW chosen AS " + sql)
    except psycopg.Error as err:
        require(err.sqlstate == state, (path, sql, state, err.sqlstate))
        if state == "22P02":
            # PostgreSQL aborts view creation on conversion failure. Check
            # the target type in its diagnostic against the valid peer.
            binding = winners[name, marked]
            target = binding["inputs"][-1]
            require(err.diag.message_primary == f'invalid input syntax for type {target}: "bad"',
                    (sql, binding, err.diag.message_primary))
            return binding
        require(name == "to_hex" and state == "42725", (path, sql, state))
        visible = db.execute("""
            SELECT proargtypes::oid[] FROM pg_catalog.pg_proc
             WHERE proname='to_hex' AND pg_catalog.pg_function_is_visible(oid)""").fetchall()
        vectors = sorted([TYPES[t] for t in inputs] for inputs, in visible)
        require(vectors == [["bigint"], ["integer"]], (path, sql, vectors))
        return dict(name=name, inputs=["unknown"], candidateInputs=vectors, candidates=len(vectors),
                    variadicNotation=marked, searchPath=path)
    raise AssertionError(("unexpected PostgreSQL acceptance", path, sql))


def native(db, path, items):
    evidence, bindings, winners = [], {}, {}
    for name, arity, marked, result, state, kind, sql in items:
        key = name, marked, state
        if kind == "select":
            if state == "00000":
                actual, binding, collation = observe(db, path, (name, arity, marked, sql))
                schema = {"abs": "pg_catalog", "gcd": "public"}.get(name, path[0])
                require(actual == state and binding["result"] == result and binding["schema"] == schema
                        and collation == ("default" if result == "text" else None), (path, sql, binding, collation))
                winners[name, marked] = binding
            else:
                binding, collation = failed_query(db, path, name, marked, sql, state, winners), None
            bindings[key] = binding, collation
            evidence.append((state, binding, collation))
        else:
            actual = native_body(db, kind, sql)
            expected = (state, None)
            if kind.startswith("plpgsql") or (kind.startswith("sql") and state == "00000"):
                expected = "00000", state
            require(actual == expected, (path, kind, sql, expected, actual))
            evidence.append(actual)
    require(len(bindings) == 12, (path, bindings))
    return evidence, bindings


def verify(kind, state, binding, collation, row, contract, checked):
    sql = row["source"]
    ambiguous = state == "42725"
    field = "visibleAmbiguity" if ambiguous else "visibleRoutine"
    require(contract["profile"] == PROFILE and contract["externalConditions"]
            and contract["assurance"] == "declarative" and contract.get(field) == binding
            and ("visibleRoutine" not in contract if ambiguous else "visibleAmbiguity" not in contract),
            (sql, binding, contract))
    if state == "00000":
        columns, collations = [], []
        if kind == "select":
            typ = binding["result"]
            columns = [dict(name="v", type="int32" if typ == "integer" else typ, nullable=True)]
            collations = [collation]
            require(contract["catalogUnchanged"], (sql, contract))
        require(contract["status"] == "valid" and contract["evidence"] == "declarative-derivation"
                and contract["typePrecision"] == "exact" and "diagnostic" not in contract
                and contract["outputColumns"] == columns and contract["outputCollations"] == collations,
                (sql, columns, collations, contract))
        expected = dict(contract, assurance="executable", status="checked",
                        evidence="checker-acceptance", typePrecision="family")
    else:
        require(contract["status"] == "invalid" and contract["evidence"] == "none"
                and contract["diagnostic"]["code"] == "postgresql." + state
                and "outputColumns" not in contract and "outputCollations" not in contract, (sql, state, contract))
        expected = dict(contract, assurance="executable", status="rejected")
    if kind != "select":
        stage = "plpgsql-inline" if kind == "do" else "plpgsql-body" if kind.startswith("plpgsql") else "sql-body"
        require(contract["stage"] == stage, (sql, stage, contract))
    if kind.startswith("plpgsql"):
        creation = contract["creationAssurance"]
        require(creation["stage"] == "plpgsql-creation" and creation["assurance"] == "declarative"
                and creation["evidence"] == "none", (sql, creation))
        expected["creationAssurance"] = dict(creation, assurance="executable")
    require(checked == expected, (sql, checked, expected))
    typed_report(kind, "resolved", row, contract)


def run(binary, bins, snapshot):
    start, items, ddl = digest(binary), list(cases()), definitions()
    require(fingerprint([ddl, items]) == SOURCES, "literal body programs changed")
    profiles, states, stages, reports = {}, Counter(), Counter(), []
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "need PostgreSQL 16.15 with body validation enabled")
        for definition in ddl:
            db.execute(definition)
        for mode, search in PATHS.items():
            db.execute("SET LOCAL search_path TO " + ", ".join(search))
            path = ["pg_catalog", "public"] if mode == "implicit" else search
            require(db.execute("SELECT current_schemas(true)").fetchone() == (path,), (mode, path))
            schema = dict(tables=[], routineRegistry=dict(searchPath=search, definitions=ddl))
            rows = typed(binary, snapshot, [s[-1] for s in items], schema)
            require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "literal syntax drift")
            rendered = typed(binary, snapshot, [r["canonical"] for r in rows], schema)
            canonical = [(*item[:-1], r["canonical"]) for item, r in zip(items, rows, strict=True)]
            observations, bindings = native(db, path, items)
            require(native(db, path, canonical) == (observations, bindings)
                    and fingerprint(observations) == NATIVE[mode], (mode, fingerprint(observations)))
            prior = []
            for item, a, b in zip(items, rows, rendered, strict=True):
                name, _, marked, _, state, kind, sql = item
                require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                        and b["source"] == a["canonical"].removesuffix(";"), (mode, sql))
                states[state] += 1
                stages[kind + "/" + state] += 1
                pair = []
                for text, row in ((sql, a), (a["canonical"], b)):
                    contract = direct(binary, snapshot, text, "contract")
                    checked = direct(binary, snapshot, text, "checked")
                    verify(kind, state, *bindings[name, marked, state], row, contract, checked)
                    reports.append((row["static"], contract, checked))
                    # The old guard included the separately decoded DO block
                    # for each spelling. Retain that evidence in the replay.
                    prior.append(prior_guard(kind, row["static"]))
                    pair.append((contract, checked))
                require(pair[0] == pair[1], ("literal assurance round trip", mode, sql, pair))
            require(fingerprint(prior) == PRIOR_REPORTS, (mode, "prior overload reports changed"))
            queries = [obs for item, obs in zip(items, observations, strict=True) if item[-2] == "select"]
            profiles[mode] = dict(searchPath=path, nativeSha256=NATIVE[mode], queries=queries,
                                  priorReportsSha256=PRIOR_REPORTS)
    require(states == {"00000": 112, "22P02": 48, "42725": 32} and len(stages) == 24, (states, stages))
    require(start == digest(binary), "binary changed during comparison")
    total = sum(states.values())
    return dict(contexts=total, programs=len(items), states=states, stages=stages, profiles=profiles,
                resolvedValid=states["00000"], resolvedInvalid=total - states["00000"], priorDeferred=total,
                nativeChecks=2 * total, typedChecks=2 * total, assuranceChecks=4 * total, sourcesSha256=SOURCES,
                syntaxSha256=SYNTAX, reportsSha256=fingerprint(reports), priorBinarySha256=PRIOR,
                binarySha256=start, driverSha256=digest(Path(__file__)), serverVersion=160015,
                postgresSha256=digest(bins / "postgres"))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as folder:
        result = run(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "visible literal contexts", result["resolvedValid"], "valid,",
          result["resolvedInvalid"], "invalid")
