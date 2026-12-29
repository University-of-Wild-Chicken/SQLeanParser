#!/usr/bin/env python3
"""Check PostgreSQL 16.15 implicit scalar casts under competing routine definitions."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_scalar_overloads as overloads
from check_array_dimensions_cli import programs
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_range_literal_bodies_cli import native as native_body
from json_delete_overloads import typed_report as supplied_report

# The third field is the stock result OID, or SQLSTATE if stock lookup fails.
# Each public definition instead returns boolean (integer for isfinite).
CASTS = (
    ("age", "date", 1186),
    ("quote_ident", "varchar", 25),
    ("float4abs", "smallint", 700),
    ("date_trunc", "varchar,timestamp", 1114),
    ("date_part", "varchar,date", 701),
    ("isfinite", "time", 16),
    ("gcd", "smallint,numeric", 1700),
    ("float8pl", "integer,double precision", 701),
    ("pg_size_pretty", "smallint", "42725"),
    ("to_hex", "smallint", "42725"),
)
# Identical signatures are sensitive to *where* pg_catalog is searched.
EXACT = (
    ("age", "timestamp", 1186),
    ("float4abs", "real", 700),
    ("gcd", "numeric,numeric", 1700),
    ("float8pl", "double precision,double precision", 701),
    ("pg_size_pretty", "bigint", 25),
)
BODY_NAMES = {"quote_ident", "date_trunc", "isfinite"}
TYPES = {16: "bool", 23: "integer", 25: "text", 700: "real", 701: "double precision",
         1114: "timestamp", 1186: "interval", 1700: "numeric"}


def definitions(namespace, signatures):
    result = []
    for name, types, stock in signatures:
        target, value = ("integer", "1") if stock == 16 else ("boolean", "true")
        result.append(f"CREATE FUNCTION {namespace}.{name}({types}) RETURNS {target} "
                      f"LANGUAGE SQL AS $$SELECT {value}$$")
    return result


def calls(name, types):
    args = [f"CAST(NULL AS {typ})" for typ in types.split(",")]
    yield name + "(" + ", ".join(args) + ")"
    args[-1] = "VARIADIC " + args[-1]
    yield name + "(" + ", ".join(args) + ")"


def contexts(group, expr, result, bodies):
    if group != "visible":
        yield group, "select", f"SELECT {expr} AS v", result
    if bodies:
        for kind, sql in programs(TYPES[result], expr):
            if kind != "select":
                yield group, kind, sql, result


def ambiguity_batches():
    # The expanded checker erases the difference between int2 and int4.
    # PostgreSQL instead has two equally good stock conversions for int2.
    # Keep its 42725 diagnostic even outside a direct projection.
    signatures = [("to_hex", "smallint", "42725")]
    fresh, explicit, hidden, visible = [], [], [], []
    for call in calls("to_hex", "smallint"):
        for template, winner in (
            ("SELECT {} IS NULL AS v", 16),
            ("SELECT length({}) AS v", "42883"),  # No length(boolean).
            ("SELECT CAST({} AS varchar) AS v", 1043),
            ("SELECT 1 AS v WHERE {} IS NULL", 23),
            ("SELECT 1 AS v ORDER BY {}", 23),
        ):
            sql = template.format(call)
            fresh.append(("fresh", "select", sql, "42725"))
            explicit.append(("explicit", "select", sql, "42725"))
            hidden.append(("hidden", "select", sql, "42725"))
            visible.append(("nested", "select", sql, winner))
            visible.append(("qualified", "select", template.format("pg_catalog." + call), "42725"))
    yield None, [], fresh
    yield [], [], explicit
    yield ["public"], definitions("alt", signatures), hidden
    yield ["public", "pg_catalog"], definitions("public", signatures), visible


def schema_for(search, ddls):
    """Use None for fresh bootstrap, [] for explicit empty tables, a path for a registry."""
    if search is None:
        return None
    if not search:
        return dict(tables=[])
    return dict(tables=[], routineRegistry=dict(searchPath=search, definitions=ddls))


def batches():
    for signatures in (CASTS, EXACT):
        fresh, visible, hidden, implicit = [], [], [], []
        for name, types, stock in signatures:
            public = 23 if stock == 16 else 16
            for call in calls(name, types):
                # NOT or abs distinguishes the selected overload even in a
                # procedure discarding the result. Execute only these pure bodies.
                nested = f"pg_catalog.abs({call})" if public == 23 else f"NOT ({call})"
                quoted = f'"{name}"' + call[len(name):]
                visible.extend([
                    ("visible", "select", f"SELECT {call} AS v", public),
                    ("quoted", "select", f"SELECT {quoted} AS v", public),
                    ("nested", "select", f"SELECT {nested} AS v", public),
                ])
                # Exact public matches can beat an implicit stock conversion
                # even when pg_catalog is implicitly first on the search path.
                winner = stock if signatures is EXACT else public
                implicit.append(("implicit", "select", f"SELECT {call} AS v", winner))
                bodies = name in BODY_NAMES
                fresh.extend(contexts("fresh", call, stock, bodies))
                hidden.extend(contexts("hidden", call, stock, bodies))
                visible.extend(contexts("qualified", "pg_catalog." + call, stock, bodies))
                visible.extend(contexts("visible", nested, public, bodies))
                if "VARIADIC" in call:
                    visible.append(("literal", "select", f"SELECT $${call}$$::text AS v", 25))
                elif name not in {"age", "date_part", "date_trunc", "isfinite"}:
                    # Only ordinary calls with supported supplied input types
                    # have a positive proof for explicit public qualification.
                    implicit.append(("registered", "select", f"SELECT public.{call} AS v", public))
        yield None, [], fresh
        yield ["public", "pg_catalog"], definitions("public", signatures), visible
        yield ["public"], definitions("alt", signatures), hidden
        yield ["public"], definitions("public", signatures), implicit

    # Kind checks run after overload selection, including WINDOW without OVER.
    for group, ddl in (
        ("procedure", "CREATE PROCEDURE {}.quote_ident(varchar) LANGUAGE SQL AS $$SELECT 1$$"),
        ("window", "CREATE FUNCTION {}.quote_ident(varchar) RETURNS boolean LANGUAGE SQL AS $$SELECT true$$ WINDOW"),
    ):
        visible, hidden = [], []
        for call in calls("quote_ident", "varchar"):
            visible.append((group, "select", f"SELECT {call} AS v", "42809"))
            visible.append(("qualified", "select", f"SELECT pg_catalog.{call} AS v", 25))
            hidden.append(("hidden", "select", f"SELECT {call} AS v", 25))
        yield ["public"], [ddl.format("public")], visible
        yield ["public"], [ddl.format("alt")], hidden

    yield from ambiguity_batches()


def native_batch(db, search, definitions_sql, entries, rows):
    observations = []
    with db.transaction(force_rollback=True):
        if search:
            db.execute("CREATE SCHEMA alt")
            db.execute("SET LOCAL search_path = " + ", ".join(search))
        # Confirm the wrapper would actually fail without the public overload.
        for (group, kind, sql, result), row in zip(entries, rows, strict=True):
            if group == "visible" and kind != "select":
                state = "42883" if result == 23 else "42804"
                expected = ("00000", state) if kind.startswith("plpgsql") else (state, None)
                for text in (sql, row["canonical"]):
                    obs = native_body(db, kind, text)
                    require(obs == expected, (text, obs, expected))
                    observations.append(obs)
        for definition in definitions_sql:
            db.execute(definition)
        routines = overloads.visible_routines(db)
        for (_, kind, sql, result), row in zip(entries, rows, strict=True):
            for text in (sql, row["canonical"]):
                if kind == "select":
                    # Parse and describe without executing the stock call.
                    with db.transaction(force_rollback=True):
                        obs = describe(db, text)
                    expected = (result, []) if isinstance(result, str) else ("00000", [("v", result)])
                else:
                    obs = native_body(db, kind, text)
                    expected = ("00000", None if kind == "do" else "00000")
                require(obs == expected, (kind, text, obs, expected))
                observations.append(obs)
    return observations, routines


def typed_report(kind, group, row, contract):
    # Only the fresh profile also proves PL/pgSQL registration here.
    if group == "fresh" and kind.startswith("plpgsql"):
        body = contract.copy()
        creation = body.pop("creationAssurance")
        require(row["static"] == dict(creation, bodyAssurance=body), (row["source"], row["static"], contract))
    else:
        supplied_report(kind, group, row, contract)


def verify(report, group, kind, result, checked, sql):
    if group == "fresh" and kind.startswith("plpgsql"):
        creation = report["creationAssurance"]
        require(creation["stage"] == "plpgsql-creation" and report["stage"] == "plpgsql-body"
                and creation["status"] == ("checked" if checked else "valid")
                and creation["evidence"] == ("checker-acceptance" if checked else "declarative-derivation"),
                (sql, report))
    if group == "registered" or kind != "select":
        overloads.verify(report, group, kind, result, checked, sql)
        return
    require(report["assurance"] == ("executable" if checked else "declarative"), (sql, report))
    if isinstance(result, str):
        require(report["status"] == ("rejected" if checked else "invalid")
                and report["diagnostic"]["code"] == "postgresql." + result
                and report["evidence"] == "none" and "outputColumns" not in report, (sql, report))
        return
    target = TYPES[result]
    if checked and report["profile"] == "sqlean-expanded-v0" and result in (701, 1700):
        target = "real"
    require(report["status"] == ("checked" if checked else "valid")
            and report["evidence"] == ("checker-acceptance" if checked else "declarative-derivation")
            and report["typePrecision"] == ("family" if checked else "exact")
            and [(c["name"], c["type"]) for c in report["outputColumns"]] == [("v", target)]
            and report["catalogUnchanged"], (sql, target, report))
    if not checked:
        require(report["outputCollations"] == ["default" if result == 25 else None], (sql, report))


SOURCES = "f7dbc9771dc9d933bde89f6d303bed4de64c632970678de3e94f4510cb8c1d33"
SYNTAX = "7c850b1735f14dcd830bfc13dfbfb15213f2c8eb03840e9cf3682d1e4ff05c39"
NATIVE = "41f73252e65c22038bdda1a9f6e6699f2b0d0f633e048a40daac3a4e7a81b051"
PRESERVED = "68cf7dc414b69bf42c57b613288c8a9b32f80b166134a3170253326d2422e8d3"


def check(binary, bins, path):
    before = digest(binary)
    samples = list(batches())
    require(fingerprint(samples) == SOURCES, "catalog overload controls changed")
    groups, syntax, native, batches_to_replay = Counter(), [], [], []
    replay = overloads.Replay()
    for search, ddls, entries in samples:
        schema = schema_for(search, ddls)
        rows = typed(binary, path, [sql for _, _, sql, _ in entries], schema)
        rendered = typed(binary, path, [r["canonical"] for r in rows], schema)
        batches_to_replay.append((search, ddls, entries, rows, rendered))
        syntax.extend((row["ast"], row["canonical"]) for row in rows)
    # Check the pinned rendering before compiling or running any routine.
    require(fingerprint(syntax) == SYNTAX, "catalog overload AST or rendering changed")
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "unexpected PostgreSQL settings")
        for search, ddls, entries, rows, rendered in batches_to_replay:
            observations, routines = native_batch(db, search, ddls, entries, rows)
            native.extend(observations)
            schema = schema_for(search, ddls)
            if schema is not None:
                path.write_text(json.dumps(schema))
            for entry, a, b in zip(entries, rows, rendered, strict=True):
                groups[entry[0]] += 1
                replay.check(binary, path if schema is not None else None, entry, a, b, routines, verify, typed_report)
    require(fingerprint(native) == NATIVE, "native catalog overload observations changed")
    require(fingerprint(replay.registered) == PRESERVED, "registered application reports changed")
    history = replay.summary(
        syntax=SYNTAX, reports="09ed3f8df84cb4393271aa574d80ff718893b8b8d1780d05e396db1048b382be",
        guards="3c4363ae941beb97371ad40e7ec0a5f5e6906ae8628cf41244cd3d1bc1b17872",
        bindings="0f541bf10db9d5310905f43ec9ab585440dd9df41b38c47fd8d667728ef54163",
        decisions={"00000": 170, "42809": 4, "42883": 2}, sources=SOURCES, native=NATIVE,
        publication="2026-12-28-catalog-coercions/catalog-cast-overloads.json",
        sha="5776539103259b413a10c5794dc06dc5d70ffce2ad7f65d7e1097e36b86d8a39")
    require(digest(binary) == before, "parser changed during catalog overload checks")
    return dict(contexts=sum(groups.values()), names=len(CASTS), exactDuplicates=len(EXACT), groups=groups,
                nestedAmbiguityContexts=sum(len(entries) for _, _, entries in ambiguity_batches()),
                nativeChecks=len(native), sourcesSha256=SOURCES, nativeSha256=NATIVE,
                registeredSha256=PRESERVED, binarySha256=before,
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), driverSha256=digest(Path(__file__)),
                overloadHelperSha256=digest(Path(overloads.__file__)), **history)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = check(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["contexts"], "catalog overload contexts,", report["resolved"], "prior deferrals resolved")
