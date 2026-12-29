#!/usr/bin/env python3
"""Check NULL overload resolution in SQL and PL/pgSQL without invoking routines.

The temporary views expose PostgreSQL's selected OIDs and result descriptors.
A successful PL/pgSQL registration and its body judgment are separate checks.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_scalar_catalog_casts as casts
import check_array_dimensions_cli as arrays
import check_catalog_cast_bodies_cli as definitions
import check_range_literal_bodies_cli as bodies
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

# Each row fixes the function, arguments, selected OID, return type and collation.
# None for the OID means ambiguity. Its type only declares the test function.
CALLS = [
    # A conflict among the unknown slots leaves a unique common-type match.
    ("overlaps", ("NULL", "NULL", "NULL", "NULL::timestamp"), 2041, "bool", None),
    ("overlaps", ("NULL",) * 4, None, "bool", None),
    ("in_range", ("NULL",) * 5, None, "bool", None),
    ("in_range", ("NULL", "NULL::smallint", "NULL::real", "NULL", "NULL"), 4139, "bool", None),
    # xid and oid competitors can block a match or win it outright.
    ("age", ("NULL",), None, "interval", None),
    ("pg_get_viewdef", ("NULL", "NULL"), None, "text", None),
    ("pg_get_viewdef", ("NULL", "NULL::integer"), 3159, "text", "default"),
    ("has_table_privilege", ("NULL", "NULL::smallint", "NULL"), 1923, "bool", None),
    ("convert_from", ("NULL", "NULL"), 1714, "text", "C"),
    ("overlay", ("NULL",) * 3, 1405, "text", "default"),
    ("width_bucket", ("NULL", "NULL", "NULL::smallint", "NULL"), 320, "int4", None),
    ("to_char", ("NULL::date", "NULL"), 1770, "text", "default"),
]
SOURCES = "7a303b79c0baebbb6621247fee229a1e7042fc0e2205c9bbd080ce03cad163c3"
RENDERED = "c98bc940269ff262c764e95bcc24cb62de06f7cdb6d8548b58cddcbebc1ce8bb"
SYNTAX = "131cbad89c3dfa38d8b8cda82d0803f1ae2f8312c7d6d1a231fe721a7036b7b9"


def cases():
    expressions, programs = [], []
    for name, inputs, oid, result, coll in CALLS:
        obs = ("00000", oid, result, -1, coll) if oid else ("42725", None, None, None, None)
        for prefix in ("", "VARIADIC "):
            args = ", ".join((*inputs[:-1], prefix + inputs[-1]))
            expr = f"pg_catalog.{name}({args})"
            for kind, sql in arrays.programs(result, expr):
                if kind == "select":
                    expressions.append((sql, obs))
                elif kind != "do":
                    programs.append((kind, sql, obs[0]))
    return expressions, programs


def oracle(bins, expressions, programs, rendered):
    registrations, plpgsql = Counter(), Counter()
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone()
                == ("on",), "unexpected PostgreSQL settings")
        for (sql, obs), canonical in zip(expressions, rendered[:len(expressions)], strict=True):
            require(casts.observe(db, sql) == casts.observe(db, canonical) == obs, (sql, canonical, obs))
        for (kind, sql, state), canonical in zip(programs, rendered[len(expressions):], strict=True):
            expected = "00000" if kind.startswith("plpgsql") else state
            require(definitions.register(db, sql) == definitions.register(db, canonical) == expected,
                    (kind, sql, canonical, expected))
            registrations[expected] += 1
            if kind.startswith("plpgsql"):
                plpgsql[state] += 1
    require(registrations == {"00000": 112, "42725": 32} and plpgsql == {"00000": 32, "42725": 16},
            (registrations, plpgsql))
    return dict(registrations=registrations, plpgsqlExpressionStates=plpgsql,
                expressionStates=Counter(obs[0] for _, obs in expressions),
                observationsSha256=fingerprint(expressions))


def check(rows, expressions, programs, mode):
    for (sql, obs), row in zip(expressions, rows[:len(expressions)], strict=True):
        doc = row["static"]
        bodies.decision(doc, obs[0], sql)
        require(casts.classify(doc, obs)[0] == "matched", (mode, sql, obs, doc))
    decisions = Counter()
    for (kind, _, state), row in zip(programs, rows[len(expressions):], strict=True):
        registration = "00000" if kind.startswith("plpgsql") else state
        bodies.check(kind, row, (registration, state), mode)
        doc = row["static"]
        judgment = doc["bodyAssurance"] if kind.startswith("plpgsql") else doc
        decisions[judgment["status"]] += 1
    require(decisions == {"valid": 96, "invalid": 48}, (mode, decisions))
    return dict(decisions=decisions, reportsSha256=fingerprint([r["static"] for r in rows]))


def run(args, path):
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    start = digest(binary)
    expressions, programs = cases()
    sources = [q for q, _ in expressions] + [q for _, q, _ in programs]
    require(len(expressions) == 24 and len(programs) == 144 and len(set(sources)) == 168
            and fingerprint(sources) == SOURCES, "changed NULL call controls")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", {"tables": []})):
        texts = sources
        profiles[mode] = {}
        for spelling in ("source", "canonical"):
            rows = typed(binary, path, texts, schema)
            printed = [r["canonical"] for r in rows]
            require([r["source"] for r in rows] == [t.removesuffix(";") for t in texts]
                    and fingerprint(printed) == RENDERED and fingerprint([r["ast"] for r in rows]) == SYNTAX,
                    ("changed typed tree or SQL rendering", mode, spelling))
            if (mode, spelling) == ("fresh", "source"):
                native = oracle(bins, expressions, programs, printed)
            profiles[mode][spelling] = check(rows, expressions, programs, mode)
            texts = printed
    require(start == digest(binary), "parser changed during replay")
    return dict(binarySha256=start, driverSha256=digest(Path(__file__)), serverVersion=160015,
                postgresSha256=digest(bins / "postgres"), sourcesSha256=SOURCES, canonicalSha256=RENDERED,
                syntaxSha256=SYNTAX, expressions=len(expressions), programs=len(programs), callsPerSpelling=0,
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (casts, arrays, definitions, bodies)},
                nativePerSpelling=native, profiles=profiles)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        report = run(args, Path(folder) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["programs"], "NULL call definitions in both profiles", report["nativePerSpelling"])
