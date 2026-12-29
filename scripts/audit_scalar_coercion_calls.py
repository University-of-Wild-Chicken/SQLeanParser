#!/usr/bin/env python3
"""Inventory argument coercions for PostgreSQL 16.15 fixed scalar calls.

Every expression is safe to run in the disposable cluster. Report unresolved
SQLean statements separately from PL/pgSQL bodies prepared at first use.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_array_json_bodies as base
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest


def expressions():
    # Last argument is separate so the marker always precedes that operand.
    for target, name, head, last in (
        ("double precision", "sin", "", "1"),
        ("double precision", "acos", "", "1::smallint"),
        ("double precision", "cos", "", "NULL"),
        ("double precision", "log10", "", "1"),
        ("double precision", "atan", "", "1::bigint"),
        ("double precision", "tanh", "", "0::real"),
        ("bool", "starts_with", "'abcd'::varchar", "'a'::varchar"),
        ("text", "encode", "'abc'::bytea", "'base64'::varchar"),
        ("bytea", "decode", "'YWJj'::varchar", "'base64'::varchar"),
        ("date", "to_date", "'2001'", "'YYYY'::text"),
        ("numeric", "to_number", "'42'", "'99'::varchar"),
        ("text", "to_char", "1", "'FM9'::varchar"),
    ):
        prefix = head + "," if head else ""
        for marker in ("", "VARIADIC "):
            yield target, f"pg_catalog.{name}({prefix}{marker}{last})"


def cases():
    for target, expr in expressions():
        for kind, sql in base.arrays.programs(target, expr):
            yield expr, target, kind, sql


SOURCES = "3aafe58cabdf0eae6094b8c6b0a0c56ed0495eb297325c770a2a91e2b617c9fb"
SYNTAX = "8d6a3627f6b3e5da9a51eb99ee62313cdcd10b7e438c03cb7c2ae3db2f351cac"


def oracle(bins, items, rendered):
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "unexpected PostgreSQL settings")
        names = sorted({expr.partition("(")[0].split(".")[1] for expr, *_ in items})
        declarations = db.execute("""
            SELECT proname, bool_or(provariadic <> 0) FROM pg_proc
            WHERE pronamespace='pg_catalog'::regnamespace AND prokind='f' AND proname=ANY(%s)
            GROUP BY proname""", (names,)).fetchall()
        require(len(names) == 12 and sorted(declarations) == [(name, False) for name in names], declarations)
        targets = sorted({target for _, target, _, _ in items})
        oids = {t: db.execute("SELECT %s::regtype::oid", (t,)).fetchone()[0] for t in targets}
        observations = []
        for (_, target, kind, sql), canonical in zip(items, rendered, strict=True):
            observed = base.native(db, kind, sql, oids[target])
            require(base.native(db, kind, canonical, oids[target]) == observed, (sql, canonical))
            observations.append(observed)
    return oids, observations


def audit(binary, bins, path):
    before = digest(binary)
    items = list(cases())
    sources = [item[-1] for item in items]
    require(len(set(sources)) == len(items) == 192 and fingerprint(sources) == SOURCES, "coercion inputs changed")
    initial = typed(binary, path, sources, None)
    syntax = [(r["ast"], r["canonical"]) for r in initial]
    rendered = [canonical for _, canonical in syntax]
    require(fingerprint(syntax) == SYNTAX and len(set(rendered)) == len(items), "coercion syntax changed")
    oids, observations = oracle(bins, items, rendered)
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = initial if schema is None else typed(binary, path, sources, schema)
        alternate = typed(binary, path, rendered, schema)
        pending, stages, forms, ids = Counter(), Counter(), Counter(), []
        for item, a, b, obs, expected in zip(items, rows, alternate, observations, syntax, strict=True):
            expr, target, kind, sql = item
            require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                    and (a["ast"], a["canonical"]) == (b["ast"], b["canonical"]) == expected, sql)
            reason = base.decision(a, target, kind, mode, obs)
            require(base.decision(b, target, kind, mode, obs) == reason, sql)
            form = "variadic" if "VARIADIC " in expr else "ordinary"
            stages[kind + "/" + (reason or "valid")] += 1
            forms[form + "/" + (reason or "valid")] += 1
            if reason:
                pending[expr.partition("(")[0]] += 1
                ids.append(dict(expression=expr, context=kind, reason=reason, sql=sql))
        profiles[mode] = dict(valid=len(items) - len(ids), pending=len(ids), byFunction=pending, stages=stages,
                              forms=forms, pendingSha256=fingerprint([entry["sql"] for entry in ids]), openCases=ids,
                              sourceReportsSha256=fingerprint([r["static"] for r in rows]),
                              canonicalReportsSha256=fingerprint([r["static"] for r in alternate]))
    require(before == digest(binary), "parser changed during replay")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), serverVersion=160015,
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (base, base.arrays, base.bodies)},
                postgresSha256=digest(bins / "postgres"), programs=len(items), syntaxSha256=SYNTAX,
                sourcesSha256=SOURCES, observationsSha256=fingerprint(observations), nativeTypeOids=oids,
                callsPerSpelling=sum(call is not None for _, call in observations), profiles=profiles)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as folder:
        report = audit(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    for key, data in report["profiles"].items():
        print(key, data["valid"], "valid,", data["pending"], "open", data["forms"])
