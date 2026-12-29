#!/usr/bin/env python3
"""Check fixed text and numeric calls with and without explicit VARIADIC."""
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

SOURCES = "c9c62c92af697ab7a6f5396ce4a994bcf812ea482e3543f302b2c33b9cb96819"
SYNTAX = "962a192b67587bb1bed6584fe84d7ac6c9498edc5ad001671dd9d7a87cd16209"


def expressions():
    for result, name, args in (
        ("text", "lower", "'ABC'::text"),
        ("text", "upper", "'abc'::text"),
        ("integer", "length", "'abc'::text"),
        ("integer", "octet_length", "'abc'::text"),
        ("integer", "bit_length", "'abc'::text"),
        ("integer", "ascii", "'abc'::text"),
        ("text", "chr", "65"),
        ("text", "md5", "'abc'::text"),
        ("text", "reverse", "'abc'::text"),
        ("text", "btrim", "' abc '::text"),
        ("text", "ltrim", "' abc '::text"),
        ("text", "rtrim", "' abc '::text"),
        ("text", "left", "'abc'::text,2"),
        ("text", "right", "'abc'::text,2"),
        ("text", "repeat", "'abc'::text,2"),
        ("text", "substr", "'abc'::text,1,2"),
        ("text", "replace", "'abc'::text,'a'::text,'b'::text"),
        ("integer", "strpos", "'abc'::text,'b'::text"),
        ("integer", "abs", "-3"),
        ("numeric", "ceil", "1.2::numeric"),
        ("numeric", "floor", "1.2::numeric"),
        ("numeric", "round", "1.2::numeric"),
        ("numeric", "sqrt", "4::numeric"),
        ("integer", "mod", "7,3"),
    ):
        prefix, comma, last = args.rpartition(",")
        for marker in ("", "VARIADIC "):
            yield result, f"pg_catalog.{name}({prefix}{comma}{marker}{last})"


def cases():
    for target, expr in expressions():
        for kind, sql in base.arrays.programs(target, expr):
            yield expr, target, kind, sql


def audit(binary, bins, path):
    before = digest(binary)
    items = list(cases())
    sources = [sql for _, _, _, sql in items]
    require(len(items) == len(set(sources)) == 384 and fingerprint(sources) == SOURCES, "fixed scalar cases")
    initial = typed(binary, path, sources, None)
    syntax = [(r["ast"], r["canonical"]) for r in initial]
    require(fingerprint(syntax) == SYNTAX, "fixed scalar syntax")
    rendered = [sql for _, sql in syntax]
    observations = []
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone()
                == ("on",), "unexpected PostgreSQL settings")
        targets = sorted({target for _, target, _, _ in items})
        oids = {t: db.execute("SELECT %s::regtype::oid", (t,)).fetchone()[0] for t in targets}
        names = sorted({expr.partition("(")[0].split(".")[1] for expr, *_ in items})
        declarations = db.execute("""
            SELECT proname, bool_or(provariadic <> 0) FROM pg_proc
            WHERE pronamespace='pg_catalog'::regnamespace AND prokind='f' AND proname=ANY(%s)
            GROUP BY proname""", (names,)).fetchall()
        require(len(names) == 24 and sorted(declarations) == [(n, False) for n in names], declarations)
        for (_, target, kind, sql), printed in zip(items, rendered, strict=True):
            obs = base.native(db, kind, sql, oids[target])
            require(base.native(db, kind, printed, oids[target]) == obs, sql)
            observations.append(obs)
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = initial if schema is None else typed(binary, path, sources, schema)
        alternate = typed(binary, path, rendered, schema)
        pending, stages, ids, markers = Counter(), Counter(), [], Counter()
        for item, a, b, obs, expected in zip(items, rows, alternate, observations, syntax, strict=True):
            expr, target, kind, sql = item
            require(a["source"] == sql and (a["ast"], a["canonical"]) == (b["ast"], b["canonical"]) == expected, sql)
            reason = base.decision(a, target, kind, mode, obs)
            require(reason == base.decision(b, target, kind, mode, obs), sql)
            stages[kind + "/" + (reason or "valid")] += 1
            form = "variadic" if "VARIADIC " in expr else "ordinary"
            markers[form + "/" + (reason or "valid")] += 1
            if reason:
                pending[expr.partition("(")[0]] += 1
                ids.append(sql)
        profiles[mode] = dict(valid=len(items) - len(ids), pending=len(ids), byFunction=pending, stages=stages,
                              forms=markers, pendingSha256=fingerprint(ids),
                              sourceReportsSha256=fingerprint([r["static"] for r in rows]),
                              canonicalReportsSha256=fingerprint([r["static"] for r in alternate]))
    require(before == digest(binary), "parser changed during replay")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), serverVersion=160015,
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (base, base.arrays, base.bodies)},
                postgresSha256=digest(bins / "postgres"), programs=len(items), syntaxSha256=SYNTAX,
                sourcesSha256=SOURCES, observationsSha256=fingerprint(observations),
                nativeTypeOids=oids, callsPerSpelling=sum(call is not None for _, call in observations),
                profiles=profiles)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as folder:
        report = audit(opts.binary.resolve(), opts.local_bin.resolve(), Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    for key, data in report["profiles"].items():
        print(key, data["valid"], "valid,", data["pending"], "open", data["forms"])
