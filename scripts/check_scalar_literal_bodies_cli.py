#!/usr/bin/env python3
"""Check PostgreSQL 16.15 scalar input at definition and first use.

Every prior SQL and DO statement deferred literal input. PL/pgSQL routines
were valid at creation and deferred the same input in their body report.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
import check_range_literal_bodies_cli as bodies


def literals():
    for target, values in (
        ("real", ("3.4028235e38", "1.0_0")),
        ("float4", ("0x1.8p+1", "0x1p-150", "NaN(sensor_1)")),
        ("double precision", ("0x1p-1074", "1.7976931348623159e308")),
        ("float8", ("0x1p1024x", "NaN(x y)", "4.9406564584124654e-324")),
        ("date", ("J2451545.5", "2024-060", "4000229", "2024-367", "J2147483648")),
        ("timestamp", ("J109203528 UTC", "4000229T235959.9999999Z", "20240229 256199+00",
                       "2024-02-29 24:00:00.00000049999", "2024-02-29 24:00:00.00000050001",
                       "2024/02/30 12:00+16:00:00")),
        ("timestamptz", ("JD0.000001+01", "JULIAN 1.25+01", "2024-02-29 12:00:00+00:00:01")),
        ("timestamp with time zone", ("2024/02/29 12:00Z+", "2024-02-29 12:00:00-00:60:00", "4000229 2359-0130")),
    ):
        for literal in values:
            yield target, literal


def cases():
    for target, literal in literals():
        value = f"'{literal}'::{target}"
        function = f"CREATE FUNCTION f() RETURNS {target}"
        procedure = "CREATE PROCEDURE f()"
        yield "sql-string", f"{function} LANGUAGE SQL AS $$SELECT {value}$$"
        yield "sql-return", f"{function} LANGUAGE SQL RETURN {value}"
        yield "sql-procedure", f"{procedure} LANGUAGE SQL AS $$SELECT {value}$$"
        yield "sql-atomic-procedure", f"{procedure} LANGUAGE SQL BEGIN ATOMIC SELECT {value}; END"
        yield "plpgsql-function", f"{function} LANGUAGE plpgsql AS $$BEGIN RETURN {value}; END$$"
        yield "plpgsql-procedure", f"{procedure} LANGUAGE plpgsql AS $$BEGIN PERFORM {value}; END$$"
        yield "do", f"DO $$BEGIN PERFORM {value}; END$$"


def earlier(kind, current):
    # Preserve the complete PL/pgSQL creation report and DO compilation.
    deferred = dict(assurance="declarative", evidence="none", status="unsupported",
                    profile="sqlean-pg16-routine-body-v0.1",
                    diagnostic=dict(code="literal_input",
                                    message="This spelling requires additional PostgreSQL type input rules"))
    if kind.startswith("plpgsql"):
        return dict(current, bodyAssurance=dict(deferred, stage="plpgsql-body"))
    if kind == "do":
        return dict(deferred, profile="sqlean-pg16-plpgsql-block-v0.1", inlineCompilation=current["inlineCompilation"])
    return deferred


PRIOR = "8252f2ee80556a7c7453bde6d14423fe7169d97877165b15d8b2d95896fe6f1f"
SOURCES = "518c06c7d9b35069687ed888b1c5b4188e08b76002d7abaa532dbe3a02042917"
RENDERED = "262815e7df7b24ea31a5480fc5f01b7dd889ffd3fee1d8c9dce9a17ff3aa11a1"
NATIVE = "f4c6770b4bd74dd034d76f9ff64b0d2c193b0c3d4a5503734d343a41f10e07f4"
# Registration and inline compilation retain the body text, so the prior
# reports for the two equivalent spellings have distinct digests.
BEFORE = {
    "fresh": ("322fcf1435d564cf65f6f9cf1ead9bd364b19a8ffdab2d9cc813dea488e76867",
              "754b679d99c9db45c7154b7424a4a313dceddfcb97ee54b50b58acf97003461f"),
    "explicit": ("00476c931eaaf59940460d95932863e09e8a971483da72f00bc6eb3b03513867",
                 "9125ec3f8d78387db09a92f72cf442dc5beb869c1e7bc40afe8f3ff6ff8cd5ec"),
}


def replay(bins, items, rendered):
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body validation disabled")
        observations = [bodies.native(db, *item) for item in items]
        require(fingerprint(observations) == NATIVE, "native scalar body observations changed")
        alternate = [bodies.native(db, kind, sql) for (kind, _), sql in zip(items, rendered, strict=True)]
        require(observations == alternate, "native scalar body spelling mismatch")
        return observations


def run(args, path):
    binary, bins = args.binary.resolve(), args.local_bin.resolve()
    start = digest(binary)
    items = list(cases())
    sources = [sql for _, sql in items]
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items), "scalar body programs changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED, "rendered scalar body programs changed")
        if mode == "fresh":
            observations = replay(bins, items, rendered)
        alternate = typed(binary, path, rendered, schema)
        for batch, pin in zip((rows, alternate), BEFORE[mode], strict=True):
            prior = [earlier(kind, r["static"]) for (kind, _), r in zip(items, batch, strict=True)]
            require(fingerprint(prior) == pin, ("prior scalar body reports changed", mode, pin))
        states, transitions = Counter(), Counter()
        for (kind, sql), a, b, obs in zip(items, rows, alternate, observations, strict=True):
            require(a["source"] == sql and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
            bodies.check(kind, a, obs, mode)
            bodies.check(kind, b, obs, mode)
            if kind.startswith("plpgsql"):
                transitions["body/unsupported/" + a["static"]["bodyAssurance"]["status"]] += 1
                states[kind + "/" + obs[1]] += 1
            else:
                transitions["statement/unsupported/" + a["static"]["status"]] += 1
                states[kind + "/" + obs[0]] += 1
        require(transitions == {"statement/unsupported/valid": 70, "statement/unsupported/invalid": 65,
                                "body/unsupported/valid": 28, "body/unsupported/invalid": 26}, transitions)
        profiles[mode] = dict(priorReportsSha256=BEFORE[mode][0], priorRenderedSha256=BEFORE[mode][1],
                              reportsSha256=fingerprint([r["static"] for r in rows]),
                              renderedSha256=fingerprint([r["static"] for r in alternate]),
                              stages=states, transitions=transitions)
    require(digest(binary) == start, "parser changed during replay")
    return dict(binarySha256=start, driverSha256=digest(Path(__file__)), priorBinarySha256=PRIOR,
                helperSha256=digest(Path(bodies.__file__)), postgresSha256=digest(bins / "postgres"),
                serverVersion=160015, pairs=len(items), sourcesSha256=SOURCES, canonicalSha256=RENDERED,
                nativeSha256=NATIVE, profiles=profiles,
                callsPerSpelling=sum(call is not None for _, call in observations))


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["pairs"], "scalar routine and DO programs,", report["callsPerSpelling"], "calls per spelling")
