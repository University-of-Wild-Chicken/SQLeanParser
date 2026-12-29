#!/usr/bin/env python3
"""Check jsonb_delete index widths against PostgreSQL 16.15 Parse and Describe.

The integer family used by the executable checker spans three widths.
The positional overload accepts smallint and integer but rejects bigint.
Test both input spellings with and without explicit catalog information.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct, observe

SOURCES = "17b54aa69e1fc3df05cdfb2c4f2920a326d2bc5db079d3735c98ef755c11a5f8"
SYNTAX = "9b73ae0c7b61f534f3f6082689dd901387a1ce55bb37e20699a3ab2c2935d492"
NATIVE = "a3e5f8c7ae3851ff5757ec7d6d2464e2923c34398933bfb7897063822faf6366"


def constants():
    # Include the signed int4 and int8 boundaries and both adjacent values.
    yield from ("0", "-1", "2147483647", "-2147483648", "2147483648", "-2147483649",
                "9223372036854775807", "-9223372036854775808", "9223372036854775808", "-9223372036854775809",
                "0::bigint", "0::pg_catalog.int8", "0::integer", "0::smallint", "0::pg_catalog.int4",
                "0::pg_catalog.int2", "NULL::bigint", "NULL::integer", "NULL::smallint",
                "VARIADIC 0::bigint", "VARIADIC 0::integer", "0::numeric")
    for typ in ("smallint", "integer", "bigint"):
        yield from (f"+1::{typ}", f"coalesce(NULL::{typ},0)", f"abs(1::{typ})", f"1::{typ}+1",
                    f"CASE WHEN true THEN 0::{typ} ELSE 1::{typ} END", f"VARIADIC coalesce(NULL::{typ},0)")


def references(key):
    yield key
    if key != "$1":
        yield f"w.{key}"
    yield from (f"+{key}", f"coalesce({key},0)", f"abs({key})", f"{key}+1", f"VARIADIC {key}",
                f"{key}::bigint", f"{key}::integer")


def queries(args, suffix=""):
    for index, arg in enumerate(args):
        prefix = "pg_catalog." if index % 3 == 1 else ""
        yield f"SELECT {prefix}jsonb_delete('[1,2]'::jsonb, {arg}) AS v{suffix}"


def batches():
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        yield mode, schema, None, [], list(queries(constants()))
        for typ, oid in (("smallint", 21), ("integer", 23), ("bigint", 20)):
            yield mode + "/" + typ, schema, typ, [oid], list(queries(references("$1")))
    columns = [dict(name=n, type=t, nullable=True) for n, t in (("s", "smallint"), ("i", "int32"), ("b", "bigint"))]
    table = dict(tables=[dict(name="w", columns=columns)])
    keys = (arg for col in ("s", "i", "b") for arg in references(col))
    yield "columns", table, None, [], list(queries(keys, " FROM w"))


def parameter_rows(binary, path, forms, schema, param):
    if param is None:
        return typed(binary, path, forms, schema)
    opts = []
    if schema is not None:
        path.write_text(json.dumps(schema))
        opts = ["--schema", path]
    sql = ";\n".join(x.removesuffix(";") for x in forms)
    run = subprocess.run([binary, "--postgres-typed", "--param-types", param, *opts],
                         text=True, capture_output=True, input=sql, timeout=60)
    require(run.returncode == 0 and not run.stderr, (run.stderr, run.stdout[:300]))
    view = json.loads(run.stdout)
    require(view["status"] == "typed" and view["staticValidity"] == "per-statement"
            and view["contextMode"] == "shared-snapshot" and len(view["statements"]) == len(forms), view.keys())
    return view["statements"]


def verify(sql, report, state, executable):
    require(report["assurance"] == ("executable" if executable else "declarative"), (sql, report))
    if state == "00000":
        require(report["status"] == ("checked" if executable else "valid")
                and report["evidence"] == ("checker-acceptance" if executable else "declarative-derivation")
                and report["typePrecision"] == ("family" if executable else "exact")
                and report["outputColumns"] == [dict(name="v", type="jsonb", nullable=True)]
                and report["catalogUnchanged"], (sql, report))
    else:
        require(state == "42883" and report["status"] == ("rejected" if executable else "invalid")
                and report["diagnostic"]["code"] == "postgresql.42883" and report["evidence"] == "none"
                and "outputColumns" not in report, (sql, state, report))


def check(binary: Path, bins: Path, path: Path) -> dict:
    start = digest(binary)
    samples = list(batches())
    require(fingerprint(samples) == SOURCES, "integer width controls changed")
    native, syntax, reports = [], [], []
    outcomes, groups = Counter(), Counter()
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        for label, schema, param, oids, forms in samples:
            rows = parameter_rows(binary, path, forms, schema, param)
            rendered = parameter_rows(binary, path, [a["canonical"] for a in rows], schema, param)
            with db.transaction(force_rollback=True):
                if label == "columns":
                    db.execute("CREATE TABLE w(s smallint, i integer, b bigint)")
                for source, a, b in zip(forms, rows, rendered, strict=True):
                    require(a["source"] == source and b["source"] == a["canonical"].removesuffix(";")
                            and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], (label, source))
                    syntax.append((a["ast"], a["canonical"]))
                    for sql, row in ((source, a), (a["canonical"], b)):
                        with db.transaction(force_rollback=True):
                            observed = observe(db, sql, oids)
                        require(observed in (("00000", oids, [("v", 3802)]), ("42883", [], [])),
                                (label, sql, observed))
                        native.append(observed)
                        checked = direct(binary, path if schema is not None else None, sql, "checked", param)
                        verify(sql, row["static"], observed[0], False)
                        verify(sql, checked, observed[0], True)
                        reports.append((row["static"], checked))
                    require(native[-1] == native[-2], (label, source, native[-2:]))
                    outcomes[observed[0]] += 1
                    groups[label + "/" + observed[0]] += 1
    require(outcomes == {"00000": 93, "42883": 62} and len(reports) == 310, outcomes)
    require(fingerprint(syntax) == SYNTAX and fingerprint(native) == NATIVE,
            "integer width syntax or PostgreSQL observations changed")
    require(start == digest(binary), "parser changed during width checks")
    return dict(helperSha256=digest(Path(__file__)), binarySha256=start, serverVersion=160015,
                postgresSha256=digest(bins / "postgres"), contexts=len(syntax), groups=groups, outcomes=outcomes,
                sourcesSha256=SOURCES, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                reportsSha256=fingerprint(reports), typedChecks=len(reports), executableChecks=len(reports))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        result = check(args.binary.resolve(), args.local_bin.resolve(), Path(directory) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "jsonb_delete width checks per spelling,", result["outcomes"])
