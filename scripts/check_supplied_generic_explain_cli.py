#!/usr/bin/env python3
"""Compare supplied EXPLAIN GENERIC_PLAN inference with PostgreSQL 16.15."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from psycopg import pq

from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_identity_explain_cli import context
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA

SOURCE = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/explain.sql"
PROFILE = "sqlean-pg16-explain-v0.1"
UPSTREAM = "08a100a841c9fce5d101e0cacb97026f5717ec6522e98f1cce4441f209892ee6"
SYNTAX = "a2442415607b9eae8d77da526ffedf0087ee9f8abaaea600805cd6a147bb6237"
NATIVE = "9d9c978944b760ebb6a34a49d325b32dd694fde03a66621afb52865354aa95e8"
BEFORE = "e2389211a30351885c31e4c6d44e7a3ec832d1ef456862936a2f98c44c52a9e6"
HELD = "3ece04fe3de43cbd969cd619da8fb0df016a73dc48720bbd531cf22dee9e91c2"
TYPES = {"int": ([23], [b"42"]), "int?": ([23], [None]), "bigint": ([20], [b"42"]),
         "text": ([25], [b"42"]), "int,int": ([23, 23], [b"1", b"2"])}


def cases():
    lines = SOURCE.read_text().splitlines()
    callers = [lines[i-1] for i in (93, 95)]
    require(fingerprint(callers) == UPSTREAM, "changed explain_filter calls")
    q, conflict = [c.split("'")[1] for c in callers]
    # Only this first group changes from parameter_binding to an inferred int4.
    for label, text, typ in (
        ("upstream", q, "text"),
        ("xml", q.replace("generic_plan", "generic_plan, format xml"), "xml"),
        ("yaml", q.replace("generic_plan", "generic_plan true, format yaml"), "text"),
        ("json", q.replace("generic_plan", "verbose, generic_plan, costs off, format json"), "json"),
        ("alias", q.replace("unique1", "unique2 AS other").replace("thousand", "twenty"), "text"),
        ("name", q.replace("unique1", "stringu1").replace("tenk1", "onek"), "text"),
        ("int4", q.replace("tenk1", "int4_tbl").replace("thousand", "f1").replace("unique1", "f1"), "text"),
    ):
        yield label, text, None, typ
    plain = q.replace("(generic_plan) ", "")
    for label, text in (
        ("conflict", conflict),
        ("plain", plain),
        ("off", q.replace("generic_plan", "generic_plan, generic_plan false")),
        ("timing", q.replace("generic_plan", "timing, generic_plan")),
        ("bigint", q.replace("tenk1", "int8_tbl").replace("unique1", "q1").replace("thousand", "q2")),
        ("missingTarget", q.replace("unique1", "missing_col")),
        ("missingKey", q.replace("thousand", "missing_col")),
        ("missingTable", q.replace("tenk1", "absent_table")),
        ("tableAlias", q.replace("tenk1", "tenk1 t")),
        ("qualification", q.replace("thousand", "tenk1.thousand")),
        ("multiple", q.replace("unique1", "unique1, unique2")),
        ("reversed", q.replace("thousand = $1", "$1 = thousand")),
        ("gap", q.replace("$1", "$2")),
        ("extra", q + " order by unique1"),
    ):
        yield label, text, None, None
    for params in TYPES:
        yield "explicit-" + params, q, params, None
    yield "explicit-conflict", conflict, "int", None
    yield "explicit-plain", plain, "int", None


def invoke(binary, schema, sql, mode, params):
    flags = ["--postgres-typed"] if mode == "typed" else ["--assurance", mode]
    if params is not None:
        flags.extend(["--param-types", params])
    p = subprocess.run([binary, "--schema", schema, *flags], input=sql, text=True,
                       capture_output=True, timeout=60)
    require(not p.stderr, (sql, mode, p.stderr[:200]))
    data = json.loads(p.stdout)
    if mode == "typed":
        require(p.returncode == 0 and len(data["statements"]) == 1, (mode, sql))
        return data["statements"][0]
    require(p.returncode == EXIT_CODES[data["status"]], (mode, sql, data))
    return data


def replay(binary, schema, tables, entries):
    sha = digest(binary)
    reports, forms, syntax = {}, {}, []
    for label, ctx in (("tables", tables), ("closed", context(tables))):
        schema.write_text(json.dumps(ctx))
        batch = {}
        for key, sql, params, _ in entries:
            a = invoke(binary, schema, sql, "typed", params)
            printed = a["canonical"]
            b = invoke(binary, schema, printed, "typed", params)
            require(all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("typed round trip", label, key))
            require(printed == forms.setdefault(sql, printed), ("context-dependent printing", key))
            syntax.append([label, key, sql, params, printed, a["ast"]])
            pair = [[invoke(binary, schema, text, tier, params) for tier in ("contract", "checked")]
                    for text in (sql, printed)]
            require(pair[0] == pair[1] and pair[0][0] == a["static"], ("direct checks", label, key, pair))
            batch[key] = pair[0]
        reports[label] = batch
    require(digest(binary) == sha, "parser changed during replay")
    return sha, forms, fingerprint(syntax), reports


def status(r):
    if r.status == pq.ExecStatus.FATAL_ERROR:
        return r.error_field(pq.DiagnosticField.SQLSTATE).decode()
    require(r.status in (pq.ExecStatus.TUPLES_OK, pq.ExecStatus.COMMAND_OK), r.status)
    return "00000"


def fields(result):
    return [[result.fname(i).decode(), result.ftype(i), result.fmod(i)] for i in range(result.nfields)]


def observe(db, sql, params):
    # Extended Parse may infer a parameter even in plain EXPLAIN. Only
    # simple-query execution here tests a command with no Bind message.
    oids, values = TYPES[params] if params else ([], [])
    pg = db.pgconn
    inventory, columns, executed = None, None, None
    with db.transaction(force_rollback=True):
        parsed = status(pg.prepare(b"", sql.encode(), oids))
        if parsed == "00000":
            d = pg.describe_prepared(b"")
            require(status(d) == "00000", ("describe", sql))
            inventory = [d.param_type(i) for i in range(d.nparams)]
            columns = fields(d)
            if params:
                result = pg.exec_prepared(b"", values)
                executed = status(result)
    if not params:
        with db.transaction(force_rollback=True):
            result = pg.exec_(sql.encode())
            executed = status(result)
    if executed == "00000":
        # A gap ($2 without $1) prevents extended Parse from fixing every
        # parameter type. The simple protocol can still describe a generic plan.
        if columns is None:
            require(parsed == "42P18" and not params and "$2" in sql, (sql, parsed))
        require(result.ntuples > 0 and fields(result) == (columns or [["QUERY PLAN", 25, -1]]),
                (sql, columns))
    return [parsed, inventory, columns, executed]


def native(bins, tables, entries, forms):
    records = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for table in tables["tables"]:
            columns = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({columns})")
        for key, sql, params, typ in entries:
            a, b = [observe(db, query, params) for query in (sql, forms[sql])]
            require(a == b, ("native spelling", key, a, b))
            if typ:
                oid = {"text": 25, "json": 114, "xml": 142}[typ]
                require(a == ["00000", [23], [["QUERY PLAN", oid, -1]], "00000"], (key, a))
            if params and key != "explicit-text":
                require(a[1] == TYPES[params][0], ("explicit types lost", key, a))
            records[key] = a
    require(records["conflict"][3] == "22023" and records["explicit-conflict"][3] == "22023"
            and records["plain"][3] == "42P02" and records["explicit-plain"][3] == "00000"
            and records["explicit-text"][0] == "42883", "unexpected option or binding outcome")
    require(fingerprint(records) == NATIVE, ("native outcomes", fingerprint(records)))
    return records


def old_pair():
    return [dict(assurance="declarative", status="invalid", profile=PROFILE, evidence="none",
                 diagnostic=dict(code="parameter_binding",
                                 message="Parameter must resolve to exactly one declared binding")),
            dict(assurance="executable", status="rejected", profile="sqlean-expanded-v0", evidence="none",
                 diagnostic=dict(code="expanded.rejected",
                                 message="EXPLAIN requires the independent EXPLAIN contract"))]


def verify(key, pair, typ, reference, observation):
    result, checked = pair
    collation = "default" if typ == "text" else None
    # Compare all fields with an independently checked plan using a declared
    # int4. The outer EXPLAIN column depends on the requested plan format.
    expected = dict(reference, outputColumns=[dict(name="QUERY PLAN", type=typ, nullable=False)],
                    outputCollations=[collation], inferredParameterOids=observation[1])
    require(result == expected and result["profile"] == PROFILE and result["catalogUnchanged"]
            and result["status"] == "valid" and result["evidence"] == "declarative-derivation" and
            result["typePrecision"] == "exact", ("inferred descriptor", key, pair))
    require(checked == dict(result, assurance="executable", status="checked", typePrecision="family",
                            evidence="checker-acceptance"), ("checked inference", key, checked))


def run(args, path):
    require(digest(INPUT) == INPUT_SHA, "changed table input")
    tables = json.loads(INPUT.read_bytes())["schema"]
    entries = list(cases())
    sha, forms, syntax, reports = replay(args.binary, path, tables, entries)
    require(syntax == SYNTAX, ("changed syntax or cases", syntax))
    records = native(args.local_bin, tables, entries, forms)
    held, before, counts = {}, {}, Counter()
    for label, batch in reports.items():
        held[label] = {}
        before[label] = batch.copy()
        require(batch["conflict"][0]["diagnostic"]["code"] == "explain_options", "lost option failure")
        for key, _, _, typ in entries:
            pair = batch[key]
            if not typ:
                # Keep prior boundary outcomes even where a larger PostgreSQL
                # inference domain is possible. These are preservation checks.
                require(all("inferredParameterOids" not in d for d in pair), ("scope", label, key, pair))
                held[label][key] = pair
                continue
            before[label][key] = old_pair()
            counts[pair[0]["status"]] += 1
            if args.baseline_only:
                require(pair == old_pair(), ("prior", label, key, pair))
            else:
                verify(key, pair, typ, batch["explicit-int"][0], records[key])
    require(fingerprint(held) == HELD and fingerprint(before) == BEFORE,
            ("changed prior outcomes", fingerprint(held), fingerprint(before)))
    prior_sha = None
    if args.prior_binary:
        prior_sha, _, previous_syntax, previous = replay(args.prior_binary, path, tables, entries)
        require(previous == before and previous_syntax == SYNTAX, "prior reports or ASTs changed")
    n = sum(map(len, reports.values()))
    require(n == 56 and sum(counts.values()) == 14, ("population", n, counts))
    return dict(postgresCommit=COMMIT, serverVersion=160015, postgresSha256=digest(args.local_bin / "postgres"),
                binarySha256=sha, driverSha256=digest(Path(__file__)), schemaSha256=INPUT_SHA,
                upstreamSha256=UPSTREAM, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                priorBinarySha256=prior_sha, baselineOnly=args.baseline_only, priorSha256=BEFORE,
                reportsSha256=fingerprint(reports), heldSha256=HELD, contexts=n, inferenceCases=counts,
                controls=n-sum(counts.values()), nativeChecks=2*len(records), typedChecks=2*n,
                directChecks=4*n, native=records, upstream=reports["tables"]["upstream"])


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    phase = cli.add_mutually_exclusive_group()
    phase.add_argument("--baseline-only", action="store_true")
    phase.add_argument("--prior-binary", type=Path)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as directory:
        report = run(args, Path(directory) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Supplied GENERIC_PLAN inference", dict(report["inferenceCases"]), "and", report["controls"], "controls")
