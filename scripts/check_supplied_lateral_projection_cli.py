#!/usr/bin/env python3
"""Compare supplied whole-row SQL function scans with PostgreSQL 16.15."""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_identity_explain_cli import context
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
import check_regression_explain_cli as explain
import check_regression_tables_cli as tables
from check_sql_polymorphic_families_cli import assurance
from check_sql_signature_obligations_cli import pinned

PROFILE = "sqlean-pg16-lateral-projection-v0.1"
PLAN = "sqlean-pg16-explain-v0.1"
SELECTS = [293, 294, 295]
PLANS = [405, 407, 409]
NAMES = ["extractq2", "extractq2_2", "extractq2_2_opt"]
INPUTS = "4ccb9634d3b4e1aa1863334225b8d45d7a97ae41e2a3fadc8620922be36f123d"
SYNTAX = "2ffeea2056216424a20690ebdc57ed5b89682e5bd6d14e591058b46300a9458b"
NATIVE = "e0a1cce4f6e193e8f6502df43415e37a496a4ac00f687389e1f0061950adacb9"
BEFORE = "05ac9a3d857c1d37ca90cc91a9724b112d3200c47bd96d5d9ac05504ed2bf286"
HELD = "a1a268c5dc19719217e17a20f6727ff071a05f34b1197acb67883f06255b73e1"
DATA = [(1, 91), (2, 91), (3, None), (None, None), (None, -4294967297)]


def inputs(report):
    require(digest(tables.INPUT) == tables.INPUT_SHA, "changed nine-table schema")
    schema = json.loads(tables.INPUT.read_bytes())["schema"]
    selects = tables.select(report, schema)
    plans = explain.select(report, schema)
    rows = [selects[i] for i in SELECTS] + [plans[i] for i in PLANS]
    keys, source = pinned()
    original = [source[keys.index(i)] for i in (355, 356, 357)]
    defs = [ddl.replace("function extractq2", "function public.extractq2") for ddl in original]
    forms = [[r["locations"][0][:2], r["sql"], r["canonical"]] for r in rows]
    require([f[0] for f in forms] == [["src/test/regress/sql/rangefuncs.sql", i]
                                     for i in (771, 780, 791, 768, 777, 788)], "rangefuncs.sql moved")
    pin = fingerprint([original, defs, forms])
    require(pin == INPUTS, ("changed regression definitions or calls", pin))
    return schema, original, defs, {r["sql"]: r["canonical"] for r in rows}


def projection(name, field="q2", alias="f", column="x", lateral=False):
    return dict(schema="public", table="int8_tbl", callee=name, helper=NAMES[0],
                field=field, alias=alias, column=column, typeOid=20,
                wrapper=name != NAMES[0], lateral=lateral)


def cases(schema, defs, sql):
    # A registry is a snapshot, independent of DDL execution order.
    helper, offset, plain = defs
    all_calls = [(q, projection(NAMES[i % 3]), "00000") for i, q in enumerate(sql)]
    for i, name in enumerate(NAMES):
        registry = [helper] if not i else [helper, defs[i]]
        yield name, context(schema, *registry), [all_calls[i], all_calls[i+3]]
    yield "complete", context(schema, *defs), all_calls
    yield "reversed", context(schema, *reversed(defs)), all_calls
    renamed = plain.replace("extractq2_2_opt", "other_wrapper")
    yield "renamed", context(schema, helper, renamed), [
        (sql[i].replace(NAMES[2], "other_wrapper"), projection("other_wrapper"), "00000")
        for i in (2, 5)]
    yield "field", context(schema, helper.replace("t.q2", "t.q1")), [
        (sql[i], projection(NAMES[0], field="q1"), "00000") for i in (0, 3)]
    yield "lateral", context(schema, helper, offset), [
        (sql[i].replace("select x", "select value_out").replace(", extract", ", lateral extract")
         .replace(" f(x)", " r(value_out)"),
         projection(NAMES[1], alias="r", column="value_out", lateral=True), "00000")
        for i in (1, 4)]

    # With no registry the absence of a visible function is not known.
    yield "tables", schema, [(q, None, None) for q in sql]
    yield "empty", context(schema), [(q, None, "42883") for q in sql]
    installed = context(schema, helper)
    q = sql[0]
    yield "shape", installed, [
        (q.replace(" f(x)", " f(y)"), None, "42703"),
        (q.replace(" f(x)", " int8_tbl(x)"), None, "42712"),
        (q.replace(" f(x)", " WITH ORDINALITY f(x)"), None, "00000"),
        (q.replace(";", " WHERE q1 > 0;"), None, "00000"),
        (q.replace(";", " ORDER BY x;"), None, "00000"),
        (sql[3].replace("verbose", "analyze, verbose"), None, "00000"),
        (sql[1], None, "42883")]
    for label, name, state in (("ambiguous", "x", "42702"), ("shadow", "int8_tbl", "42883")):
        extended = deepcopy(schema)
        row = next(t for t in extended["tables"] if t["name"] == "int8_tbl")
        row["columns"].append(dict(name=name, type="bigint", nullable=True))
        yield label, context(extended, helper), [(q, None, state)]
    twin = deepcopy(schema)
    row = next(t for t in twin["tables"] if t["name"] == "int8_tbl")
    twin["tables"].append(dict(row, name="lateral_twin"))
    yield "nominal", context(twin, helper.replace("int8_tbl", "lateral_twin")), [(q, None, "42883")]
    for label, registry in (
        ("unrelated", [helper, helper.replace("extractq2", "unrelated")]),
        ("computed", [helper.replace("t.q2", "t.q2 + 1")]),
        ("stable", [helper.replace("immutable", "stable")]),
    ):
        yield label, context(schema, *registry), [(q, None, "00000")]
    yield "limit", context(schema, helper, offset.replace("offset 0", "offset 1")), [
        (sql[1], None, "00000")]
    yield "extra", dict(installed, rawModeVariables=[]), [(q, None, None)]


def pg_observe(db, sql, proof, expected):
    with db.transaction(force_rollback=True):
        result = tables.describe(db, sql)
    require(result[0] == expected, (sql, expected, result))
    if expected != "00000":
        return result
    with db.transaction(force_rollback=True):
        cursor = db.execute(sql)
        require([[c.name, c.type_code] for c in cursor.description] ==
                [col[:2] for col in result[1]], (sql, result))
        rows = cursor.fetchall()
    if sql.lower().startswith("explain"):
        # No claims about plan text, chosen nodes, cost or timing.
        require(result[1] == [["QUERY PLAN", 25, -1]] and rows and
                all(isinstance(r[0], str) for r in rows), (sql, result))
    elif proof:
        # No ORDER BY. Compare multisets including duplicate and NULL rows.
        values = Counter(row[0 if proof["field"] == "q1" else 1] for row in DATA)
        require(result[1] == [[proof["column"], 20, -1]] and
                Counter(r[0] for r in rows) == values, (sql, result, rows))
        result.append(sorted(values.items(), key=lambda item: (item[0] is None, item[0])))
    return result


def postgres(bins, groups, canonical, original, printed):
    records = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        require(db.execute("SELECT current_schemas(true), current_setting('check_function_bodies')").fetchone()
                == (["pg_catalog", "public"], "on"), "expected stock lookup and body validation")
        complete = next(group for group in groups if group[0] == "complete")
        for label, schema, batch in groups + [
                (key, context(dict(tables=complete[1]["tables"]), *ddl), complete[2])
                for key, ddl in (("source", original), ("printed", printed))]:
            if all(state is None for _, _, state in batch):
                continue
            with db.transaction(force_rollback=True):
                for table in schema["tables"]:
                    fields = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
                    db.execute(f"CREATE TABLE public.{table['name']} ({fields})")
                for row in DATA:
                    db.execute("INSERT INTO public.int8_tbl(q1,q2) VALUES (%s,%s)", row)
                definitions = schema["routineRegistry"]["definitions"]
                # Install the helper before SQL bodies which rely on it.
                for ddl in reversed(definitions) if label == "reversed" else definitions:
                    db.execute(ddl)
                if any(proof for _, proof, _ in batch):
                    info = db.execute("""SELECT p.proname, l.lanname, p.provolatile, p.proretset,
                              p.prorettype, p.proargtypes[0] = 'public.int8_tbl'::regtype, p.pronargs
                        FROM pg_proc p JOIN pg_language l ON l.oid=p.prolang
                        WHERE p.pronamespace='public'::regnamespace ORDER BY 1""").fetchall()
                    names = sorted({NAMES[0]} | {w["callee"] for _, w, _ in batch})
                    require(info == [(n, "sql", "i", n != NAMES[0], 20, True, 1) for n in names],
                            (label, info))
                records[label] = []
                for sql, witness, state in batch:
                    pair = [pg_observe(db, text, witness, state) for text in (sql, canonical[sql])]
                    require(pair[0] == pair[1], ("native round trip", label, sql, pair))
                    records[label].append(pair[0])
    require(records["complete"] == records["reversed"] == records["source"] == records["printed"],
            "native registry or DDL rendering drift")
    pin = fingerprint(records)
    require(pin == NATIVE, ("native observations", pin))
    return records


def prior_pair(plan):
    reason = dict(code="whole_row_reference",
                  message="This whole-row reference requires a named or function result descriptor")
    rejected = dict(code="expanded.rejected", message="EXPLAIN requires the independent EXPLAIN contract")
    return [dict(status="unsupported", evidence="none", assurance="declarative",
                 profile=PLAN if plan else "sqlean-basic-select-v0.37", diagnostic=reason),
            dict(status="rejected", evidence="none", assurance="executable",
                 profile="sqlean-expanded-v0", diagnostic=rejected if plan else reason)]


def verify(sql, pair, witness, native):
    result, checked = pair
    plan = sql.startswith("explain")
    tables.verify(result, native[:2], sql)
    column = (dict(name="QUERY PLAN", type="text", nullable=False) if plan else
              dict(name=witness["column"], type="bigint", nullable=True))
    require(result["profile"] == (PLAN if plan else PROFILE) and
            result.get("explainedProfile") == (PROFILE if plan else None) and
            result["outputColumns"] == [column] and result["outputCollations"] == [("default" if plan else None)]
            and result["catalogUnchanged"] is True and result["externalConditions"] and
            result["lateralProjection"] == witness and "diagnostic" not in result, (sql, result))
    require(checked == dict(result, status="checked", assurance="executable", evidence="checker-acceptance",
                            typePrecision="family"), ("checked result", sql, checked))


def paired(binary, path, queries):
    docs = typed(binary, path, queries)
    printed = typed(binary, path, [doc["canonical"] for doc in docs])
    for q, a, b in zip(queries, docs, printed, strict=True):
        require(all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("round trip", q))
        yield a


def replay(binary, path, schema, defs, forms, groups):
    sha = digest(binary)
    path.write_text(json.dumps(schema))
    registry_docs = list(paired(binary, path, defs))
    syntax = [[d["ast"], d["canonical"]] for d in registry_docs]
    canonical = forms.copy()
    results = {}
    for label, ctx, batch in groups:
        path.write_text(json.dumps(ctx))
        queries = [q for q, _, _ in batch]
        pairs = []
        for sql, doc in zip(queries, paired(binary, path, queries), strict=True):
            require(canonical.setdefault(sql, doc["canonical"]) == doc["canonical"], ("printed", sql))
            syntax.append([label, fingerprint(ctx), sql, doc["ast"], doc["canonical"]])
            direct = [[assurance(binary, text, tier, path) for tier in ("contract", "checked")]
                      for text in (sql, doc["canonical"])]
            require(direct[0] == direct[1] and direct[0][0] == doc["static"], ("direct", sql, direct))
            pairs.append(direct[0])
        results[label] = pairs
    require(sha == digest(binary), "binary changed during replay")
    pin = fingerprint(syntax)
    require(pin == SYNTAX, ("changed syntax or context", pin))
    return sha, results, canonical, [d["canonical"] for d in registry_docs]


def run(args, path):
    schema, original, defs, forms = inputs(args.vendored_report)
    groups = list(cases(schema, defs, list(forms)))
    sha, results, canonical, printed = replay(args.binary, path, schema, defs, forms, groups)
    native = postgres(args.local_bin, groups, canonical, original, printed)
    before, retained, installed = {}, {}, {}
    for label, _, batch in groups:
        before[label] = []
        for i, (q, witness, _) in enumerate(batch):
            pair = results[label][i]
            if witness:
                old = prior_pair(q.startswith("explain"))
                if args.baseline_only:
                    require(pair == old, ("prior outcome", label, q, pair))
                else:
                    verify(q, pair, witness, native[label][i])
                installed.setdefault(label, []).append(pair)
            else:
                require(all("lateralProjection" not in d and d.get("profile") != PROFILE and
                            d.get("explainedProfile") != PROFILE for d in pair), ("outside scope", label, q))
                if label == "tables":
                    require(pair == prior_pair(q.startswith("explain")), ("table-only drift", q))
                if label == "empty":
                    tables.verify(pair[0], native[label][i], q)
                old = pair
                retained.setdefault(label, []).append(pair)
            before[label].append(old)
    total = sum(map(len, results.values()))
    counts = Counter(pair[0]["status"] for batch in installed.values() for pair in batch)
    require(total == 51 and sum(counts.values()) == 24, ("changed cohort", total, counts))
    require(fingerprint(retained) == HELD and fingerprint(before) == BEFORE,
            ("prior outcomes", fingerprint(retained), fingerprint(before)))
    prior_sha = None
    if args.prior_binary:
        prior_sha, replayed, _, _ = replay(args.prior_binary, path, schema, defs, forms, groups)
        require(replayed == before, "prior replay differs from the preserved inventory")
    return dict(postgresCommit=COMMIT, serverVersion=160015, binarySha256=sha,
                postgresSha256=digest(args.local_bin / "postgres"), driverSha256=digest(Path(__file__)),
                schemaSha256=tables.INPUT_SHA, selectIndices=SELECTS, explainIndices=PLANS,
                selectFormsSha256=tables.FORMS, explainFormsSha256=explain.FORMS,
                baselineOnly=args.baseline_only, priorBinarySha256=prior_sha,
                priorReportsSha256=BEFORE, retainedSha256=HELD, reportsSha256=fingerprint(results),
                inputsSha256=INPUTS, syntaxSha256=SYNTAX, nativeSha256=NATIVE, native=native,
                contexts=total, installed=counts, controls=total-sum(counts.values()),
                completeRegistryReports=installed["complete"], typedChecks=2*(total+len(defs)), directAssuranceChecks=4*total,
                nativeChecks=2*sum(map(len, native.values())))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--vendored-report", type=Path, required=True)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--baseline-only", action="store_true")
    mode.add_argument("--prior-binary", type=Path)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as directory:
        report = run(args, Path(directory) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Supplied SQL lateral projections", dict(report["installed"]), "and", report["controls"], "controls")
