#!/usr/bin/env python3
"""Check installed EXPLAIN filters, separating the outer SELECT from its dynamic command."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import json

import psycopg

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_identity_explain_cli import context
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA, FORMS, select, describe
from check_sql_polymorphic_families_cli import assurance

SOURCE = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql"
PROFILE = "sqlean-pg16-installed-explain-filter-v0.1"
INDICES = [*range(75, 90), 272, 274, 276]
KINDS = ("text", "jsonb", "memoize")
NAMES = ("explain_filter", "explain_filter_to_json", "explain_memoize")
MEMO_PREFIX = "explain (analyze, costs off, summary off, timing off) "
INPUTS = "55fe25fb955cfce685851f49456e8a13206c2eaf8f7482c0dfd99114fe1b0e94"
ORIGINAL_COMMANDS = "a3485adf80491ff09243f59912707acfd958599ccc58d6118882eb31990ae8e9"
ORIGINAL_SYNTAX = "a7cdf15c22d10be8cd9096b23ffdbd38ef251bcd568c2f1ef26f2b3b61130285"
ORIGINAL_NATIVE = "4b192a61164393eea5b6315045b79d39072c352c963c2b9ddd4908998248adff"
ORIGINAL_BEFORE = "c0c2b4790d9984bb968d25f211eca7c8b6e437ed72d9f27719c8c1fb5583bf64"
ORIGINAL_HELD = "06e42575f5a971a2bb0b1bba5b26be9c46fd29e89804cfa600825ff3893a30ea"
COMMANDS = "204faa52f6982e0db0433a515c0c0ac6b1605f9d970aceba7bbbaafce7c48834"
SYNTAX = "f56b8ec2b926f2d196b943547d5f0622a1a8434c03e268761cb5a7ccd3db8f1d"
NATIVE = "ea1239f88eb3fa445c8a7af8a24d00860ba73b4489e56a780417ba5994089b12"
BEFORE = "ce32aaa024a52725ab7bc637c91ca602ad8c6192280ba11662f94133741ff095"
HELD = "5706f8784750d1d3ed6bd08e7f38bbbff3252b31e884193f40cf8a6738d7e112"


def original_digest(records):
    return fingerprint({k: v for k, v in records.items() if k != "arrayType"})


def routine(i):
    return 2 if i >= 272 else int(i in (85, 88))


def embedded(i, sql):
    # The first string in each pinned source is the complete text argument.
    # Do not normalize the whitespace, trailing semicolon or $1 placeholder.
    text = sql.split("'", 2)[1]
    return MEMO_PREFIX + text if i >= 272 else text


def inputs(report):
    require(digest(INPUT) == INPUT_SHA, "changed nine-table inventory")
    tables = json.loads(INPUT.read_bytes())["schema"]
    rows = select(report, tables)
    forms = [[r["locations"][0][:2], r["sql"], r["canonical"]] for r in (rows[i] for i in INDICES)]
    original = ["\n".join((SOURCE / (name + ".sql")).read_text().splitlines()[a-1:b])
                for name, a, b in (("explain", 13, 34), ("explain", 37, 52), ("memoize", 7, 31))]
    qualified = [s.replace("create function ", "create function public.") for s in original]
    return tables, original, qualified, forms


def installed(tables, qualified, printed):
    for suffix, defs in (("qualified", qualified), ("printed", printed)):
        yield suffix, context(tables, *defs), INDICES
        for k, name in enumerate(KINDS):
            yield name + "-" + suffix, context(tables, defs[k]), [i for i in INDICES if routine(i) == k]


def controls(tables, defs, sql):
    # Keep the unknown catalog separate from an explicitly empty inventory.
    yield "tables", tables, [(q, None) for q in sql.values()]
    yield "empty", context(tables), [(q, "42883") for q in sql.values()]
    helper, _, _ = defs
    stub = helper.split("$$", 1)[0] + "$$begin return next 'stub'; end;$$;"
    q = sql[75]
    yield "stub", context(tables, stub), [(q, "00000")]
    yield "wrong-inputs", context(tables, helper.replace("(text)", "(text, bool)")), [(q, "42883")]
    yield "missing", context(tables, defs[2]), [(q, "42883")]
    yield "boundary", context(tables, *defs), [
        (q.replace("select * from int8_tbl i8", "select from"), "42601"),
        (q.replace("int8_tbl", "missing_table"), "42P01"),
        (q.replace("select * from int8_tbl i8", "select $1"), "42P02"),
        (q.replace("');", "' || '');"), "00000"),
        (q.replace("');", "', true);"), "42883"),
        (sql[272].replace(", false);", ");"), "42883"),
    ]
    # PostgreSQL resolves a single unknown literal as a conversion to
    # the table's implicit array type before coercing an argument to text.
    yield "arrayType", context(tables, helper.replace("explain_filter", "_int8_tbl")), [
        (q.replace("explain_filter", "_int8_tbl"), "22P02")]


def observe(db, sql, i=None, inner=False):
    # Parse/Describe can succeed before a PL/pgSQL command fails on first use.
    with db.transaction(force_rollback=True):
        result = describe(db, sql)
    if result[0] != "00000":
        return [result, None]
    try:
        with db.transaction(force_rollback=True):
            if i in (84, 85):
                db.execute("SET LOCAL plan_cache_mode=force_generic_plan")
            if i == 83:
                db.execute("SET LOCAL track_io_timing=on")
            if i == 89:
                db.execute("SET LOCAL compute_query_id=on")
            cursor = db.execute(sql)
            require([[c.name, c.type_code] for c in cursor.description] ==
                    [f[:2] for f in result[1]], ("execution descriptor", i, sql))
            values = cursor.fetchall()
            if i is not None:
                require(values, ("expected plan data", i))
                if not inner and i == 84:
                    require(values == [(True,)], ("settings match", values))
                elif not inner and i == 85:
                    require(values == [("force_generic_plan",)], ("JSON setting", values))
                elif not inner and i == 88:
                    require(len(values) == 1 and isinstance(json.loads(values[0][0]), list), "JSON array")
                elif not inner:
                    require(all(isinstance(v, str) for v, in values), ("text rows", i))
            # Plan nodes, timing, plan text and row counts are deliberately excluded.
            return [result, "00000"]
    except psycopg.Error as exc:
        if i == 87 and not inner:
            require("FOR over EXECUTE" in (exc.diag.context or ""), ("failure stage", exc))
        return [result, exc.sqlstate]


def describe_site(i, inner):
    if inner:
        oid = 142 if i == 79 else 114 if i in (82, 83, 85, 88) else 25
        field = ["QUERY PLAN", oid, -1]
    else:
        field = {84: ["OK", 16, -1], 85: ["?column?", 3802, -1],
                 88: ["jsonb_pretty", 25, -1]}.get(i, [NAMES[routine(i)], 25, -1])
    return [["00000", [field]], "22023" if i == 87 else "00000"]


def native(bins, tables, original, groups, boundaries, sql, rendered, commands):
    records = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        db.execute("SET jit=off")
        require(db.execute("SELECT current_schemas(true), current_setting('check_function_bodies')").fetchone()
                == (["pg_catalog", "public"], "on"), "expected stock validator and public path")
        for table in tables["tables"]:
            attrs = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({attrs})")
        db.execute("INSERT INTO int8_tbl(q1,q2) VALUES (1,2),(3,NULL)")
        db.execute("INSERT INTO tenk1(unique1,thousand,twenty,tenthous) VALUES (1,1,1,1),(2,2,2,2)")
        records["embedded"] = [observe(db, commands[i], i, True) for i in INDICES]
        require(records["embedded"] == [describe_site(i, True) for i in INDICES], records["embedded"])
        for label, ctx, indices in [("upstream", context(tables, *original), INDICES), *groups]:
            with db.transaction(force_rollback=True):
                for ddl in ctx["routineRegistry"]["definitions"]:
                    db.execute(ddl)
                inventory = db.execute("""SELECT proname, lanname, proargtypes::oid[], prorettype, proretset
                    FROM pg_proc JOIN pg_language ON prolang = pg_language.oid
                    WHERE pronamespace='public'::regnamespace ORDER BY 1""").fetchall()
                expected = [(NAMES[k], "plpgsql", [25, 16] if k == 2 else [25],
                             3802 if k == 1 else 25, k != 1) for k in sorted({routine(i) for i in indices})]
                require(inventory == expected, ("installed signatures", label, inventory))
                records[label] = []
                for i in indices:
                    pair = [observe(db, q, i) for q in (sql[i], rendered[sql[i]])]
                    require(pair[0] == pair[1] == describe_site(i, False), (label, i, pair))
                    records[label].append(pair[0])
        for label, ctx, batch in boundaries:
            if label == "tables":
                continue
            with db.transaction(force_rollback=True):
                for ddl in ctx["routineRegistry"]["definitions"]:
                    db.execute(ddl)
                if label == "arrayType":
                    hit = db.execute("""SELECT typarray = '_int8_tbl'::regtype,
                        pg_function_is_visible('public._int8_tbl(text)'::regprocedure)
                        FROM pg_type WHERE oid = 'public.int8_tbl'::regtype""").fetchone()
                    require(hit == (True, True), ("expected visible table array and helper", hit))
                records[label] = []
                for q, state in batch:
                    pair = [observe(db, text) for text in (q, rendered[q])]
                    require(pair[0] == pair[1] and (pair[0][1] or pair[0][0][0]) == state,
                            ("boundary", label, q, state, pair))
                    if label == "arrayType":
                        require(pair[0] == [["22P02", None], None], ("expected array input error at Parse", pair))
                    records[label].append(pair[0])
    require(original_digest(records) == ORIGINAL_NATIVE, "changed original PostgreSQL observations")
    require(fingerprint(records) == NATIVE, ("changed PG16.15 observations", fingerprint(records)))
    return records


def paired(binary, path, forms):
    docs = typed(binary, path, forms)
    printed = typed(binary, path, [d["canonical"] for d in docs])
    for text, a, b in zip(forms, docs, printed, strict=True):
        require(all(a[k] == b[k] for k in ("canonical", "ast", "static")), ("round trip", text))
    return docs


def replay(binary, path, tables, original, qualified, forms):
    sha = digest(binary)
    path.write_text(json.dumps(tables))
    ddl = paired(binary, path, qualified)
    printed = [d["canonical"] for d in ddl]
    require(fingerprint([original, qualified, printed, forms]) == INPUTS, "definitions or queries changed")
    syntax = [[d["ast"], d["canonical"]] for d in ddl]
    groups = list(installed(tables, qualified, printed))
    sql = {i: f[1] for i, f in zip(INDICES, forms, strict=True)}
    rendered = {f[1]: f[2] for f in forms}
    commands = {i: embedded(i, text) for i, text in sql.items()}
    boundaries = list(controls(tables, qualified, sql))
    batches = [(k, ctx, [sql[i] for i in ids]) for k, ctx, ids in groups]
    batches += [(k, ctx, [q for q, _ in cases]) for k, ctx, cases in boundaries]
    results = {}
    for label, ctx, batch in batches:
        path.write_text(json.dumps(ctx))
        results[label] = []
        docs = paired(binary, path, batch)
        for q, doc in zip(batch, docs, strict=True):
            require(rendered.setdefault(q, doc["canonical"]) == doc["canonical"], ("rendering", q))
            syntax.append([label, fingerprint(ctx), doc["ast"], doc["canonical"]])
            pair = [[assurance(binary, text, tier, path) for tier in ("contract", "checked")]
                    for text in (q, rendered[q])]
            require(pair[0] == pair[1] and pair[0][0] == doc["static"], ("direct checks", label, q, pair))
            results[label].append(pair[0])
    # Preserve all 45 original controls before adding the last array-cast control.
    label, _, [(collision, _)] = boundaries[-1]
    previous = {q: text for q, text in rendered.items() if q != collision}
    require(label == "arrayType" and fingerprint(syntax[:-1]) == ORIGINAL_SYNTAX and
            fingerprint([commands, boundaries[:-1], previous]) == ORIGINAL_COMMANDS, "original input drift")
    require(fingerprint([commands, boundaries, rendered]) == COMMANDS, "changed controls or EXECUTE text")
    require(digest(binary) == sha, "parser changed during replay")
    return sha, results, groups, boundaries, sql, rendered, commands, fingerprint(syntax)


def verify(i, pair, command, observed):
    result, checked = pair
    desc, state = observed
    [field] = desc[1]
    name, oid, _ = field
    expected = dict(name=name, type={25: "text", 16: "bool", 3802: "jsonb"}[oid], nullable=i != 84)
    key = routine(i)
    witness = dict(schema="public", callee=NAMES[key], kind=KINDS[key], embedded=command)
    if state != "00000":
        require(i == 87 and state == "22023", (i, state))
        witness["executionSqlstate"] = state
    require(desc[0] == "00000" and result["status"] == "valid" and
            result["evidence"] == "declarative-derivation" and result["typePrecision"] == "exact" and
            result["profile"] == PROFILE and result["outputColumns"] == [expected] and
            result["catalogUnchanged"] is True and result["externalConditions"] and
            result["outputCollations"] == [("default" if oid == 25 else None)] and
            result["explainFilter"] == witness and "diagnostic" not in result, ("projection", i, result))
    require(checked == dict(result, status="checked", assurance="executable", typePrecision="family",
                            evidence="checker-acceptance"), ("checked", i, checked))


def run(args, path):
    data = inputs(args.vendored_report)
    tables, original, _, _ = data
    sha, results, groups, bounds, sql, rendered, commands, syntax = replay(args.binary, path, *data)
    records = native(args.local_bin, tables, original, groups, bounds, sql, rendered, commands)
    held = {k: results[k] for k, _, _ in bounds}
    for label, batch in held.items():
        for pair in batch:
            require(all("explainFilter" not in d and d["profile"] != PROFILE for d in pair),
                    ("outside scope", label, pair))
            if label in ("missing", "empty"):
                require([d["status"] for d in pair] == ["invalid", "rejected"] and
                        all(d["diagnostic"]["code"] == "postgresql.42883" for d in pair),
                        ("missing function", label, pair))
    # The pinned prior registry results are identical to the table-only deferrals.
    old = dict(zip(INDICES, held["tables"], strict=True))
    require(held["arrayType"] == [old[75]], "array cast acquired a filter decision")
    before = held.copy()
    counts = Counter()
    for label, _, indices in groups:
        before[label] = [old[i] for i in indices]
        for i, pair, observed in zip(indices, results[label], records[label], strict=True):
            require([d["status"] for d in old[i]] == ["unsupported", "rejected"], ("prior drift", i))
            if args.baseline_only:
                require(old[i] == pair, ("prior", label, i, pair))
            else:
                verify(i, pair, commands[i], observed)
            counts[pair[0]["status"]] += 1
    require(original_digest(before) == ORIGINAL_BEFORE and original_digest(held) == ORIGINAL_HELD,
            "changed original outcomes")
    require((syntax, fingerprint(before), fingerprint(held)) == (SYNTAX, BEFORE, HELD),
            ("changed syntax or baseline", syntax, fingerprint(before), fingerprint(held)))
    prior_sha = None
    if args.prior_binary:
        prior_sha, previous, *_, old_syntax = replay(args.prior_binary, path, *data)
        require(previous == before and old_syntax == syntax, "changed prior decisions or syntax")
    total = sum(map(len, results.values()))
    require(sum(counts.values()) == 72 and total == 118, ("population", counts, total))
    return dict(postgresCommit=COMMIT, serverVersion=160015, binarySha256=sha,
                driverSha256=digest(Path(__file__)), postgresSha256=digest(args.local_bin / "postgres"),
                priorBinarySha256=prior_sha, baselineOnly=args.baseline_only, priorSha256=BEFORE,
                formsSha256=FORMS, schemaSha256=INPUT_SHA, inputsSha256=INPUTS, commandsSha256=COMMANDS,
                syntaxSha256=syntax, nativeSha256=NATIVE, retainedSha256=HELD, reportsSha256=fingerprint(results),
                indices=INDICES, contexts=total, installed=counts, controls=total-sum(counts.values()),
                nativeCallerChecks=2*(sum(map(len, records.values()))-len(INDICES)),
                nativeEmbeddedChecks=len(INDICES), native=records["upstream"], embedded=records["embedded"],
                typedChecks=2*(total+len(original)), directAssuranceChecks=4*total,
                arrayTypeNative=records["arrayType"], arrayTypeReports=held["arrayType"],
                originalPriorSha256=ORIGINAL_BEFORE, originalRetainedSha256=ORIGINAL_HELD,
                qualifiedReports=results["qualified"])


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--vendored-report", type=Path, required=True)
    phase = cli.add_mutually_exclusive_group()
    phase.add_argument("--baseline-only", action="store_true")
    phase.add_argument("--prior-binary", type=Path)
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as directory:
        report = run(args, Path(directory) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("Installed EXPLAIN filters", dict(report["installed"]), "and", report["controls"], "controls")
