#!/usr/bin/env python3
"""Verify PostgreSQL 16.15 FROM-list namespaces and explicit JOIN precedence.

Replay the 168 audited inputs. Keep the additional mixed joins separate.
For a hidden routine, qualify the callee in a second native probe so the
stored view can independently establish which input its argument names.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_visible_system_join_lists as survey
import check_visible_system_applications_cli as matrix
import check_visible_system_joins_cli as joins
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE, ROOT
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_system_application_population import key

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-system-joins/system-join-lists.json"
BASE_SHA = "d8f7922b47b1a42e1ca7f7436e6e71cff5d710af9b7e578da908dfda20f72c22"
PRIOR = "02952f5096a34131f3d30a2822237280ab0661c75ae4796a37f0239b2bd3bf70"
SOURCES, NATIVE = survey.SOURCES, survey.NATIVE
STATES = {"00000": 30, "42883": 30, "42702": 84, "42703": 24}
REASONS = {"system_column": 132, "correlated_exists": 12}
MIXED_STATES = {"00000": 24, "42883": 24, "42702": 12, "42703": 24, "42P01": 12}
MIXED_SOURCES = "6b6c8043bd9076e3d412190317669fb3d06245d03f02d05ab4617a4fce274f82"
MIXED_NATIVE = "8a9c0f148a300d735677eabd5d8b5203922b24b80d7337e4cddbce0ee8045585"
MIXED_BEFORE = "541613ba5fe4cb4ec969b0c23a6eddd541b7109daf85ee1d023351090c8e8f6b"
SYNTAX = "4f21963c81f24fe925f4bd66c927d0f55a278ef41707232c90e5876a60c0b64d"
MIXED_SYNTAX = "b35ef5ec79a19f5324a4617e17e4894d2f8a64af7a90164c00ec3b5c76f73ef1"
BINDINGS = "3ca6756597ddc8962ee8c8db611341219af964f9560dcb29299a71e8f59c218b"
MIXED_BINDINGS = "29ac24207424d2af23d5f1fbbe399d36b42a3db8a399daec1e2b066ba5773ddf"
VIEWS = "aa7c9d6f4c6616cf06bf6e95af00b051850a117e2ff8c3ba9803cff7571fe3f3"
MIXED_VIEWS = "41d4044c44e5d6521904939b8a0e70c4a35460b91350d5322c042172b949e519"


def mixed_programs(attr):
    a, b, c, d, e = (f"public.measurements AS {name}" for name in "abcde")
    for label, source in (
        ("four", f"{a}, {b} CROSS JOIN {c}, {d}"),
        ("bothJoined", f"{a} CROSS JOIN {b}, {c} CROSS JOIN {d}"),
        ("five", f"{a} CROSS JOIN {b}, {c}, {d} CROSS JOIN {e}"),
        ("rightmost", f"{a} CROSS JOIN {b} CROSS JOIN {c}, {d}"),
        ("leftmost", f"{a}, {b} CROSS JOIN ({c} CROSS JOIN {d})"),
        ("explicit", f"{a} CROSS JOIN ({b} CROSS JOIN {c}) CROSS JOIN {d}"),
    ):
        yield label, f"SELECT sys_score({attr}) AS v FROM {source}"
    prefix = f"SELECT sys_score(a.{attr}) AS v FROM {a}, {b} JOIN {c} ON "
    yield "outside", prefix + f"sys_score(a.{attr})"
    yield "validOn", prefix + f"sys_score(b.{attr})"


def batches(table, programs=survey.programs):
    items = [(attr, label, sql) for attr in calls.TYPES for label, sql in programs(attr)]
    for schema in ("public", "pg_catalog"):
        reg = dict(searchPath=[schema], definitions=matrix.definitions("anyelement"))
        yield schema, dict(tables=[dict(table, exposeUnqualified=schema == "public")], routineRegistry=reg), items


def inventory(table, programs=survey.programs):
    for _, ctx, items in batches(table, programs):
        for _, _, sql in items:
            yield ctx, sql


def mixed_inventory(table):
    return inventory(table, mixed_programs)


# ',' is a FROM-list boundary, '*' an explicit CROSS JOIN, '+' a JOIN ON.
PAIR = "(src,ref)"
SHAPES = {
    "comma": PAIR, "cross": "(src*ref)", "derived": "(src,d)", "shadow": "(src,d)",
    "triple": "((src,ref),sample)", "crossLeft": "((src*ref),sample)",
    "crossRight": "(src,(ref*sample))", "crossBoth": "((src*ref)*sample)",
    "mixed": "(src,(ref+sample))", "qualified": PAIR, "where": PAIR, "order": PAIR,
    "on": "(src,(ref+sample))", "correlated": PAIR,
    "four": "((a,(b*c)),d)", "bothJoined": "((a*b),(c*d))", "five": "(((a*b),c),(d*e))",
    "rightmost": "(((a*b)*c),d)", "leftmost": "(a,(b*(c*d)))", "explicit": "((a*(b*c))*d)",
    "outside": "(a,(b+c))", "validOn": "(a,(b+c))",
}
ERRORS = {name: "42702" for name in ("comma", "shadow", "triple", "where", "order", "on", "correlated", "four")}
ERRORS.update(cross="42703", crossBoth="42703", bothJoined="42703", explicit="42703", outside="42P01")
# PostgreSQL checks ON before the target list.
ALIASES = {"derived": ["src"], "crossLeft": ["sample"], "crossRight": ["src"], "mixed": ["src"],
           "qualified": ["src"], "five": ["c"], "rightmost": ["d"], "leftmost": ["a"], "validOn": ["b", "a"]}
MULTIPLICITIES = {"derived": 2, "crossLeft": 8, "crossRight": 8, "mixed": 4, "qualified": 4,
                  "five": 32, "rightmost": 16, "leftmost": 16, "validOn": 8}


def shape(node):
    if node["constructor"] != "join":
        return node["alias"]
    kind = node["kind"], node["condition"]["constructor"]
    op = {("cross", "comma"): ",", ("cross", "none"): "*", ("inner", "on"): "+"}[kind]
    return "(" + shape(node["left"]) + op + shape(node["right"]) + ")"


def view(db, sql, attr, label, proc, relation, hidden):
    if hidden:
        sql, count = re.subn(r'("sys_score"|sys_score)\(', r'public.\1(', sql)
        require(count == len(ALIASES[label]), sql)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        columns = db.execute("""
            SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
             WHERE attrelid='pg_temp.observed'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        rows = db.execute("SELECT * FROM observed").fetchall()
    require(columns == [("v", 16, 0)] and rows == [(True,)] * MULTIPLICITIES[label], (sql, columns, rows))
    # Explicit JOINs occupy range-table entries. FROM lists do not.
    ranges = re.findall(r"{RANGETBLENTRY :alias (?:{ALIAS :aliasname (\w+) :colnames <>}|<>) "
                        r":eref {ALIAS[^{}]*} :rtekind (\d+)", tree)
    names = re.findall("[a-z]+", SHAPES[label])
    kinds = Counter(kind for _, kind in ranges)
    relids = [int(n) for n in re.findall(r":rtekind 0 :relid (\d+) :relkind r", tree)]
    require([a for a, _ in ranges if a] == names and kinds["1"] == int(label == "derived")
            and kinds["2"] == len(names) - 1 - sql.count(",")
            and relids == [relation] * (len(names) - kinds["1"]), (sql, ranges, relids))
    body = tree.rpartition(" :jointree ")[2].partition(" :limitOffset")[0]
    variables = [(int(v), int(n), int(t), extra) for v, n, t, extra in re.findall(
        r":varno (\d+) :varattno (-\d+) :vartype (\d+) [^{}]*?:varnullingrels \(b(.*?)\)", body)]
    functions = [int(n) for n in re.findall(r":funcid (\d+) :funcresulttype 16 :funcretset false", body)]
    expected = [(ranges.index((alias, "0")) + 1, calls.SYSTEM[attr], matrix.ATTR_TYPES[calls.TYPES[attr]], "")
                for alias in ALIASES[label]]
    require(variables == expected and functions == [proc] * len(expected), (sql, variables, expected, functions))
    return columns, ranges, variables, len(rows)


def trace(label, result, binding):
    state, columns = result
    if label in ERRORS:
        require(result == (ERRORS[label], []), (label, result))
        return dict(visibleRoutines=[])
    if "visibleMissing" in binding:
        require(result == ("42883", []), (label, result))
        return dict(visibleRoutines=[], visibleMissing=dict(binding["visibleMissing"], relationAlias=ALIASES[label][0]))
    require(state == "00000" and columns == [("v", 16)], (label, result))
    witness, = binding["visibleSystemCalls"]
    return dict(visibleRoutines=[], visibleSystemCalls=[dict(witness, relationAlias=a) for a in ALIASES[label]])


def predecessor(db, prior, catalog, ctx, records):
    rows = calls.replay(prior, catalog, ctx, [r[4] for r in records])
    for record, row in zip(records, rows, strict=True):
        _, _, _, label, sql, native = record
        printed = calls.observe(db, row["canonical"])
        result = survey.check(sql, native, printed, row["static"])
        if label in ("qualified", "on", "validOn", "outside"):
            require(result["status"] != "unsupported", ("expected retained decision", sql))
        else:
            reason = "correlated_exists" if label == "correlated" else "system_column"
            require(result["status"] == "unsupported" and result["code"] == reason, (sql, result))
        yield (*record, printed, fingerprint(row["static"]))


def check_set(db, binary, prior, tmp, table, apps, relation, base, mixed):
    programs = mixed_programs if mixed else survey.programs
    records, before, syntax, views, traces, checks = [], [], [], [], [], []
    forms = {}
    resolved, retained = Counter(), Counter()
    for schema, ctx, items in batches(table, programs):
        db.execute("SET LOCAL search_path TO " + schema)
        effective, = db.execute("SELECT current_schemas(true)").fetchone()
        require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
                and calls.table_snapshot(db) == ctx["tables"][0], (schema, effective))
        refs = {a: joins.inner_call(db, apps, "anyelement", [schema], a, None) for a in calls.TYPES}
        catalog = tmp / f"{programs.__name__}-{schema}.json"
        batch = [(key(ctx, sql), schema, attr, label, sql, calls.observe(db, sql)) for attr, label, sql in items]
        if prior:
            before.extend(predecessor(db, prior, catalog, ctx, batch))
        rows = calls.replay(binary, catalog, ctx, [r[4] for r in batch])
        for record, row in zip(batch, rows, strict=True):
            _, _, attr, label, sql, native = record
            canonical, doc = row["canonical"], row["static"]
            tree = row["ast"]["query"]["query"]["body"]["select"]["source"]
            require(shape(tree) == SHAPES[label] and canonical.count(",") == sql.count(",")
                    and canonical.count(" CROSS JOIN ") == sql.count(" CROSS JOIN "), ("join precedence", sql, canonical))
            require(calls.observe(db, canonical) == native, ("native round trip", sql, canonical, native))
            expected = trace(label, native, refs[attr])
            joins.verify(row, native, expected)
            if label in ALIASES:
                left, right = [view(db, q, attr, label, apps["sys_score"], relation, schema == "pg_catalog")
                               for q in (sql, canonical)]
                require(left == right, ("changed stored bindings", sql))
                views.append(left)
            target = retained if label in ("qualified", "on", "validOn", "outside") else resolved
            target[native[0]] += 1
            records.append(record)
            syntax.append((row["ast"], canonical))
            traces.append(expected)
            checks.append((catalog, row))
            forms.setdefault(label, Counter())[doc["status"]] += 1
    ids = {r[0] for r in records}
    size, states = len(ids), resolved + retained
    previous = MIXED_BEFORE if mixed else base["reportsSha256"]
    sources, native = fingerprint([r[:5] for r in records]), fingerprint([r[5] for r in records])
    require(size == len(records) == (96 if mixed else 168) and states == (MIXED_STATES if mixed else STATES)
            and sum(retained.values()) == 24 and (not prior or fingerprint(before) == previous),
            ("changed join-list outcomes", states, retained, fingerprint(before)))
    require((sources, native) == ((MIXED_SOURCES, MIXED_NATIVE) if mixed else (SOURCES, NATIVE)),
            ("changed join-list inputs", sources, native))
    hashes = fingerprint(syntax), fingerprint(traces), fingerprint(views)
    require(hashes == ((MIXED_SYNTAX, MIXED_BINDINGS, MIXED_VIEWS) if mixed else (SYNTAX, BINDINGS, VIEWS)),
            ("changed join-list syntax or witnesses", hashes))
    require(len(views) == states["00000"] + states["42883"], "missing stored views")
    report = dict(contexts=size, contextsSha256=fingerprint(sorted(ids)), distinctSources=len({r[4] for r in records}),
                  sourcesSha256=sources, nativeSha256=native, syntaxSha256=hashes[0], bindingsSha256=hashes[1],
                  viewsSha256=hashes[2], priorReportsSha256=previous, reportsSha256=fingerprint([r["static"] for _, r in checks]),
                  priorReasons={"system_column": 72} if mixed else REASONS, nativeStates=states, resolvedStates=resolved,
                  priorCanonicalStateDifferences=48 if mixed else base["canonicalStateDifferences"],
                  retainedStates=retained, deferred=0, typedChecks=2*size, nativeChecks=2*size, assuranceChecks=4*size,
                  viewChecks=2*states["00000"], qualifiedViewChecks=2*states["42883"], rowChecks=2*len(views),
                  innerCallChecks=2*len(calls.TYPES), canonicalStateDifferences=0, byForm=forms)
    return ids, report, checks


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(digest(BASE) == BASE_SHA and (not prior or digest(prior) == PRIOR), "unexpected join-list baseline")
    base = json.loads(BASE.read_bytes())
    require(base["serverVersion"] == 160015 and base["binarySha256"] == PRIOR
            and base["driverSha256"] == digest(Path(survey.__file__))
            and base["sourcesSha256"] == SOURCES and base["nativeSha256"] == NATIVE, "changed join-list survey")
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        db.execute("INSERT INTO public.measurements VALUES (1,true),(2,false)")
        table = calls.table_snapshot(db)
        relation, = db.execute("SELECT 'public.measurements'::regclass::oid").fetchone()
        apps = matrix.install(db, "anyelement", matrix.definitions("anyelement"))
        args = db, binary, prior, tmp, table, apps, relation, base
        ids, report, checks = check_set(*args, False)
        extra, mixed, additions = check_set(*args, True)
    overlap = {key(ctx, sql) for schema, ctx, items in batches(table) if schema == "public"
               for _, label, sql in items if label == "comma"}
    require(ids.isdisjoint(extra) and not (ids | extra) & {key(c, q) for c, q in joins.inventory(table)}
            and sorted(overlap) == base["scopeControlIds"] and len(overlap) == 6
            and report["contextsSha256"] == base["contextsSha256"] and report["resolvedStates"] == base["deferredStates"]
            and report["retainedStates"] == base["decidedStates"], "join-list population mismatch")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks + additions):
            pass
    require(start == digest(binary) and pg == digest(bins / "postgres") and (not prior or digest(prior) == PRIOR),
            "executable changed during join-list replay")
    return dict(report, serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                baselineSha256=BASE_SHA, driverSha256=digest(Path(__file__)), surveyDriverSha256=base["driverSha256"],
                joinDriverSha256=digest(Path(joins.__file__)), matrixDriverSha256=digest(Path(matrix.__file__)),
                sharedDriverSha256=digest(Path(calls.__file__)), scopeControlIds=sorted(overlap), mixedInputs=mixed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["contexts"], "join-list contexts,", result["mixedInputs"]["contexts"], "additional mixed joins")
