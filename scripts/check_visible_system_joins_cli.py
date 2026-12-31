#!/usr/bin/env python3
"""Verify joined system column calls and their source aliases on PostgreSQL 16.15.

Replay the explicit join survey and check the comma and scope diagnostics
separately. Probe which relation supplies each system attribute, including
the null-extended side of an outer join.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_visible_system_joins as survey
import check_visible_system_applications_cli as matrix
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE, ROOT
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-system-windows/system-joins.json"
BASE_SHA = "a78e1964997bb405665e7515b2b9e71d3bb18619de5415395e67be30fb29b303"
PRIOR = "41d62d4db97c8418b1dca03f9eb137b359b01bc6c604240190cbb92b7b777c43"
SOURCES, NATIVE, SYNTAX = survey.SOURCES, survey.NATIVE, survey.SYNTAX
BEFORE = "163db23fc8c2360c9caa8617291569cd5e792ace61d4abc29be374c1341c85b7"
CONTEXTS = "b0ca5f560193c727d9ef5fcfab57a56e2e03690caf35ebe9867ccb81b8fdd920"
BINDINGS = "f918a1c4e10722e4dbb7245605f231193e905b9207fa87f6493601927eb5ae26"
VIEWS = "db2b92aab976da9b42d1ae9d748f209f497aa195d50da2e188b88aaadf88209e"
REASONS = {"whole_row_function": 1440, "system_column": 240, "relation_source": 240}
STATES = {"00000": 528, "42702": 120, "42703": 240, "42883": 912, "42P01": 120}
ERRORS = {"ambiguousOn": "42702", "unqualified": "42703", "joinAlias": "42703", "hidden": "42P01"}
ALIASES = {"inner": ["src"], "cross": ["ref"], "left": ["ref"], "right": ["src"], "full": ["src", "ref"],
           "natural": ["ref"], "on": ["ref"], "where": ["src"], "order": ["ref"], "nested": ["sample"],
           "using": ["ref"], "clauses": ["ref", "src", "src", "ref"]}
batches, inventory = survey.batches, survey.inventory


def inner_call(db, apps, sig, path, attr, schema):
    name = "public.sys_score" if schema else "sys_score"
    sql = f"SELECT {name}(src.{attr}) AS v FROM public.measurements AS src"
    native = calls.observe(db, sql)
    require(native in (("00000", [("v", 16)]), ("42883", [])), (sql, native))
    if native[0] == "00000":
        fact = dict(kind="scalar", oid=apps["sys_score"], argument=matrix.ATTR_TYPES[calls.TYPES[attr]],
                    result=16, many=False)
        calls.probe(db, sql, attr, fact)
    return matrix.binding(sig, path, "sys_score", attr, schema, native)


def trace(label, attr, state, bindings):
    # ON sees both member namespaces. An unqualified system column in the
    # projection instead sees a joined row that exposes no such column.
    if label in ERRORS:
        require(state == ERRORS[label], (label, state))
        return dict(visibleRoutines=[])
    found = []
    # Join predicates precede targets, WHERE and the outer sort.
    for i, alias in enumerate(ALIASES[label]):
        schema = "public" if label == "cross" or (label == "clauses" and i == 2) else None
        witness = bindings[attr, schema]
        if "visibleMissing" in witness:
            require(state == "42883" and not found, (label, attr, state))
            return dict(visibleRoutines=[], visibleMissing=dict(witness["visibleMissing"], relationAlias=alias))
        call, = witness["visibleSystemCalls"]
        found.append(dict(call, relationAlias=alias))
    require(state == "00000", (label, attr, state))
    return dict(visibleRoutines=[], visibleSystemCalls=found)


def verify(row, native, expected):
    sql, report = row["source"], row["static"]
    state, fields = native
    evidence = {k: v for k, v in report.items() if k.startswith("visible")}
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report.get("externalConditions") and evidence == expected, (sql, expected, report))
    if state == "00000":
        types = {16: "bool", 23: "int32"}
        columns = [dict(name=name, type=types[oid], nullable=True) for name, oid in fields]
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["catalogUnchanged"] and report["typePrecision"] == "exact" and "diagnostic" not in report
                and report["outputColumns"] == columns and report["outputCollations"] == [None] * len(columns),
                (sql, columns, report))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and not {"outputColumns", "outputCollations"}.intersection(report), (sql, native, report))


def stored(tree, oid, attr, label, sql, fields):
    body = tree.partition(" :jointree ")[2].partition(" :limitOffset")[0]
    aliases = re.findall(r":alias {ALIAS :aliasname (\w+)", tree)
    nested = label == "nested"
    require(aliases == (["src", "ref", "sample"] if nested else ["src", "ref"]), (sql, aliases))
    joins = re.findall(r"{JOINEXPR :jointype (\d+) :isNatural (true|false)", body)
    join = {"left": "1", "clauses": "1", "right": "3", "full": "2", "nested": "1"}.get(label, "0")
    expected = [(join, "true" if label == "natural" else "false")]
    if nested:
        expected.append(("0", "false"))
    using = re.findall(r":usingClause (.*?) :join_using_alias", body)
    keys = {"full": '("i")', "using": '("i")', "natural": '("i" "flag" "label" "n")'}
    require(joins == expected and using == [keys.get(label, "<>")] * len(joins), (sql, joins, using))

    # PostgreSQL's stored tree puts WHERE before the target list. In
    # "clauses" those two calls both use src. ON runs before null extension.
    varnos = {"src": 1, "ref": 2, "sample": 4}
    argument = matrix.ATTR_TYPES[calls.TYPES[attr]]
    nulling = {"left": [" 3"], "right": [" 3"], "full": [" 3", " 3"], "nested": [" 5"],
               "clauses": ["", "", "", " 3"]}
    variables = [(int(v), int(n), int(t), rels) for v, n, t, rels in re.findall(
        r":varno (\d+) :varattno (-\d+) :vartype (\d+) [^{}]*?:varnullingrels \(b(.*?)\)", body)]
    args = ALIASES[label]
    required = [(varnos[a], calls.SYSTEM[attr], argument, rels)
                for a, rels in zip(args, nulling.get(label, [""] * len(args)), strict=True)]
    functions = [int(n) for n in re.findall(r":funcid (\d+) :funcresulttype 16 :funcretset false", body)]
    require(variables == required and functions == [oid] * len(args), (sql, variables, required, functions))
    links = re.findall(r":resname (\w+|<>) :ressortgroupref (\d+) [^{}]*?:resjunk (true|false)", body)
    outputs = [(name, "0", "false") for name, _ in fields]
    ordered = label in ("order", "clauses")
    if ordered:
        outputs.append(("<>", "1", "true"))
    require(links == outputs and (":tleSortGroupRef 1 :eqop 91 :sortop 58 " in body) == ordered, (sql, links))
    return aliases, joins, using, variables, links


def view(db, apps, attr, label, sql, fields):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        columns = db.execute("""
            SELECT attname, atttypid, attcollation FROM pg_catalog.pg_attribute
             WHERE attrelid='pg_temp.observed'::regclass AND attnum>0 ORDER BY attnum""").fetchall()
        empty = db.execute("SELECT * FROM observed").fetchall()
        db.execute("INSERT INTO public.measurements VALUES (2,true,'a',1),(2,false,'b',2),(7,true,null,9),(null,false,'c',3)")
        full = db.execute("SELECT * FROM observed").fetchall()
    require(columns == [(n, t, 0) for n, t in fields], (sql, columns))
    evidence = stored(tree, apps["sys_score"], attr, label, sql, fields)
    # The repeated integer key and NULL key distinguish each join's
    # multiplicity. The application routine returns true even for NULL.
    if label == "on":
        expected = [(2,)] * 8 + [(7,)] * 4 + [(None,)] * 4
    elif label in ("where", "order"):
        expected = [(2,)] * 4 + [(7,)]
    else:
        counts = {"inner": 5, "cross": 16, "left": 6, "right": 6, "full": 7, "natural": 2,
                  "using": 5, "nested": 9, "clauses": 16}
        expected = [(True,) * len(fields)] * counts[label]
    require(not empty and Counter(full) == Counter(expected), (sql, empty, full))
    return columns, evidence, expected


def deferred_tiers(binary, path, row):
    # The ordinary SELECT contract defers this unresolved namespace.
    # Its executable fallback must reject both spellings without evidence.
    for sql in (row["source"], row["canonical"]):
        checked = matrix.direct(binary, path, sql, "checked")
        require(matrix.direct(binary, path, sql, "contract") == row["static"]
                and checked["assurance"] == "executable" and checked["status"] == "rejected"
                and checked["evidence"] == "none" and "outputColumns" not in checked,
                ("deferred comma control", sql, checked))


def scope_controls(db, binary, prior, path, ctx, baseline):
    # A comma must retain its two visible namespaces for the ambiguous
    # column error. If printing a CROSS JOIN changes that SQLSTATE, neither
    # spelling can count as a decision for their current shared AST.
    if prior:
        _, old = survey.scope_controls(db, prior, path, ctx)
        require(old == baseline, "prior join controls changed")
    cases = [item for attr in calls.TYPES for item in survey.scope_programs(attr)]
    rows = calls.replay(binary, path, ctx, [q for _, q, _, _ in cases])
    records, forms = [], {}
    decided, pending = Counter(), Counter()
    changed = 0
    for (label, sql, state, _), row in zip(cases, rows, strict=True):
        native = calls.observe(db, sql)
        printed = calls.observe(db, row["canonical"])
        require(native == (state, []) and (native == printed or (label == "comma" and printed == ("42703", []))),
                (sql, native, printed))
        doc = row["static"]
        code = doc["diagnostic"]["code"]
        if doc["status"] == "unsupported":
            require(label == "comma" and code == "system_column" and doc["assurance"] == "declarative"
                    and doc["evidence"] == "none" and "outputColumns" not in doc, (sql, doc))
            deferred_tiers(binary, path, row)
            pending[state] += 1
        else:
            require(native == printed, ("scope changed on printing", sql, row["canonical"]))
            verify(row, native, dict(visibleRoutines=[]))
            matrix.tiers(binary, path, row)
            decided[state] += 1
        changed += native != printed
        result = dict(sourceState=state, canonicalState=printed[0], status=doc["status"], code=code)
        require(forms.setdefault(label, result) == result, (sql, result))
        records.append((key(ctx, sql), sql, row["canonical"], native, printed, fingerprint(doc)))
    ids = {r[0] for r in records}
    size = len(records)
    require(size == len(ids) == baseline["contexts"] == 18 and fingerprint(sorted(ids)) == baseline["contextsSha256"]
            and decided + pending == {"42702": 6, "42703": 6, "42P01": 6}, "changed scope control inventory")
    return ids, dict(contexts=size, contextsSha256=fingerprint(sorted(ids)), recordsSha256=fingerprint(records),
                     typedChecks=2*size, nativeChecks=2*size, assuranceChecks=4*size, byForm=forms,
                     canonicalStateDifferences=changed, genericRejections=0,
                     deferred=sum(pending.values()), decidedStates=decided, deferredStates=pending)


def record(prefix, row):
    doc = row["static"]
    return (*prefix, doc["status"], doc.get("diagnostic", {}).get("code"), fingerprint(doc))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(digest(BASE) == BASE_SHA and (not prior or digest(prior) == PRIOR), "unexpected join baseline")
    base = json.loads(BASE.read_bytes())
    require(base["binarySha256"] == PRIOR and base["serverVersion"] == 160015
            and base["driverSha256"] == digest(Path(survey.__file__))
            and base["groupingDriverSha256"] == digest(Path(survey.grouped.__file__))
            and base["sourcesSha256"] == SOURCES and base["nativeSha256"] == NATIVE and base["syntaxSha256"] == SYNTAX
            and base["reportsSha256"] == BEFORE and base["contextsSha256"] == CONTEXTS
            and base["deferredStates"] == STATES and base["reasons"] == REASONS, "join survey changed")
    records, before, syntax, views, traces, checks = [], [], [], [], [], []
    forms, controls = {}, []
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        matrix.system.validate_catalog(db)
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        for index, (sig, ctx, items) in enumerate(batches(table)):
            registry = ctx["routineRegistry"]
            path = registry["searchPath"]
            with db.transaction(force_rollback=True):
                apps = matrix.install(db, sig, registry["definitions"])
                db.execute("SET LOCAL search_path TO " + ", ".join(path))
                effective, = db.execute("SELECT current_schemas(true)").fetchone()
                require(effective == (path if "pg_catalog" in path else ["pg_catalog"] + path), effective)
                if sig == "anyelement" and path == ["public"]:
                    controls.append(scope_controls(db, binary, prior, tmp / "controls.json", ctx,
                                                   base["separateScopeControls"]))
                bindings = {(a, ns): inner_call(db, apps, sig, path, a, ns)
                            for a in calls.TYPES for ns in (None, "public")}
                schema = tmp / f"catalog-{index}.json"
                sources = [q for _, _, q in items]
                old = calls.replay(prior, schema, ctx, sources) if prior else None
                rows = calls.replay(binary, schema, ctx, sources)
                for i, ((attr, label, sql), row) in enumerate(zip(items, rows, strict=True)):
                    native = calls.observe(db, sql)
                    require(native == calls.observe(db, row["canonical"]), ("native round trip", sql))
                    prefix = (key(ctx, sql), sig, path, attr, label, sql, native)
                    syntax.append((row["ast"], row["canonical"]))
                    if prior:
                        require(all(old[i][k] == row[k] for k in ("ast", "canonical")), ("changed syntax", sql))
                        before.append(record(prefix, old[i]))
                    expected = trace(label, attr, native[0], bindings)
                    if native[0] == "00000":
                        observed, printed = [view(db, apps, attr, label, q, native[1]) for q in (sql, row["canonical"])]
                        require(observed == printed, ("changed view", sql))
                        views.append(observed)
                    verify(row, native, expected)
                    traces.append(expected)
                    records.append(record(prefix, row))
                    forms.setdefault(label, Counter())[row["static"]["status"]] += 1
                    checks.append((schema, row))
    if prior:
        require(fingerprint(before) == BEFORE and all(r[7] == "unsupported" for r in before)
                and Counter(r[8] for r in before) == REASONS, "changed prior join decisions")
    (outside, boundary), = controls
    identities = {r[0] for r in records}
    sources = {r[5] for r in records}
    states = Counter(r[6][0] for r in records)
    total = len(records)
    require(total == len(identities) == base["contexts"] == base["deferred"] == 1920
            and outside.isdisjoint(identities) and len(sources) == base["distinctSources"] == 96
            and fingerprint(sorted(identities)) == CONTEXTS and fingerprint([r[:6] for r in records]) == SOURCES
            and fingerprint([r[6] for r in records]) == NATIVE and fingerprint(syntax) == SYNTAX,
            "changed join inventory")
    require(states == STATES and forms.keys() == base["byForm"].keys()
            and all(v == ({"invalid": 120} if k in ERRORS else {"valid": 44, "invalid": 76}) for k, v in forms.items()),
            "changed join outcomes")
    require(len(views) == 528 and fingerprint(views) == VIEWS and fingerprint(traces) == BINDINGS,
            "changed join evidence")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(digest(binary) == start and digest(bins / "postgres") == pg and (not prior or digest(prior) == PRIOR),
            "executable changed during join replay")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), sharedDriverSha256=digest(Path(calls.__file__)),
                matrixDriverSha256=digest(Path(matrix.__file__)), baselineSha256=BASE_SHA,
                contextsSha256=CONTEXTS, sourcesSha256=SOURCES, nativeSha256=NATIVE, syntaxSha256=SYNTAX,
                bindingsSha256=BINDINGS, viewsSha256=VIEWS, priorReportsSha256=BEFORE, reportsSha256=fingerprint(records),
                contexts=total, distinctSources=len(sources), priorReasons=REASONS, nativeStates=states,
                resolvedStates=states, deferred=0, typedChecks=2*total, nativeChecks=2*total, assuranceChecks=4*total,
                viewChecks=2*len(views), rowChecks=4*len(views), byForm=forms,
                priorScopeControls=base["separateScopeControls"], separateScopeControls=boundary)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["contexts"], "self-join contexts", report["resolvedStates"], "new",
          report["separateScopeControls"]["deferred"], "separate scope deferrals")
