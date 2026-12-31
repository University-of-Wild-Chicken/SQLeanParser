#!/usr/bin/env python3
"""Replay the grouping set and DISTINCT survey against PostgreSQL 16.15.

Check the chosen routines and the actual sort/group links in stored views.
The prior survey already decided some missing targets. Keep those reports
byte-stable and count only the previously deferred inputs as new decisions.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_visible_system_grouping_sets as survey
import check_visible_system_applications_cli as matrix
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE, ROOT
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-system-grouping/system-grouping-sets.json"
BASE_SHA = "c6191d4f8061c675af094ee418c12994b1350a35d15c8f4ec490e435c6dd9a9d"
PRIOR = "a2879c570e2ebf1403833614c357bba1e238b3ca5681ad00a878605b556697fb"
SOURCES, NATIVE, SYNTAX = survey.SOURCES, survey.NATIVE, survey.SYNTAX
BEFORE = "ce06f2d410146804cc9e7cefe13bfad28a209b341ec9e7635cb14e431356a081"
CONTEXTS = "38e0e2a000063e35119759e64ddbcba0796fd77b189e3995e1c423f014879377"
RETAINED = "7ce8103a199fc23b06bca92c614b753e1ad16ce22c254d76fca4fd1f3ad3cb1d"
PENDING = "cb41b59780f23f9c440f41c365f10537443bf9752b8135db69bd2be4232951a7"
BINDINGS = "f1dedb64fa920ea3baa87de95c5b7c040e16ee00418d7e534e6f0aad5e2c7d3d"
VIEWS = "b1ec2b9a82d25a6b86b1f92773cd9aa4e0b940541a3e018b0c7fd0be4804c657"
REASONS = {"group_by": 1100}
STATES = {"00000": 440, "42803": 88, "42883": 484, "42P10": 88}
LABELS = {16: "bool", 20: "bigint", 23: "int32"}


def batches(table):
    items = [(attr, label, sql) for attr in calls.TYPES for label, sql in survey.programs(attr)]
    for sig, ctx, _ in survey.grouped.batches(table):
        yield sig, ctx, items


def inventory(table):
    for _, ctx, items in batches(table):
        for _, _, sql in items:
            yield ctx, sql


def retained(sig, attr, label):
    # The first checker could reject missing target routines before
    # visiting the grouping clauses, except with DISTINCT or an extended
    # registry. The subset is also pinned by the prior record digest.
    return (not label.startswith("distinct") and sig not in ("cid", "regclass", "anyelement", "anycompatible")
            and matrix.DECLARED[sig][0] != matrix.ATTR_TYPES[calls.TYPES[attr]]
            and not (sig == "VARIADIC tid[]" and attr == "ctid"))


def inner_call(db, apps, sig, path, attr):
    sql = f"SELECT sys_score(m.{attr}) AS v FROM public.measurements AS m"
    native = calls.observe(db, sql)
    require(native in (("00000", [("v", 16)]), ("42883", [])), (sql, native))
    if native[0] == "00000":
        fact = dict(kind="scalar", oid=apps["sys_score"], argument=matrix.ATTR_TYPES[calls.TYPES[attr]],
                    result=16, many=False)
        calls.probe(db, sql, attr, fact)
    return matrix.binding(sig, path, "sys_score", attr, None, native)


def trace(label, sql, state, witness):
    # All occurrences use the same unqualified function and attribute.
    # A missing routine fails in the first target. Otherwise each written
    # occurrence is visited, even when PostgreSQL later merges key refs.
    if "visibleMissing" in witness:
        require(state == "42883", (sql, state))
        return dict(witness, visibleRoutines=[])
    expected = {"empty": "42803", "column": "42803", "distinctOrder": "42P10", "distinctMismatch": "42P10"}
    require(state == expected.get(label, "00000"), (sql, state))
    return dict(visibleRoutines=[], visibleSystemCalls=witness["visibleSystemCalls"] * sql.count("sys_score("))


def view(db, apps, attr, label, sql, fields):
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + sql)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
        columns = db.execute("""
            SELECT a.attname, a.atttypid, a.attcollation FROM pg_catalog.pg_attribute a
             WHERE a.attrelid='pg_temp.observed'::regclass AND a.attnum>0 ORDER BY a.attnum""").fetchall()
        empty = db.execute("SELECT * FROM observed").fetchall()
        db.execute("INSERT INTO public.measurements(i) VALUES (1)")
        populated = db.execute("SELECT * FROM observed").fetchall()
    require(columns == [(n, oid, 0) for n, oid in fields], (sql, fields, columns))

    # The mask in ORDER BY occupies a hidden sort target before the
    # grouping key is assigned its number. CUBE over a system attribute
    # groups on a hidden Var instead of the projected boolean call.
    body = tree.partition(":targetList ")[2].partition(" :limitOffset")[0]
    group_ref = 2 if label == "setsSort" else 1
    raw = label == "aggregate"
    links = re.findall(r":resname (\w+|<>) :ressortgroupref (\d+) [^{}]*?:resjunk (true|false)", body)
    required = [(name, str(group_ref if i == 0 and not raw else 0), "false") for i, (name, _) in enumerate(fields)]
    if raw or label == "setsSort":
        required.append(("<>", "1", "true"))
    require(links == required, (sql, links, required))
    clause_refs = [(int(ref), int(eq), int(sort)) for ref, eq, sort in re.findall(
        r":tleSortGroupRef (\d+) :eqop (\d+) :sortop (\d+) :nulls_first false :hashable true", body)]
    # xid and cid have stock hash equality but no B-tree ordering.
    operators = {"tid": (387, 2799), "xid": (352, 0), "cid": (385, 0), "oid": (607, 609)}
    eq, sort = operators[calls.TYPES[attr]] if raw else (91, 58)
    expected = [(group_ref, eq, sort)]
    if label in ("distinct", "distinctOn"):
        expected.append((1, 91, 58))
    if label in ("distinctOn", "setsSort"):
        expected.append((1, 91, 58) if label == "distinctOn" else (1, 96, 97))
    require(clause_refs == expected and (":hasDistinctOn true" in tree) == (label == "distinctOn")
            and (":distinctClause <>" in body) == (label not in ("distinct", "distinctOn"))
            and (":sortClause <>" in body) == (label not in ("distinctOn", "setsSort")), (sql, clause_refs))
    kinds = [int(k) for k in re.findall(r"{GROUPINGSET :kind (\d+)", body)]
    if label in ("rollup", "mask"):
        expected_kinds = [2, 1]
    elif label in ("cube", "aggregate"):
        expected_kinds = [3, 1]
    elif label in ("sets", "setsHaving", "setsSort"):
        expected_kinds = [4, 1, 0]
    else:
        expected_kinds = []
    mask = label in ("ordinary", "mask", "setsHaving", "setsSort")
    group_refs = re.findall(r":content \(i (\d+)\)", body)
    mask_refs = re.findall(r":refs \(i (\d+)\)", body)
    require(kinds == expected_kinds and group_refs == ([str(group_ref)] if kinds else [])
            and mask_refs == ([str(group_ref)] if mask else [])
            and body.count("{GROUPINGFUNC ") == int(mask) and (":havingQual <>" in body) == (label != "setsHaving"),
            (sql, kinds, group_refs, mask_refs))
    functions = [int(x) for x in re.findall(r":funcid (\d+)", body)]
    counts = re.findall(r":aggfnoid (\d+) :aggtype (\d+)", body)
    variables = [(int(n), int(t)) for n, t in re.findall(r":varattno (-?\d+) :vartype (\d+)", body)]
    argument = matrix.ATTR_TYPES[calls.TYPES[attr]]
    require(functions == [apps["sys_score"]] * (1 + mask) and counts == ([("2803", "20")] if raw else [])
            and variables == [(calls.SYSTEM[attr], argument)] * (1 + mask + raw), (sql, functions, counts, variables))

    # A subtotal nulls a grouped expression. With CUBE on its argument
    # instead, this fixture's non-strict routine still returns true.
    rows = {
        "ordinary": ([], [(True, 0)]),
        "mask": ([(None, 1)], [(True, 0), (None, 1)]),
        "aggregate": ([(True, 0)], [(True, 1), (True, 1)]),
        "setsHaving": ([], [(True,)]),
        "distinct": ([], [(True,)]),
        "distinctOn": ([], [(True,)]),
    }
    before, after = rows.get(label, ([(None,)], [(True,), (None,)]))
    require(empty == before and Counter(populated) == Counter(after)
            and (label != "setsSort" or populated == after), (sql, empty, populated))
    return columns, links, clause_refs, kinds, group_refs, mask_refs, len(functions), counts, variables, before, after


def verify(row, native, expected):
    report = row["static"]
    state, fields = native
    sql = row["source"]
    evidence = {k: v for k, v in report.items() if k.startswith("visible")}
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report.get("externalConditions") and evidence == expected, (sql, expected, report))
    if state == "00000":
        columns = [dict(name=name, type=LABELS[oid], nullable=oid == 16) for name, oid in fields]
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["catalogUnchanged"] and report["typePrecision"] == "exact" and "diagnostic" not in report
                and report["outputColumns"] == columns and report["outputCollations"] == [None] * len(columns),
                (sql, columns, report))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and not {"outputColumns", "outputCollations"}.intersection(report), (sql, native, report))


def record(prefix, row):
    doc = row["static"]
    return (*prefix, doc["status"], doc.get("diagnostic", {}).get("code"), fingerprint(doc))


def mask_cases():
    app = "sys_score(m.xmin)"
    col = "m.xmin"
    for target, where, group, state in (
        ("grouping(" + ", ".join([app] * 31) + ")", "", app, "00000"),
        ("grouping(" + ", ".join([app] * 32) + ")", "", app, "54023"),
        ("grouping(" + app + ", " + col + ")", "", f"ROLLUP({app}, {col})", "00000"),
        ("grouping(" + app + ", " + col + ")", "", f"ROLLUP({col})", "42803"),
        (f"grouping({app})", "", "", "42803"),
        (f"grouping({app})", "", f"GROUPING SETS (({app}), ())", "00000"),
        (f"{app}, grouping(count(*))", "", app, "42803"),
        (f"{app}, grouping(grouping({app}))", "", app, "42803"),
        (app, f"grouping({app}) = 0", app, "42803"),
        (app, "", f"grouping({app})", "42803"),
        (app, "", f"GROUPING SETS (1, ()) HAVING grouping({app}) = 1", "00000"),
        ("m.i, " + app, "", f"GROUPING SETS ((m.i,{app}), ())", "00000"),
        ("m.i, " + app, "", f"m.i, ROLLUP ({app})", "00000"),
    ):
        sql = f"SELECT {target} AS v FROM public.measurements AS m"
        if where:
            sql += " WHERE " + where
        if group:
            sql += " GROUP BY " + group
        yield sql, state


def mask_controls(db, binary, path, registry):
    """Exercise the bit limit, placement errors and nullable grouping keys separately."""
    with db.transaction(force_rollback=True):
        db.execute("ALTER TABLE public.measurements ALTER COLUMN i SET NOT NULL")
        ctx = dict(tables=[calls.table_snapshot(db)], routineRegistry=registry)
        cases = list(mask_cases())
        rows = calls.replay(binary, path, ctx, [q for q, _ in cases])
        for (sql, state), row in zip(cases, rows, strict=True):
            native = calls.observe(db, sql)
            require(native[0] == state and calls.observe(db, row["canonical"]) == native, (sql, state, native))
            doc = row["static"]
            require(doc["profile"] == PROFILE and doc["assurance"] == "declarative", (sql, doc))
            if state == "00000":
                columns = [dict(name=n, type=LABELS[t], nullable=t == 16 or (n == "i" and "GROUPING SETS" in sql))
                           for n, t in native[1]]
                require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                        and doc["outputColumns"] == columns, (sql, columns, doc))
            else:
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state,
                        (sql, state, doc))
            matrix.tiers(binary, path, row)
        states = Counter(state for _, state in cases)
        require(states == {"00000": 6, "42803": 6, "54023": 1}, states)
        return dict(contexts=len(cases), nativeStates=states, nativeChecks=2*len(cases),
                    typedChecks=2*len(cases), assuranceChecks=4*len(cases),
                    contextsSha256=fingerprint(sorted(key(ctx, sql) for sql, _ in cases)))


def subtotal_controls(db, binary, path, registry):
    """Check actual subtotal rows as well as the projected types."""
    f = "sys_score(m.xmin)"
    base = " FROM public.measurements AS m"
    common = f" GROUP BY {f}, m.i"
    missing = "grouping(m.missing," + ",".join(["m.i"] * 31) + ")"
    errors = [
        (f"SELECT {f}, {missing}" + base + common, "54023"),
        (f"SELECT {f}" + base + f" WHERE {missing}=0" + common, "54023"),
        (f"SELECT {f}" + base + common + f" ORDER BY {missing}", "54023"),
        (f"SELECT {f}" + base + common + f" HAVING {missing}=1", "54023"),
        (f"SELECT {f}" + base + " WHERE grouping(count(*),m.missing)=0" + common, "42803"),
        (f"SELECT {f}" + base + " WHERE grouping(grouping(m.i),m.missing)=0" + common, "42803"),
    ]
    fields = ["m.i+1", "m.i::text", "m.i>1", "coalesce(m.i,m.i)",
              "CASE WHEN m.i>0 THEN m.i ELSE m.i END", "coalesce(m.i,0)", "m.i IS NULL", "count(*)"]
    query = f"SELECT {f} AS f, grouping(m.i) AS mask, " + ", ".join(
        f"{e} AS c{i}" for i, e in enumerate(fields)) + base + f" GROUP BY {f}, ROLLUP(m.i) ORDER BY mask"
    with db.transaction(force_rollback=True):
        db.execute("ALTER TABLE public.measurements ALTER COLUMN i SET NOT NULL")
        db.execute("INSERT INTO public.measurements(i) VALUES (2)")
        ctx = dict(tables=[calls.table_snapshot(db)], routineRegistry=registry)
        sources = [query] + [sql for sql, _ in errors]
        first, *rest = calls.replay(binary, path, ctx, sources)
        projected = first["static"]
        require(projected["status"] == "valid" and [c["nullable"] for c in projected["outputColumns"]]
                == [True, False, True, True, True, True, True, False, False, False], projected)
        for sql in (query, first["canonical"]):
            values = db.execute(sql).fetchall()
            require([r[1:] for r in values] == [(0, 3, "2", True, 2, 2, 2, False, 1),
                                                (1, None, None, None, None, None, 0, True, 1)], (sql, values))
        matrix.tiers(binary, path, first)
        for (sql, state), row in zip(errors, rest, strict=True):
            doc = row["static"]
            require(calls.observe(db, sql) == calls.observe(db, row["canonical"]) == (state, [])
                    and doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state
                    and len(doc["visibleSystemCalls"]) == 1, (sql, state, doc))
            matrix.tiers(binary, path, row)
        return dict(contexts=len(sources), typedChecks=2*len(sources), nativeChecks=2*len(sources),
                    assuranceChecks=4*len(sources), contextsSha256=fingerprint(sorted(key(ctx, q) for q in sources)))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(digest(BASE) == BASE_SHA and (not prior or digest(prior) == PRIOR), "unexpected grouping sets baseline")
    base = json.loads(BASE.read_bytes())
    require(base["binarySha256"] == PRIOR and base["serverVersion"] == 160015
            and base["driverSha256"] == digest(Path(survey.__file__))
            and base["groupingDriverSha256"] == digest(Path(survey.grouped.__file__))
            and base["sourcesSha256"] == SOURCES and base["nativeSha256"] == NATIVE and base["syntaxSha256"] == SYNTAX
            and base["reportsSha256"] == BEFORE and base["contextsSha256"] == CONTEXTS
            and base["deferredStates"] == STATES and base["reasons"] == REASONS, "grouping set survey changed")
    before, records, syntax, views, traces, checks = [], [], [], [], [], []
    unchanged, resolved, forms = [], Counter(), {}
    masks, subtotals = [], []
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
                    masks.append(mask_controls(db, binary, tmp / "mask-controls.json", registry))
                    subtotals.append(subtotal_controls(db, binary, tmp / "subtotal-controls.json", registry))
                bindings = {attr: inner_call(db, apps, sig, path, attr) for attr in calls.TYPES}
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
                    expected = trace(label, sql, native[0], bindings[attr])
                    if native[0] == "00000":
                        observed, printed = [view(db, apps, attr, label, q, native[1]) for q in (sql, row["canonical"])]
                        require(observed == printed, ("changed view", sql))
                        views.append(observed)
                    verify(row, native, expected)
                    traces.append(expected)
                    item = record(prefix, row)
                    records.append(item)
                    if retained(sig, attr, label):
                        require(not prior or old[i]["static"] == row["static"], ("changed prior decision", sql))
                        unchanged.append(item)
                    else:
                        resolved[native[0]] += 1
                    forms.setdefault(label, Counter())[item[7]] += 1
                    checks.append((schema, row))
    if prior:
        pending = [r for r in before if r[7] == "unsupported"]
        require(fingerprint(before) == BEFORE and fingerprint(pending) == PENDING
                and Counter(r[8] for r in pending) == REASONS, "changed prior grouping set decisions")
    identities = {r[0] for r in records}
    sources = {r[5] for r in records}
    states = Counter(r[6][0] for r in records)
    total = len(records)
    kept = Counter(r[6][0] for r in unchanged)
    require(total == len(identities) == base["contexts"] == 1680 and len(sources) == base["distinctSources"] == 84
            and fingerprint(sorted(identities)) == CONTEXTS and fingerprint([r[:6] for r in records]) == SOURCES
            and fingerprint([r[6] for r in records]) == NATIVE and fingerprint(syntax) == SYNTAX,
            "changed grouping set inventory")
    require(kept == base["decidedStates"] and fingerprint(unchanged) == RETAINED
            and base["deferred"] == sum(resolved.values()) == 1100 and resolved == STATES and kept + resolved == states,
            "changed grouping set outcomes")
    require(len(views) == 440 and fingerprint(views) == VIEWS and fingerprint(traces) == BINDINGS,
            "changed grouping set evidence")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(digest(binary) == start and digest(bins / "postgres") == pg and (not prior or digest(prior) == PRIOR),
            "executable changed during grouping set replay")
    boundary, = masks
    subtotal, = subtotals
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), sharedDriverSha256=digest(Path(calls.__file__)),
                matrixDriverSha256=digest(Path(matrix.__file__)), baselineSha256=BASE_SHA,
                contextsSha256=CONTEXTS, sourcesSha256=SOURCES, nativeSha256=NATIVE, syntaxSha256=SYNTAX,
                bindingsSha256=BINDINGS, viewsSha256=VIEWS, priorReportsSha256=BEFORE, reportsSha256=fingerprint(records),
                pendingReportsSha256=PENDING, retainedReportsSha256=RETAINED, contexts=total, distinctSources=len(sources),
                priorReasons=REASONS, nativeStates=states, resolvedStates=resolved, retainedStates=kept, deferred=0,
                typedChecks=2*total, nativeChecks=2*total, assuranceChecks=4*total, viewChecks=2*len(views),
                rowChecks=4*len(views), byForm=forms, separateMaskControls=boundary,
                separateSubtotalControls=subtotal)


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
    print(report["contexts"], "grouping set contexts", report["resolvedStates"], "new", report["retainedStates"], "retained")
