#!/usr/bin/env python3
"""Check all correlated predicate calls in the 5,376-context PostgreSQL 16.15 survey.

Compare all source/printed diagnoses with Parse and Describe. Replay the
earlier decisions separately, and check both CLI assurance levels for every
new decision. Moving the predicate to the inner target list lets pg_rewrite
expose even those bindings rejected by the WHERE type or aggregate checks.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_visible_system_correlated as survey
import check_visible_system_applications_cli as matrix
import check_visible_system_row_calls_cli as calls
from check_assurance_cli import EXE, ROOT
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_visible_scalar_catalog_cli import PROFILE
from check_visible_system_application_population import key

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-correlated-system/system-correlated.json"
BASE_SHA = "9d7fb10a6d96afbc139dad7770a304a1553657d675c52421e2e732ad9c61d7f6"
PRIOR = "ce0a5dc9d7ccae9a12b97e27c005d05d86dc38cfa18259fe67a02d4a9cbd9bb7"
BEFORE = "47c7401d58d668310291b679f6387532842c56bcf8843aaeb1719d072251dbe0"
SYNTAX = "f5f3fc872d70f91d248c97c300335bb937a4ee68dabbb8a5f85d64e8adb7b287"
RETAINED_REPORTS = "3bcd49469ca0263627ddd31e3154c72f2fb19db48bf72b55423095dc44c3b4bf"
RETAINED_IDS = "91cbe841f542d1a064de5ebfc65f1debf9e36cf04e754b33ff831dfdc63e927f"
PENDING_IDS = "72250ea9c0ea22af65b7a91b6db7699557791d301373b7ea4651f70aba34cb21"
BINDINGS = "b6d728dbf70d330237c78d07737e49076233bf03d44c0c40d392f7bef4ef1282"
VIEWS = "003d4c156cecf71005c7a6a93a983870735f56e01924fe01c43b3a0a9f851f50"
SOURCES, NATIVE, CONTEXTS = survey.SOURCES, survey.NATIVE, survey.CONTEXTS
REASONS = {"function_signature": 245, "correlated_exists": 212, "relation_source": 53,
           "system_column": 28, "whole_row_function": 28}
RETAINED = {"00000": 376, "42702": 128, "42703": 672, "42804": 520, "42883": 474, "42P01": 2640}
RESOLVED = {"00000": 86, "42803": 106, "42804": 265, "42883": 109}
STATES = Counter(RETAINED) + Counter(RESOLVED)
programs, batches, inventory = survey.programs, survey.batches, survey.inventory


@cache
def baseline():
    require(digest(BASE) == BASE_SHA, "changed correlated survey")
    base = json.loads(BASE.read_bytes())
    require(base["serverVersion"] == 160015 and base["binarySha256"] == PRIOR
            and base["driverSha256"] == digest(Path(survey.__file__))
            and base["sharedDriverSha256"] == digest(Path(calls.__file__))
            and base["correlatedDriverSha256"] == digest(Path(survey.direct.__file__))
            and base["contextsSha256"] == CONTEXTS and base["sourcesSha256"] == SOURCES
            and base["deferredContextsSha256"] == PENDING_IDS and base["reportsSha256"] == BEFORE
            and base["nativeSha256"] == NATIVE and base["syntaxSha256"] == SYNTAX
            and base["reasons"] == REASONS and base["decidedStates"] == RETAINED
            and base["deferredStates"] == RESOLVED and base["nativeStates"] == STATES,
            "mixed predecessor artifacts")
    pending = {i: group for group in base["deferredGroups"] for i in group["indices"]}
    require(len(pending) == base["deferred"] == 566 and all(0 <= i < 5376 for i in pending),
            "changed deferred indices")
    return base, pending


def is_retained(index):
    return index not in baseline()[1]


def argument(arg, sql):
    """Compute (type OID, owner alias, levels up) or the first lookup error."""
    prefix, outer_sql = sql.rsplit(") FROM ", 1)
    outer = survey.OUTER.index(outer_sql)
    inner = survey.INNER.index(prefix.removeprefix("SELECT EXISTS (SELECT 1").partition(" WHERE ")[0])
    qualifier = arg.partition(".")[0] if "." in arg else None
    if inner in (1, 2):
        local = "b" if inner == 1 else "a"
        if qualifier in (None, local):
            return 27, local, 0
    if inner == 3 and qualifier in (None, "a"):
        return 23, "a", 0
    if (inner == 4 and qualifier == "a") or (inner == 5 and qualifier == "d"):
        return "42703"
    if qualifier is None:
        if outer == 0:
            return 27, "a", 1
        if outer in (1, 6):
            return "42702"
        # An implicit outer column wins over a local whole-row alias.
        return (2249, "ctid", 0) if inner == 6 else "42703"
    if qualifier == "a":
        return "42703" if outer == 3 else (27, "a", 1)
    if qualifier == "b" and outer in (1, 2, 4, 5, 7):
        return 27, "b", 1
    if qualifier == "d" and outer == 6:
        return 23, "d", 1
    if qualifier == "k" and outer == 5:
        return "42703"
    return "42P01"


def state(schema, call, arg, sql):
    ref = argument(arg, sql)
    if isinstance(ref, str):
        return ref
    oid, _, depth = ref
    name = call.partition("(")[0]
    if name == "pg_catalog.count":
        # The aggregate belongs to its argument's level. A local aggregate
        # is forbidden in WHERE. An outer count instead fails the bool check.
        return "42803" if depth == 0 else "42804"
    if name in ("pg_catalog.quote_literal", "pg_catalog.pg_typeof") or (name == "abs" and oid == 23):
        return "42804"
    if name == "nosuchfun" or (schema != "public" and name != "public.sys_score"):
        return "42883"
    return "42804" if call.endswith("::text") else "00000"


def old_basic(index, call, arg, sql):
    """Recreate the two basic diagnostics present before the new bindings."""
    ref = argument(arg, sql)
    if not is_retained(index) or isinstance(ref, str) or ref[0] == 27:
        return None
    if call == "abs({})" and ref[0] == 2249:
        code, message = "postgresql.42883", "No stock text or numeric function accepts these arguments"
    else:
        require(call in ("abs({})", "pg_catalog.pg_typeof({})"), (call, ref))
        code, message = "predicate_type", "WHERE requires a Boolean expression"
    return dict(assurance="declarative", diagnostic=dict(code=code, message=message), evidence="none",
                profile="sqlean-basic-select-v0.37", status="invalid")


# (OID, input, result) of the exact pg_catalog overload selected here.
STOCK = {"count": (2147, 2276, 20), "quote_literal": (1285, 2283, 25),
         "pg_typeof": (1619, 2276, 2206), "abs": (1397, 23, 23), "text": (2971, 16, 25)}


def check_stock(db):
    rows = db.execute("""
        SELECT proname, oid, proargtypes[0], prorettype, prokind, pronargs, proretset
          FROM pg_catalog.pg_proc
         WHERE pronamespace='pg_catalog'::regnamespace AND oid = ANY(%s::oid[])""",
        ([v[0] for v in STOCK.values()],)).fetchall()
    expected = [(name, oid, inp, out, "a" if name == "count" else "f", 1, False)
                for name, (oid, inp, out) in STOCK.items()]
    require(sorted(rows) == sorted(expected), ("changed stock signatures", rows))


def trace(schema, call, ref, status):
    if isinstance(ref, str):
        require(status == ref, (call, ref, status))
        return dict(visibleRoutines=[])
    oid, alias, depth = ref
    ns, _, name = call.partition("(")[0].rpartition(".")
    path = ["pg_catalog", "public"] if schema == "public" else ["pg_catalog"]
    common = dict(name=name, callSchema=ns or None, searchPath=path, relationAlias=alias, correlationDepth=depth)
    if oid == 27:
        common.update(systemColumn="ctid", inputs=["tid"])
    else:
        common.update(argumentOid=oid, argumentKind="record" if oid == 2249 else "column",
                      columnName=None if oid == 2249 else "ctid")
    if status == "42883":
        return dict(visibleRoutines=[], visibleMissing=dict(common, variadicNotation=False))
    system = ns == "pg_catalog" or (name == "abs" and oid == 23)
    stock, inp, out = STOCK[name] if system else (None, 2283, 16)
    common.update(schema="pg_catalog" if system else "public", kind="aggregate" if name == "count" else "function",
                  stockOid=stock, inputOid=inp, resultOid=out)
    if oid == 27:
        common.update(declaredResultOid=out, variadic=False, returnsSet=False)
        if not system:
            common.update(declaredInputs=[inp], omittedDefaults=0)
        return dict(visibleRoutines=[], visibleSystemCalls=[common])
    return dict(visibleRoutines=[], visibleArgumentCalls=[common])


def verify(row, expected, status):
    doc = row["static"]
    visible = {k: v for k, v in doc.items() if k.startswith("visible")}
    require(doc["profile"] == PROFILE and doc["assurance"] == "declarative" and doc.get("externalConditions")
            and visible == expected, ("wrong call trace", row["source"], expected, doc))
    if status == "00000":
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                and doc["catalogUnchanged"] and doc["typePrecision"] == "exact" and "diagnostic" not in doc
                and doc["outputColumns"] == [dict(name="exists", type="bool", nullable=False)]
                and doc["outputCollations"] == [None], (row["source"], doc))
    else:
        require(doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + status and "outputColumns" not in doc
                and "outputCollations" not in doc, (row["source"], status, doc))


def view(db, sql, arg, ref, expected, apps, relation):
    # Expose the bound expression outside the WHERE restrictions. A
    # genuinely missing callee cannot be stored, so inspect its input alone.
    select, outer = sql.rsplit(") FROM ", 1)
    local, expr = select.removeprefix("SELECT EXISTS (SELECT 1").split(" WHERE ", 1)
    missing = "visibleMissing" in expected
    if missing:
        spelling = ".".join(f'"{part}"' for part in arg.split(".")) if '"' in expr else arg
        require(f"({spelling})" in expr, (sql, spelling))
        expr = spelling
    probe = f"SELECT EXISTS (SELECT {expr}{local}) FROM {outer}"
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + probe)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
    parent, sub = tree.split("{SUBLINK :subLinkType 0 ")
    oid, alias, depth = ref
    ranges = re.findall(r"{RANGETBLENTRY :alias {ALIAS :aliasname (\w+) :colnames <>} "
                        r":eref {ALIAS[^{}]*} :rtekind (\d+)", sub if depth == 0 else parent)
    position = 2 if depth == 1 and alias in ("b", "d") else 1
    require(ranges[position-1] == (alias, "0" if oid == 27 else "1")
            and set(re.findall(r":rtekind 0 :relid (\d+) :relkind r", tree)) == {str(relation)},
            ("unexpected owning relation", sql, ranges))
    variables = [(int(v), int(n), int(t), rels, int(level)) for v, n, t, rels, level in re.findall(
        r":varno (\d+) :varattno (-?\d+) :vartype (\d+) [^{}]*?:varnullingrels \(b(.*?)\) :varlevelsup (\d+)", sub)]
    nulling = " 3" if alias == "b" and depth == 1 and " LEFT JOIN " in outer else ""
    require(variables == [(position, {27: -1, 23: 1, 2249: 0}[oid], oid, nulling, depth)],
            ("changed variable", sql, variables, ref))
    functions = [(int(f), int(t)) for f, t in re.findall(r":funcid (\d+) :funcresulttype (\d+)", sub)]
    aggregates = [(int(f), int(t)) for f, t in re.findall(r":aggfnoid (\d+) :aggtype (\d+)", sub)]
    levels = [int(n) for n in re.findall(r":agglevelsup (\d+)", sub)]
    selected, fn, agg = [], [], []
    if not missing:
        fact, = expected.get("visibleSystemCalls") or expected["visibleArgumentCalls"]
        proc = fact["stockOid"] or apps[fact["name"]]
        if "::text" in expr or expr.startswith("CAST("):
            fn.append((2971, 25))
        (agg if fact["kind"] == "aggregate" else fn).append((proc, fact["resultOid"]))
        # Exclude installation-dependent application OIDs from the digest.
        selected = [(fact["schema"], fact["name"], fact["stockOid"], fact["resultOid"])]
    require(functions == fn and aggregates == agg and levels == ([depth] if agg else []),
            ("changed callee or aggregate owner", sql, functions, aggregates, levels))
    return ranges, variables, selected, levels, len(fn)


def probe(db, row, arg, ref, expected, status, apps, relation):
    forms = row["source"], row["canonical"]
    left, right = [view(db, sql, arg, ref, expected, apps, relation) for sql in forms]
    require(left == right, ("rendering changed call or argument", row["source"]))
    if status == "00000":
        # Both fixture functions return true. The only outer row with a
        # matching key is i=1, and NATURAL also compares the NULL columns.
        outer = survey.OUTER.index(forms[0].rsplit(") FROM ", 1)[1])
        n = (2, 4, 4, 1, 2, 1, 2, 0)[outer]
        for sql in forms:
            require(db.execute(sql).fetchall() == [(True,)] * n, ("wrong correlated rows", sql))
    return left


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(not prior or digest(prior) == PRIOR, "unexpected correlated predecessor")
    base, pending = baseline()
    inputs, syntax, native, reports, before = [], [], [], [], []
    retained, resolved, by_call = Counter(), Counter(), Counter()
    previous, keep, new, bindings, views, checks = [], [], [], [], [], []
    enriched = Counter()
    with calls.local_cluster(bins) as db, db.transaction(force_rollback=True):
        table, apps, relation = survey.direct.setup(db)
        check_stock(db)
        for schema, ctx, items in batches(table):
            db.execute("SET LOCAL search_path TO " + schema)
            effective, = db.execute("SELECT current_schemas(true)").fetchone()
            require(effective == (["pg_catalog", "public"] if schema == "public" else ["pg_catalog"])
                    and calls.table_snapshot(db) == ctx["tables"][0], ("changed input registry", schema))
            catalog = tmp / f"{schema}.json"
            for offset in range(0, len(items), 112):
                chunk = items[offset:offset+112]
                texts = [item[2] for item in chunk]
                rows = calls.replay(binary, catalog, ctx, texts)
                old = calls.replay(prior, catalog, ctx, texts) if prior else None
                for j, ((call, arg, sql), row) in enumerate(zip(chunk, rows, strict=True)):
                    index = len(inputs)
                    ident = key(ctx, sql)
                    ref = argument(arg, sql)
                    status = state(schema, call, arg, sql)
                    doc = row["static"]
                    source = calls.observe(db, sql)
                    printed = calls.observe(db, row["canonical"])
                    require(source[0] == status, ("lookup or predicate order", sql, status, source))
                    survey.check(sql, source, printed, doc)
                    inputs.append((ident, schema, call, arg, sql))
                    syntax.append((row["ast"], row["canonical"]))
                    native.append(source)
                    reports.append(doc)
                    group = pending.get(index)
                    basic = old_basic(index, call, arg, sql)
                    if old:
                        prev = old[j]["static"]
                        reason, code = survey.check(sql, source, printed, prev)
                        require(old[j]["ast"] == row["ast"] and old[j]["canonical"] == row["canonical"]
                                and (reason == "unsupported") == (group is not None)
                                and (group is None or code == group["reason"])
                                and (group is not None or prev == (basic or doc)),
                                ("changed baseline result or syntax", sql, prev, doc))
                        before.append((ident, reason, code, fingerprint(prev)))
                    witness = trace(schema, call, ref, status)
                    if group is None:
                        retained[status] += 1
                        keep.append(ident)
                        # The old basic SELECT checker emits predicate_type for
                        # 42804. Retain the original report unless a precise
                        # binding proves the same error on both CLI tiers.
                        previous.append(basic or doc)
                        if basic and basic != doc:
                            enriched[status] += 1
                    else:
                        require(group["sqlstate"] == status and group["callee"] == call.partition("(")[0],
                                ("changed deferred group", index, sql, group))
                        resolved[status] += 1
                        by_call[call] += 1
                        new.append(ident)
                        bindings.append(witness)
                    if not basic or basic != doc:
                        verify(row, witness, status)
                    if group or basic:
                        views.append(probe(db, row, arg, ref, witness, status, apps, relation))
                        if group or basic != doc:
                            checks.append((catalog, row))
    size = len(inputs)
    ids = sorted(keep + new)
    sources = len({r[4] for r in inputs})
    require(size == len(ids) == len(set(ids)) == 5376 and sources == 2688
            and fingerprint(ids) == CONTEXTS and fingerprint(inputs) == SOURCES
            and fingerprint(sorted(keep)) == RETAINED_IDS and fingerprint(sorted(new)) == PENDING_IDS,
            "changed correlated call population")
    hashes = fingerprint(native), fingerprint(syntax), fingerprint(bindings), fingerprint(views)
    require(hashes == (NATIVE, SYNTAX, BINDINGS, VIEWS)
            and fingerprint([q for _, q in syntax]) == base["canonicalSha256"],
            ("changed call syntax or native evidence", hashes))
    require(retained == RETAINED and resolved == RESOLVED and by_call == base["deferredByCall"]
            and fingerprint(previous) == RETAINED_REPORTS and (not prior or fingerprint(before) == BEFORE),
            ("changed earlier decisions", retained, resolved, fingerprint(previous), fingerprint(before)))
    require(len(views) == 620 and len(checks) == len(new) + sum(enriched.values()), "missing call checks")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(lambda pair: matrix.tiers(binary, *pair), checks):
            pass
    require(digest(binary) == start and digest(bins / "postgres") == pg and (not prior or digest(prior) == PRIOR)
            and digest(BASE) == BASE_SHA, "changed executable or baseline during replay")
    return dict(serverVersion=160015, postgresSha256=pg, binarySha256=start, priorBinarySha256=PRIOR,
                driverSha256=digest(Path(__file__)), surveyDriverSha256=base["driverSha256"],
                correlatedDriverSha256=base["correlatedDriverSha256"], sharedDriverSha256=base["sharedDriverSha256"],
                matrixDriverSha256=digest(Path(matrix.__file__)), baselineSha256=BASE_SHA,
                contexts=size, distinctSources=sources, contextsSha256=CONTEXTS, sourcesSha256=SOURCES,
                retainedContextsSha256=RETAINED_IDS, resolvedContextsSha256=PENDING_IDS, nativeSha256=NATIVE,
                syntaxSha256=SYNTAX, bindingsSha256=BINDINGS, viewsSha256=VIEWS, priorReportsSha256=BEFORE,
                retainedReportsSha256=RETAINED_REPORTS, reportsSha256=fingerprint(reports),
                priorReasons=REASONS, nativeStates=retained + resolved, retainedStates=retained, resolvedStates=resolved,
                resolvedByCall=by_call, enriched=sum(enriched.values()), enrichedStates=enriched, deferred=0,
                canonicalStateDifferences=0, priorCanonicalStateDifferences=base["canonicalStateDifferences"],
                typedChecks=2*size, nativeChecks=2*size, assuranceChecks=4*len(checks), viewChecks=2*len(views),
                argumentViewChecks=2*sum(not v[2] for v in views), rowChecks=2*resolved["00000"])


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
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "correlated call contexts,", sum(result["resolvedStates"].values()),
          "new decisions,", result["enriched"], "earlier decisions with new binding evidence")
