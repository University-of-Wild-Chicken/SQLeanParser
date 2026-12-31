#!/usr/bin/env python3
"""Check unary calls where a PostgreSQL system column shadows a relation alias.

Prepare and describe each spelling without executing the stock routines.
Inspect stored expressions to check the selected routine or type-name cast.
Keep the earlier routine population separate from the type-only spellings.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import generate_postgresql_row_stock as stock
import generate_postgresql_system_stock as system
import generate_postgresql_visible_candidates as fixed
import generate_postgresql_visible_routines as extra
from audit_visible_row_notation import inventory, observe
from check_assurance_cli import EXE, ROOT
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_row_results_cli import SYSTEM, TYPES as OUTPUTS, verify
from check_visible_stock_row_misses_cli import CONTEXT, check, tiers
from check_visible_table_expressions_cli import table_snapshot

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-row-projections/visible-system-row-calls.json"
BASE_SHA = "bf9ef1c231db1141295c5e637380b8f2ae0a44d9fcae5906cbdc9648f10842bc"
PRIOR = "1c5d4be585e54e21f10d66d9a1a27978ebd56623f087834743bd54e72f0fe204"
SOURCES = "99d22f4518e0b104286c75dbdf9cd60d6fa62e64b17735336da9609b1375b72f"
SYNTAX = "eed98b142ffd72278f8f5d45a2859e2c484695b41982cbf598d6f330a5a43ae8"
BEFORE = "d10ab126c68a2bd28bb94777944222cb4899284209d6984ad34f944a666a4d11"
RETAINED = "60d02c319f7aa515790410255e17fc79b707ee88d81c8f498093f059490a77c1"
PENDING = "2737f094af4bff64709f210254fa217172048b33c9addf7bb6625d5357c3dea7"
NATIVE = "a64cbd2f7bd9bc28352e1bef585f6b221fff781db52e953b22d2b62007bd3953"
REASONS = {"system_column": 11186, "backend_arguments": 12}
TYPE_ONLY = dict(
    sourcesSha256="0fe32c42cd7088bf3da814859df04a6b40fe1677beb6b02f5dee956d20a0ba7b",
    syntaxSha256="b4156081bbe17cce0deee366056d93c93b946b39999cd8703cec40e91aaecb31",
    reportsSha256="ba60793826a7ef7437cf2dde5860038c1539349e2994c9c5535abdeb109022a6",
    nativeSha256="a0c61c6b7a46b58623c2a3f957b3b7b4ffa85d6d9e67798837181eec2aa8c5be",
    nativeStates={"00000": 4, "42883": 2456}, resolvedStates={}, deferred=2460)
TYPES = {"ctid": "tid", "xmin": "xid", "xmax": "xid", "cmin": "cid", "cmax": "cid", "tableoid": "oid"}
RESULTS = OUTPUTS | {19: "name", 1010: "tid[]", 1011: "xid[]", 1012: "cid[]", 1042: "bpchar",
                     1043: "varchar", 1184: "timestamp with time zone"}
SAMPLE = {"abs", "age", "jsonb_pretty", "jsonb_set", "round", "sum", "pg_notify", "unnest", "int4"}
TYPE_SAMPLE = {"tid", "cid", "_int4", "pg_class", "anyelement", "record"}


def closed_names(db, names, routines, casts):
    base, _, _, pseudo = fixed.inventory()
    more = extra.declarations()
    additional = {r.name for r, _ in more}
    closed = ({r.name for r in base} - {n for n, arity in pseudo if arity == 1} - additional)
    closed |= additional - {r.name for r, _ in more if extra.PSEUDO.intersection(r.inputs)}
    # Function notation may bind a type-name cast before considering coercions.
    shared = {n for n, in db.execute("""
        SELECT typname FROM pg_catalog.pg_type
        WHERE typnamespace='pg_catalog'::regnamespace AND typname = ANY(%s)""", (names,))}
    require(len(closed) == 828 and closed <= set(names) and len(shared) == 55 and not shared & closed,
            "changed closed names or type-name collisions")
    require(not any(src in (27, 28, 29) for src, *_ in casts) and any(src == 26 for src, *_ in casts),
            "implicit cast assumptions changed for tid, xid, cid or oid")
    candidates = {(r.name, r.unary()) for r in routines if r.name in closed}
    sensitive = {"tid", "xid", "cid"} | extra.PSEUDO
    require({(n, t) for n, t in candidates if t in sensitive} == {("age", "xid")},
            "exact or polymorphic input changed")
    return closed


def evidence(name, attr, qualified):
    return dict(name=name, inputs=[TYPES[attr]], systemColumn=attr, variadicNotation=False,
                callSchema="pg_catalog" if qualified else None, searchPath=["pg_catalog", "public"])


def programs(names, attrs=("ctid", "xmin", "cmin")):
    for prefix in ("", "pg_catalog."):
        for attr in attrs:
            for name in names:
                sql = f'SELECT {prefix}"{name}"({attr}) AS v FROM public.measurements AS {attr}'
                yield sql, evidence(name, attr, bool(prefix))


def replay(binary, path, context, sources):
    rows = typed(binary, path, sources, context)
    printed = typed(binary, path, [r["canonical"] for r in rows], context)
    for sql, a, b in zip(sources, rows, printed, strict=True):
        require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                and all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("round trip", sql))
    return rows


def probe(db, sql, attr, fact):
    # IS NULL keeps cstring and record results out of the view's row type.
    query, n = re.subn(' AS "?v"? FROM ', ' IS NULL AS v FROM ', sql)
    require(n == 1, sql)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW observed AS " + query)
        tree, = db.execute("""
            SELECT ev_action::pg_catalog.text FROM pg_catalog.pg_rewrite
             WHERE ev_class='pg_temp.observed'::regclass AND rulename='_RETURN'""").fetchone()
    expr = tree.rpartition(":targetList ")[2].partition(" :override")[0]
    variables = re.findall(r":varattno (-?\d+) :vartype (\d+)", expr)
    require(variables == [(str(SYSTEM[attr]), str(fact["argument"]))], (sql, expr))
    if fact["kind"] == "cast":
        if fact["argument"] == fact["result"]:
            require("{NULLTEST :arg {VAR " in expr and ":varcollid 0 " in expr, (sql, expr))
            return None
        require("{NULLTEST :arg {COERCEVIAIO " in expr, (sql, expr))
        (result, coll), = re.findall(r":resulttype (\d+) :resultcollid (\d+)", expr)
        require(int(result) == fact["result"], (sql, expr))
    else:
        if fact["kind"] == "aggregate":
            (oid, result, coll), = re.findall(r":aggfnoid (\d+) :aggtype (\d+) :aggcollid (\d+)", expr)
        else:
            (oid, result, many, coll), = re.findall(
                r":funcid (\d+) :funcresulttype (\d+) :funcretset (true|false) [^{}]*?:funccollid (\d+)", expr)
            require((many == "true") == fact["many"], (sql, expr))
        require((int(oid), int(result)) == (fact["oid"], fact["result"]), (sql, expr))
    if int(coll):
        label, = db.execute("SELECT collname FROM pg_catalog.pg_collation WHERE oid=%s", (int(coll),)).fetchone()
        return label
    return None


def check_call(db, binary, path, row, expected, facts, sample):
    forms = row["source"], row["canonical"]
    report = row["static"]
    name = expected["name"]
    fact = facts.get((name, (system.SYSTEM | {"oid": 26})[expected["inputs"][0]]))
    result = observe(db, forms[0])
    require(result == observe(db, forms[1]), ("native round trip", forms))
    if not fact:
        require(result == ("42883", []) and "visibleSystemCalls" not in report, (forms, result, report))
        check(report, expected)
        if name in sample:
            for form in forms:
                tiers(binary, path, form, report)
        return result

    kind = "function" if fact["kind"] == "scalar" else fact["kind"]
    witness = dict(expected, schema="pg_catalog", kind=kind, stockOid=fact["oid"] or None,
                   inputOid=fact["input"], declaredResultOid=fact["output"], resultOid=fact["result"],
                   variadic=fact["variadic"], returnsSet=fact["many"])
    del witness["variadicNotation"]
    require(report.get("visibleSystemCalls") == [witness], (forms, witness, report))
    if kind in {"hypothetical", "ordered", "window"}:
        require(result == ("42809", []), (forms, result))
        native = dict(sqlstate="42809")
    else:
        require(result == ("00000", [("v", fact["result"])]), (forms, result))
        native = dict(sqlstate="00000", type=RESULTS[fact["result"]])
    for form in forms:
        if result[0] == "00000":
            native["collation"] = probe(db, form, expected["systemColumn"], fact)
        contract = direct(binary, path, form, "contract")
        require(contract == report, (form, report, contract))
        verify("table", "stock", name, (report, contract, direct(binary, path, form, "checked")), native)
    return result


def application_control(db, binary, path, row, name, attr, signature, search):
    # These declarations all return boolean, unlike the stock alternatives.
    installed, inputs, expansion = db.execute("""
        SELECT oid, proargtypes::oid[], provariadic FROM pg_catalog.pg_proc
         WHERE pronamespace='public'::regnamespace AND proname=%s AND prorettype=16""",
        (name,)).fetchone()
    call = evidence(name, attr, False)
    del call["variadicNotation"]
    call.update(searchPath=search if "pg_catalog" in search else ["pg_catalog"] + search,
                schema="public", kind="function", inputOid=expansion or inputs[0],
                declaredInputs=inputs, omittedDefaults=len(inputs)-1, stockOid=None,
                declaredResultOid=16, resultOid=16, returnsSet=False, variadic=bool(expansion))
    report = row["static"]
    require(bool(expansion) == signature.startswith("VARIADIC") and report["status"] == "valid"
            and report["visibleSystemCalls"] == [call] and report["visibleRoutines"] == []
            and report["outputColumns"] == [dict(name="v", type="bool", nullable=True)], (row["source"], report))
    fact = dict(kind="scalar", oid=installed, argument=system.SYSTEM[TYPES[attr]], result=16, many=False)
    for sql in (row["source"], row["canonical"]):
        require(observe(db, sql) == ("00000", [("v", 16)]) and probe(db, sql, attr, fact) is None, sql)
        require(direct(binary, path, sql, "contract") == report
                and direct(binary, path, sql, "checked") == dict(report, status="checked", assurance="executable",
                                                               evidence="checker-acceptance", typePrecision="family"), sql)


def controls(db, binary, path, tables, facts):
    # A real column alias wins over a hidden attribute. A star forces row lookup.
    base = ["CREATE FUNCTION public.abs(integer) RETURNS integer LANGUAGE SQL AS $$ SELECT 1 $$",
            "CREATE FUNCTION public.abs(public.measurements) RETURNS text LANGUAGE SQL AS $$ SELECT 'x'::text $$"]
    cases = [
        ("ctid", "abs(ctid)", None, "invalid"),
        ("m", "abs(m.ctid)", None, "invalid"),
        ("xmax", "abs(xmax.xmax)", None, "invalid"),
        ("cmax", "abs(cmax)", None, "invalid"),
        ("ctid", "abs(ctid.*)", 25, "valid"),
        ("ctid(ctid)", "abs(ctid)", 23, "valid"),
        ("tableoid", "abs(tableoid)", None, "invalid"),
        ("ctid", "public.abs(ctid)", None, "invalid"),
        ("ctid", "tid(ctid)", 27, "valid"),
        ("ctid", "text(ctid)", 25, "valid"),
        ("ctid", "quote_literal(ctid)", 25, "valid"),
        ("xmin", "age(xmin)", 23, "valid"),
    ]
    for ddl in base:
        db.execute(ddl)
    counts = Counter()
    checked = viewed = 0
    for signature, attr in [(None, None), ("tid", "ctid"), ("cid", "cmin"), ("xid, integer DEFAULT 1", "xmin"),
                            ("VARIADIC tid[]", "ctid"), ("anyelement", "ctid"), ("anycompatible", "xmin")]:
        with db.transaction(force_rollback=True):
            definitions, batch = base, cases
            if signature:
                ddl = f"CREATE FUNCTION public.abs({signature}) RETURNS boolean LANGUAGE SQL AS $$ SELECT true $$"
                db.execute(ddl)
                definitions, batch = base + [ddl], [(attr, f"abs({attr})", 16, "valid")]
                if signature == "tid":
                    batch.append(("ctid", "pg_catalog.abs(ctid)", None, "invalid"))
            context = dict(tables=tables, routineRegistry=dict(searchPath=["public"], definitions=definitions))
            sources = [f"SELECT {expr} AS v FROM public.measurements AS {alias}" for alias, expr, _, _ in batch]
            rows = replay(binary, path, context, sources)
            for sql, (alias, expr, oid, status), row in zip(sources, batch, rows, strict=True):
                expected = ("00000", [("v", oid)]) if oid else ("42883", [])
                report = row["static"]
                require(report["status"] == status, (sql, report))
                if signature and oid == 16:
                    application_control(db, binary, path, row, "abs", attr, signature, ["public"])
                    checked += 4
                    viewed += 2
                elif status == "invalid" or (status == "valid" and not expr.startswith("abs(")):
                    key = "ctid" if alias == "m" else alias
                    name = expr.partition("(")[0].split(".")[-1]
                    call = evidence(name, key, expr.startswith("pg_catalog."))
                    if expr.startswith("public."):
                        call["callSchema"] = "public"
                    require(check_call(db, binary, path, row, call, facts, {"abs"}) == expected, sql)
                    checked += 4
                    if status == "valid":
                        viewed += 2
                else:
                    require(not {"visibleMissing", "visibleSystemCalls"}.intersection(report), (sql, report))
                    if status == "valid":
                        require(report["outputColumns"][0]["type"] == {25: "text", 23: "int32"}[oid], report)
                    for form in (sql, row["canonical"]):
                        require(observe(db, form) == expected, (form, expected))
                counts[status] += 1
    return dict(counts, nativeChecks=2 * sum(counts.values()), typedChecks=2 * sum(counts.values()),
                assuranceChecks=checked, viewChecks=viewed)


def shadowing(db, binary, path, tables, facts):
    # A named composite can mask a cast target. An exact application
    # routine takes precedence over function-style casting on either path.
    invalid = valid = 0
    for name in ("text", "tid"):
        for relation in (True, False):
            with db.transaction(force_rollback=True):
                if relation:
                    db.execute(f"CREATE TABLE public.{name} (i integer)")
                    catalog = tables + [dict(tables[0], name=name, columns=tables[0]["columns"][:1])]
                    definitions = []
                else:
                    ddl = f"CREATE FUNCTION public.{name}(tid) RETURNS boolean LANGUAGE SQL AS $$ SELECT true $$"
                    db.execute(ddl)
                    catalog, definitions = tables, [ddl]
                for search in (["public"], ["public", "pg_catalog"]):
                    db.execute("SET LOCAL search_path TO " + ", ".join(search))
                    registry = dict(searchPath=search, definitions=definitions)
                    context = dict(tables=catalog, routineRegistry=registry)
                    sources = [f"SELECT {p}{name}(ctid) AS v FROM public.measurements AS ctid"
                               for p in ("", "pg_catalog.")]
                    for explicit, row in enumerate(replay(binary, path, context, sources)):
                        if explicit or (relation and "pg_catalog" not in search):
                            call = evidence(name, "ctid", bool(explicit))
                            if "pg_catalog" in search:
                                call["searchPath"] = search
                            check_call(db, binary, path, row, call, facts, set())
                            valid += 1
                        elif relation:
                            call = dict(evidence(name, "ctid", False), searchPath=search)
                            check(row["static"], call)
                            for sql in (row["source"], row["canonical"]):
                                require(observe(db, sql) == ("42883", []), sql)
                                tiers(binary, path, sql, row["static"])
                            invalid += 1
                        else:
                            application_control(db, binary, path, row, name, "ctid", "tid", search)
                            valid += 1
    total = invalid + valid
    return dict(contexts=total, valid=valid, invalid=invalid, deferredStates={}, typedChecks=2 * total,
                nativeChecks=2 * total, assuranceChecks=4 * total, viewChecks=2 * valid)


def qualified(db, binary, path, context, facts):
    # m.attr exercises qualified column lookup without the shadowing in programs().
    cases = [("cid", "cmin"), ("max", "ctid"), ("array_agg", "cmax"),
             ("pg_get_multixact_members", "xmin"), ("pg_xact_commit_timestamp_origin", "xmax"),
             ("age", "ctid"), ("hashtid", "cmin"), ("first_value", "xmax"),
             ("mode", "ctid"), ("dense_rank", "cmin")]
    sources = [f"SELECT pg_catalog.{n}(m.{a}) AS v FROM public.measurements AS m" for n, a in cases]
    rows = replay(binary, path, context, sources)
    states = Counter()
    for (name, attr), row in zip(cases, rows, strict=True):
        result = check_call(db, binary, path, row, evidence(name, attr, True), facts, {name})
        states[result[0]] += 1
    require(states == {"00000": 5, "42809": 3, "42883": 2}, states)
    return dict(contexts=len(cases), states=states, statements=sources, typedChecks=2 * len(cases),
                nativeChecks=2 * len(cases), assuranceChecks=4 * len(cases), viewChecks=2 * states["00000"])


def sweep(db, binary, path, prior, context, facts, names, sample, base, closed, attrs=("ctid", "xmin", "cmin")):
    items = list(programs(names, attrs))
    sources = [sql for sql, _ in items]
    require(fingerprint(sources) == base["sourcesSha256"] and sample <= set(names), "changed system calls")
    syntax, reports, native, before, retained, pending = [], [], [], [], [], []
    retained_states, resolved = Counter(), Counter()
    assurance = 0
    for i in range(0, len(items), len(names)):
        batch = sources[i:i + len(names)]
        rows = replay(binary, path, context, batch)
        if prior:
            old = replay(prior, path, context, batch)
            for a, b in zip(old, rows, strict=True):
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], a["source"])
                before.append(a["static"])
        for j, ((sql, expected), row) in enumerate(zip(items[i:i + len(names)], rows, strict=True), start=i):
            result = check_call(db, binary, path, row, expected, facts, sample)
            name = expected["name"]
            syntax.append(fingerprint([row["ast"], row["canonical"]]))
            reports.append(row["static"])
            native.append(result)
            if result[0] != "42883" or name in sample:
                assurance += 4
            # Reconstruct the preceding rule independently of the new decisions.
            if name in closed and (name, expected["inputs"][0]) != ("age", "xid"):
                retained_states[result[0]] += 1
                retained.append(row["static"])
                if prior:
                    require(before[j] == row["static"], ("changed previous decision", sql))
            else:
                resolved[result[0]] += 1
                if prior:
                    pending.append(before[j])
    states = Counter(state for state, _ in native)
    require(fingerprint(syntax) == base["syntaxSha256"] and fingerprint(native) == base["nativeSha256"]
            and states == base["nativeStates"], "syntax or native result drift")
    require(retained_states == base["resolvedStates"] and sum(resolved.values()) == base["deferred"]
            and (not closed or fingerprint(retained) == base.get("retainedReportsSha256", RETAINED)),
            "prior population changed")
    reasons = base.get("priorReasons", REASONS) if closed else {"system_column": base["deferred"]}
    if prior:
        require(fingerprint(before) == base["reportsSha256"] and all(r["status"] == "unsupported" for r in pending)
                and Counter(r["diagnostic"]["code"] for r in pending) == reasons
                and (not closed or fingerprint(pending) == base.get("pendingReportsSha256", PENDING)), "prior decisions")
    total = len(sources)
    return dict(names=len(names), contexts=total, priorReasons=reasons, resolvedStates=resolved,
                retainedStates=retained_states, deferred=0, nativeStates=states, sourcesSha256=base["sourcesSha256"],
                syntaxSha256=base["syntaxSha256"], nativeSha256=base["nativeSha256"], reportsSha256=fingerprint(reports),
                priorReportsSha256=base["reportsSha256"], retainedReportsSha256=fingerprint(retained),
                typedChecks=2 * total, nativeChecks=2 * total, assuranceChecks=assurance,
                viewChecks=2 * states["00000"], sample=sorted(sample))


def run(binary, bins, path, prior=None):
    start = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "unexpected prior binary")
    require(digest(BASE) == BASE_SHA, "unexpected prior system-call report")
    base = json.loads(BASE.read_bytes())
    require(base["binarySha256"] == PRIOR and base["reportsSha256"] == BEFORE
            and base["syntaxSha256"] == SYNTAX and base["sourcesSha256"] == SOURCES
            and base["nativeSha256"] == NATIVE, "inconsistent baseline")
    routines, _, _ = stock.inventory()
    facts = system.inventory()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        db.execute("SET LOCAL search_path TO public")
        require(db.info.server_version == 160015 and db.execute("""
            SELECT current_schemas(true), count(*) FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace
        """).fetchone() == (["pg_catalog", "public"], 0), "expected fresh PostgreSQL 16.15")
        system.validate_catalog(db)
        names = inventory(db)
        type_names = sorted(set(system.spellings(db)) - set(names))
        _, _, casts = stock.validate_row(db)
        context = dict(tables=[table_snapshot(db)], routineRegistry=dict(searchPath=["public"], definitions=[]))
        require(context == base["context"] and fingerprint(context) == CONTEXT, "unexpected context")
        closed = closed_names(db, names, routines, casts)
        # The historical report's priorReasons described its own predecessor.
        main = sweep(db, binary, path, prior, context, facts, names, SAMPLE, dict(base, priorReasons=REASONS), closed)
        extra_types = sweep(db, binary, path, prior, context, facts, type_names, TYPE_SAMPLE, TYPE_ONLY, set())
        columns = qualified(db, binary, path, context, facts)
        shadows = shadowing(db, binary, path, context["tables"], facts)
        guards = controls(db, binary, path, context["tables"], facts)
    require(digest(binary) == start and (not prior or digest(prior) == PRIOR), "binary changed")
    return dict(main, serverVersion=160015, driverSha256=digest(Path(__file__)), postgresSha256=digest(bins / "postgres"),
                binarySha256=start, priorBinarySha256=PRIOR, baselineSha256=BASE_SHA, context=context,
                closedNames=len(closed), inventorySha256=fingerprint(list(facts.values())),
                typeOnly=extra_types, controls=guards, qualifiedControls=columns, shadowControls=shadows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args.binary, args.local_bin, Path(tmp) / "context.json", args.prior_binary)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["contexts"], "routine-name calls and", report["typeOnly"]["contexts"], "type-only calls")
