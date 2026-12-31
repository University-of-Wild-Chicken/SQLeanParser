#!/usr/bin/env python3
"""Verify the system-column overload survey with PostgreSQL 16.15.

Every application declaration returns boolean. Stock matches in this
inventory never do. Use the native result to identify the expected
signature and check the actual selected OID in each stored expression.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_visible_system_applications as survey
import check_visible_system_row_calls_cli as calls
import generate_postgresql_oid_stock as oid
import generate_postgresql_system_stock as system
from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_parameters_cli import direct
from check_visible_scalar_catalog_cli import PROFILE

BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-29-system-arguments/system-applications.json"
BASE_SHA = "75deaa55865fbbe5bc02471babe1895ca35c457f9d27d92232bbb2c6e363e6c6"
PRIOR = "0ca80eedda6a3e8b31d909ea5854b6da95c4873fe364d9af3a44cf27b91f2e30"
RETAINED = "9b6bdd8886906e7bd1813469a56c195eb5ff98b9793a25e4d674f380e67735f8"
PENDING = "fcee959b062c9991bb4954cb6cf392355ca55a0b83027f79dfea24b40207f576"
SYNTAX = "feb8fb98acc5223bff3239d058ca22fcc3ef08498e00bc35242fd51165eef74b"
BINDINGS = "ddae2343e3128d04e5db63ffd6d007e166676f6a933da08cfa6c317f466d4f46"
OUTPUTS = "4e37cff729713b13a00a216dbd0b61b94fb29908a8c70afe6d490104e368d794"
ATTR_TYPES = system.SYSTEM | {"oid": 26}
DECLARED = {"tid": [27], "xid": [28], "cid": [29], "oid": [26], "regclass": [2205], "integer": [23],
            "xid, integer DEFAULT 1": [28, 23], "VARIADIC tid[]": [1010], "anyelement": [2283], "anycompatible": [5077]}


def definitions(signature):
    return [f"CREATE FUNCTION public.{name}({signature}) RETURNS boolean LANGUAGE SQL AS $$ SELECT true $$"
            for name in survey.NAMES]


def programs():
    for name in survey.NAMES:
        for attr in calls.TYPES:
            for schema in (None, "pg_catalog", "public"):
                prefix = schema + "." if schema else ""
                yield name, attr, schema, f"SELECT {prefix}{name}(m.{attr}) AS v FROM public.measurements AS m"


def retained(signature, attr, schema):
    # The old registry rejected several declaration types before lookup.
    # With a supported registry it excluded disjoint concrete overloads.
    if signature in ("cid", "regclass", "anyelement", "anycompatible") or schema == "public":
        return False
    if schema == "pg_catalog":
        return True
    if signature in ("xid", "xid, integer DEFAULT 1"):
        return calls.TYPES[attr] in ("tid", "cid")
    return signature in ("oid", "integer") and attr != "tableoid"


@cache
def stock():
    return system.inventory() | oid.inventory()


def binding(signature, search, name, attr, schema, native):
    state, fields = native
    actual = calls.TYPES[attr]
    common = dict(name=name, inputs=[actual], systemColumn=attr, callSchema=schema,
                  searchPath=search if "pg_catalog" in search else ["pg_catalog"] + search)
    if state == "42883":
        return dict(visibleMissing=dict(common, variadicNotation=False))
    declared = DECLARED[signature]
    variadic = signature == "VARIADIC tid[]"
    formal = 27 if variadic else declared[0]
    if state == "42725":
        require(schema is None, (name, attr, schema))
        inputs = sorted([formal, stock()[name, ATTR_TYPES[actual]]["input"]])
        return dict(visibleAmbiguity=dict(common, variadicNotation=False, candidates=2, candidateInputOids=inputs))
    require(state == "00000" and len(fields) == 1, native)
    if fields[0][1] == 16:
        witness = dict(common, schema="public", kind="function", stockOid=None, inputOid=formal,
                       declaredInputs=declared, omittedDefaults=len(declared) - 1,
                       declaredResultOid=16, resultOid=16, variadic=variadic, returnsSet=False)
    else:
        fact = stock()[name, ATTR_TYPES[actual]]
        witness = dict(common, schema="pg_catalog", kind="cast" if fact["kind"] == "cast" else "function",
                       stockOid=fact["oid"] or None, inputOid=fact["input"], declaredResultOid=fact["output"],
                       resultOid=fact["result"], variadic=fact["variadic"], returnsSet=fact["many"])
    return dict(visibleSystemCalls=[witness])


def install(db, signature, ddl):
    for stmt in ddl:
        db.execute(stmt)
    apps = {}
    for name, proc, inputs, defaults, variadic, result in db.execute("""
            SELECT proname, oid, proargtypes::oid[], pronargdefaults, provariadic, prorettype
              FROM pg_catalog.pg_proc WHERE pronamespace='public'::regnamespace AND prokind='f'"""):
        require(inputs == DECLARED[signature] and defaults == len(inputs) - 1 and result == 16
                and variadic == (27 if signature == "VARIADIC tid[]" else 0), (signature, name))
        apps[name] = proc
    require(set(apps) == set(survey.NAMES), apps)
    return apps


def observe(db, forms, apps, name, attr):
    native = calls.observe(db, forms[0])
    require(calls.observe(db, forms[1]) == native, ("native round trip", forms))
    state, fields = native
    if state != "00000":
        return native, None
    argument = ATTR_TYPES[calls.TYPES[attr]]
    if fields == [("v", 16)]:
        fact = dict(kind="scalar", oid=apps[name], argument=argument, result=16, many=False)
    else:
        fact = stock()[name, argument]
        require(fields == [("v", fact["result"])], (forms, fields))
    left, right = [calls.probe(db, form, attr, fact) for form in forms]
    require(left == right, ("collation drift", forms))
    return native, left


def verify(row, native, collation, witness):
    report = row["static"]
    state, fields = native
    evidence = {k: v for k, v in report.items() if k.startswith("visible")}
    require(report["profile"] == PROFILE and report["assurance"] == "declarative"
            and report.get("externalConditions") and evidence == dict(witness, visibleRoutines=[]),
            (row["source"], witness, report))
    if state == "00000":
        label = ({16: "bool"} | calls.RESULTS)[fields[0][1]]
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["catalogUnchanged"] and report["typePrecision"] == "exact"
                and report["outputColumns"] == [dict(name="v", type=label, nullable=True)]
                and report["outputCollations"] == [collation] and "diagnostic" not in report,
                (row["source"], native, report))
    else:
        require(report["status"] == "invalid" and report["evidence"] == "none"
                and report["diagnostic"]["code"] == "postgresql." + state
                and "outputColumns" not in report and "outputCollations" not in report,
                (row["source"], native, report))


def tiers(binary, path, row):
    report = row["static"]
    if report["status"] == "valid":
        checked = dict(report, assurance="executable", status="checked", evidence="checker-acceptance",
                       typePrecision="family")
    else:
        checked = dict(report, assurance="executable", status="rejected")
    for sql in (row["source"], row["canonical"]):
        require(direct(binary, path, sql, "contract") == report
                and direct(binary, path, sql, "checked") == checked, ("assurance mismatch", sql, path))


def record(signature, search, row, native):
    report = row["static"]
    return (signature, search, row["source"], native, report["status"],
            report.get("diagnostic", {}).get("code"), fingerprint(report))


def run(binary, bins, tmp, prior, jobs):
    start, pg = digest(binary), digest(bins / "postgres")
    require(digest(BASE) == BASE_SHA and (not prior or digest(prior) == PRIOR), "unexpected predecessor")
    base = json.loads(BASE.read_bytes())
    require(base["binarySha256"] == PRIOR and base["driverSha256"] == digest(Path(survey.__file__))
            and base["nativeSha256"] == survey.NATIVE and base["sourcesSha256"] == survey.SOURCES,
            "changed system application audit")
    items = list(programs())
    sources = [r[-1] for r in items]
    require(len(set(sources)) == len(sources) == base["distinctSources"], "source inventory")
    contexts, before, pending, records, kept, bindings, outcomes, checks = [], [], [], [], [], [], [], []
    resolved, unchanged, selected = Counter(), Counter(), Counter()
    with local_cluster(bins) as db, db.transaction(force_rollback=True):
        system.validate_catalog(db)
        db.execute("CREATE TABLE public.measurements(i integer, flag boolean, label text, n smallint)")
        table = calls.table_snapshot(db)
        for sig in survey.SIGNATURES:
            with db.transaction(force_rollback=True):
                ddl = definitions(sig)
                apps = install(db, sig, ddl)
                for search in survey.PATHS:
                    db.execute("SET LOCAL search_path TO " + ", ".join(search))
                    effective, = db.execute("SELECT current_schemas(true)").fetchone()
                    require(effective == (search if "pg_catalog" in search else ["pg_catalog"] + search), effective)
                    context = dict(tables=[table], routineRegistry=dict(searchPath=search, definitions=ddl))
                    contexts.append(context)
                    path = tmp / f"schema-{len(contexts)}.json"
                    old = calls.replay(prior, path, context, sources) if prior else None
                    rows = calls.replay(binary, path, context, sources)
                    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "changed syntax")
                    for i, ((name, attr, schema, sql), row) in enumerate(zip(items, rows, strict=True)):
                        native, coll = observe(db, (sql, row["canonical"]), apps, name, attr)
                        witness = binding(sig, search, name, attr, schema, native)
                        verify(row, native, coll, witness)
                        bindings.append(witness)
                        outcomes.append((native, coll))
                        checks.append((path, row))
                        records.append(record(sig, search, row, native))
                        if old:
                            require(old[i]["ast"] == row["ast"] and old[i]["canonical"] == row["canonical"],
                                    ("changed prior syntax", sql))
                            before.append(record(sig, search, old[i], native))
                        if retained(sig, attr, schema):
                            if old:
                                require(before[-1] == records[-1], ("changed retained decision", sig, search, sql))
                            kept.append(records[-1])
                            unchanged[native[0]] += 1
                        else:
                            if old:
                                require(before[-1][4] == "unsupported", ("expected deferral", sig, search, sql))
                                pending.append(before[-1])
                            resolved[native[0]] += 1
                        if native[0] == "00000":
                            entry, = witness["visibleSystemCalls"]
                            selected[entry["schema"] + "/" + entry["kind"]] += 1
    require(len(records) == base["contexts"] and fingerprint(contexts) == base["contextsSha256"]
            and fingerprint([r[:3] for r in records]) == survey.SOURCES
            and fingerprint([r[3] for r in records]) == survey.NATIVE
            and fingerprint(bindings) == BINDINGS and fingerprint(outcomes) == OUTPUTS, "native or context drift")
    require(unchanged == base["decidedStates"] and fingerprint(kept) == RETAINED
            and resolved == base["deferredStates"], "changed partition or previous decisions")
    if prior:
        require(fingerprint(before) == base["reportsSha256"] and fingerprint(pending) == PENDING
                and Counter(r[5] for r in pending) == base["reasons"], "changed previous reports")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for result in pool.map(lambda pair: tiers(binary, *pair), checks):
            pass
    require(digest(binary) == start and digest(bins / "postgres") == pg and (not prior or digest(prior) == PRIOR),
            "executable changed")
    total = len(records)
    return dict(serverVersion=160015, binarySha256=start, postgresSha256=pg, priorBinarySha256=PRIOR,
                baselineSha256=BASE_SHA, driverSha256=digest(Path(__file__)), sharedDriverSha256=digest(Path(calls.__file__)),
                sourcesSha256=survey.SOURCES, nativeSha256=survey.NATIVE, nativeOutputsSha256=OUTPUTS,
                syntaxSha256=SYNTAX, bindingsSha256=BINDINGS, contextsSha256=base["contextsSha256"],
                priorReportsSha256=base["reportsSha256"], retainedReportsSha256=RETAINED,
                pendingReportsSha256=PENDING, reportsSha256=fingerprint(records),
                contexts=total, distinctSources=len(sources), deferred=0, priorReasons=base["reasons"],
                nativeStates=resolved + unchanged, retainedStates=unchanged, resolvedStates=resolved,
                selected=selected, typedChecks=2*total, nativeChecks=2*total,
                viewChecks=2*sum(selected.values()), assuranceChecks=4*total)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args.binary, args.local_bin, Path(tmp), args.prior_binary, args.jobs)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(result["contexts"], "system application contexts", result["resolvedStates"], "new", result["retainedStates"], "retained")
