#!/usr/bin/env python3
"""Compare jsonb_delete overloads and execution boundaries with PostgreSQL 16.15.

Each expression has eight uses. Observe overload OIDs in the analyzed query,
then compare function values or execution errors with the direct expression.
Only analysis errors are evidence for rejecting a static contract.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import audit_json_utilities as audit
import check_array_dimensions_cli as arrays
import check_range_literal_bodies_cli as bodies
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

PRIOR = "32ae5e0166adc32e94c724b2de42935919a929ea04b1394485ff7d846a28b1b0"
SOURCES = "0438f049a516988f9a7692108078f47b0c087a3bc606a1393a58de0e0808a56a"
RENDERED = "288a0088b403c4f6e0ca756f0df401eebd4f0d4cb2afe4a3ecb5981b44c83c3a"
SYNTAX = "a10a4e00c313cf547216bf0611354bff820f9208f5dd1866a77454951573b271"
NATIVE = "3ee75e4e057a89cde6c5cbc7b0c54b98a158fd2d3f45ad0b5e734feb57c29783"
# Full prior reports and the components to retain across this change.
BEFORE = {
    ("fresh", "source"): (
        "c80e5e5e81b51e9796b07dfd37cbc7252f8403087e29d7829bcfb252eecca208",
        "9392254ab2dda8860320d876817249a6a94995a94a1733673695436fcf371d52",
    ),
    ("fresh", "canonical"): (
        "5cbcdcd2e5750115a813e0e09a161cc4026d9fda932fac8521c14d2fb92c175f",
        "ddfc1a088b69a0fc6d21c45b5979f6d7a760e155d29e46d6e3ba017dffcb4292",
    ),
    ("explicit", "source"): (
        "b03aa00a3022aa82fcfc32bf47c81a6d9bee321fe70b5b2f4806d5a103b713fa",
        "88a2840d8844ca5405ada98aa28c0b462216b9b140e00d3b1caaf6156ed6676d",
    ),
    ("explicit", "canonical"): (
        "31590879d0aac5062a642fc6dcb8799cb30f2d5739378e7bf6449a2578920f41",
        "708c3ed42a5467733c5d1d65d31bfdefa2c15e0556bfcbade2f020010a7a887d",
    ),
}
CHECKED_BEFORE = {
    "fresh": "72618bba17b19d73967e7f53844bc84c9f86fc350e4b091aeebe81f53b548319",
    "explicit": "fdc25307f27a5db94446de46ef62fcf7abe7d66536d5bc7011c1e8ba53cb9bed",
}


def arguments():
    obj = audit.OBJECT
    arr = """'["a","c","a","b"]'::jsonb"""
    for key in ("'a'", "'a'::varchar", "'a'::char", "'0'", "'{a,c}'", "NULL", "NULL::text"):
        yield "key", f"{obj}, {key}"
    for index in ("0", "1::integer", "2::smallint", "-1", "100", "NULL::integer", "NULL::smallint"):
        yield "index", f"{arr}, {index}"
    for key in ("'a'", "'a'::text", "'0'", "NULL", "'a','b'"):
        yield "array", f"{arr}, {key}"
    for keys in ("'a', 'c'", "'a'::text, 'c'::varchar", "'a'::varchar, 'c'::char", "'a', 'c', 'b'",
                 "'a', NULL", "NULL, 'c'::text", "NULL, NULL"):
        yield "list", f"{obj}, {keys}"
    # An untyped string can select the fixed text overload even with the
    # VARIADIC marker. A typed text[] selects the packed overload.
    for keys in ("ARRAY['c','a']", "ARRAY['a'::varchar]", "ARRAY['c'::char]", "'{a,c}'", "'{a,c}'::text[]",
                 "ARRAY[]::text[]", "'{}'", "NULL", "NULL::text[]", "ARRAY['a',NULL]", "ARRAY[NULL,NULL]",
                 "ARRAY[['a','c'],['b','d']]"):
        yield "packed", f"{obj}, VARIADIC {keys}"
    for args in ("NULL, 'a'", "NULL, 1", "NULL, VARIADIC ARRAY['k']", "'{}', 'a'", "'[1,2]', 0",
                 "'{}', 'a', 'c'", "'{}', VARIADIC '{x}'"):
        yield "context", args
    for keys in ("ARRAY['a']", "ARRAY['a'::varchar]", "ARRAY[1]", "'{a,c}'::text[]", "NULL::text[]"):
        yield "ordinary-array", f"{obj}, {keys}"
    for keys in ("ARRAY[1]", "1", "'a'::text", "'{a}'::varchar", "NULL::integer[]"):
        yield "variadic", f"{obj}, VARIADIC {keys}"
    for args in ("", obj, f"{obj}, 'a', VARIADIC ARRAY['c']", f"{obj}, 'a', 1", f"{obj}, 1, 2",
                 f"{obj}, true", f"{arr}, 0::bigint", f"{arr}, 0::numeric", f"{arr}, 0::real",
                 "'{}'::json, 'k'", "'{}'::text, 0", "1, 'a'", "'bad', true"):
        yield "signature", args
    for args in ("'bad', 'k'", "'bad', 0", "'bad', 'k', 'l'", "'bad', VARIADIC '{k}'",
                 f"{obj}, VARIADIC 'a'", f"{obj}, VARIADIC '{{a,'"):
        yield "literal", args
    for args in ("'bad'::jsonb, 'k'", "'bad'::jsonb, false", f"{arr}, 'x'::integer",
                 f"{obj}, VARIADIC '{{a,'::text[]", f"{arr}, '32768'::smallint"):
        yield "cast", args
    for key in ("0::int4", "1::int2", "VARIADIC 0", "VARIADIC 1::smallint",
                "VARIADIC NULL::integer", "VARIADIC '0'"):
        yield "position", f"{arr}, {key}"
    for args in ("VARIADIC ARRAY['x']", "'{}', VARIADIC true", "'bad', VARIADIC ARRAY[1]",
                 "'{}', 'a', VARIADIC 'b'", "'{}', VARIADIC 0::bigint"):
        yield "wrong", args
    for args in ("'{}'::jsonb, 1", "'{}', 0::smallint", "'1'::jsonb, 'k'", "'true', 0", "'false', 'a', 'b'",
                 "'null', VARIADIC ARRAY['a']"):
        yield "runtime", args


def expressions():
    for _, value in audit.expressions():
        if value.startswith("jsonb_delete("):
            yield "audit", value
    for i, (group, args) in enumerate(arguments()):
        prefix = "pg_catalog." if i % 3 == 1 else ""
        yield group, f"{prefix}jsonb_delete({args})"


def cases():
    for group, value in expressions():
        for kind, sql in arrays.programs("jsonb", value):
            yield group, value, kind, sql


def select(db, sql):
    import psycopg
    state, fields = describe(db, sql)
    require(fields == ([("v", 3802)] if state == "00000" else []), (sql, state, fields))
    if state != "00000":
        return state, None, None, None
    # EXPLAIN can fold the function and trigger a runtime error. The stored
    # view exposes the resolved function before planning or execution.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW d AS " + sql)
        tree, = db.execute("SELECT ev_action::text FROM pg_rewrite WHERE ev_class='pg_temp.d'::regclass").fetchone()
        oid, = [int(x) for x in re.findall(r":funcid (\d+)", tree) if int(x) in (3302,3303,3343)]
    try:
        with db.transaction(force_rollback=True):
            result, = db.execute("SELECT v::text FROM (" + sql.removesuffix(";") + ") AS q").fetchone()
        return state, oid, "00000", result
    except psycopg.Error as error:
        require(error.sqlstate, str(error))
        return state, oid, error.sqlstate, None


def routine(db, kind, sql):
    """Record CREATE or DO, first call and function value independently."""
    import psycopg
    created = False
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            if kind == "do":
                return "00000", None, None
            created = True
            if kind.endswith("procedure"):
                db.execute("CALL public.f()")
                return "00000", "00000", None
            result, = db.execute("SELECT public.f()::text").fetchone()
            return "00000", "00000", result
    except psycopg.Error as error:
        require(error.sqlstate, (sql, error))
        return ("00000", error.sqlstate, None) if created else (error.sqlstate, None, None)


def expected_routine(kind, selection):
    state, _, execution, value = selection
    if kind == "do":
        return execution or state, None, None
    if state != "00000":
        return ("00000", state, None) if kind.startswith("plpgsql") else (state, None, None)
    return state, execution, None if kind.endswith("procedure") else value


def oracle(bins, items, rendered):
    selections, routines = {}, []
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "unexpected PostgreSQL settings")
        catalog = db.execute("""SELECT oid, proargtypes::text, provariadic, proisstrict, prorettype
          FROM pg_proc WHERE proname='jsonb_delete' AND pronamespace='pg_catalog'::regnamespace
          ORDER BY oid""").fetchall()
        require(catalog == [(3302, "3802 25", 0, True, 3802), (3303, "3802 23", 0, True, 3802),
                            (3343, "3802 1009", 25, True, 3802)], catalog)
        for (_, expr, kind, sql), canonical in zip(items, rendered, strict=True):
            if kind == "select":
                observed = select(db, sql)
                require(select(db, canonical) == observed, (sql, canonical, observed))
                selections[expr] = observed
            else:
                expected = expected_routine(kind, selections[expr])
                for form in (sql, canonical):
                    observed = routine(db, kind, form)
                    require(observed == expected, (form, expected, observed))
                routines.append(observed)
    return catalog, selections, routines


# The source fingerprint fixes these zero-based positions. Only these SELECTs
# had complete catalog decisions. All seven uses in routine bodies deferred.
CATALOG = {value for i, (_, value) in enumerate(expressions())
           if i in (0, 4, 5, 8, 9, 12, 15, 16, 19, 20, 21, 53, 95, 97)}


def history(group, value, kind):
    if group == "cast":
        return "unchanged"
    if kind == "select" and value in CATALOG:
        return "catalog"
    return "pg_scalar_operands" if "VARIADIC" in value else "function_signature"


def preserved(items, reports):
    kept = []
    for (group, value, kind, _), doc in zip(items, reports, strict=True):
        previous = history(group, value, kind)
        if previous == "unchanged":
            kept.append(doc)
        elif previous == "catalog":
            kept.append((doc["status"], doc.get("outputColumns"), doc.get("diagnostic", {}).get("code")))
        elif kind.startswith("plpgsql"):
            kept.append({k: v for k, v in doc.items() if k != "bodyAssurance"})
        elif kind == "do":
            kept.append(doc["inlineCompilation"])
    return fingerprint(kept)


def previous_checked(mode, group, value):
    if group == "cast" and "VARIADIC" in value and mode == "fresh":
        return "postgresql.22P02"
    if value in CATALOG:
        return "postgresql.42883" if group == "ordinary-array" else "checked"
    return "expanded.rejected"


def outcome(report):
    return report.get("diagnostic", {}).get("code", report["status"])


def verify_prior(binary, path, schema, mode, spelling, items, forms):
    rows = typed(binary, path, forms, schema)
    reports = [r["static"] for r in rows]
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "prior syntax changed")
    require((fingerprint(reports), preserved(items, reports)) == BEFORE[mode, spelling],
            (mode, spelling, "prior jsonb_delete reports changed"))
    checked = []
    for (group, value, kind, sql), row, old in zip(items, rows, reports, strict=True):
        previous = history(group, value, kind)
        if previous == "catalog":
            require(old.get("externalConditions") and old["status"] in ("valid", "invalid"), (sql, old))
        elif previous != "unchanged":
            result = old["bodyAssurance"] if kind.startswith("plpgsql") else old
            require(result["status"] == "unsupported" and result["diagnostic"]["code"] == previous, (sql, result))
        if kind == "select":
            report = assurance(binary, row["source"], "checked", path if schema else None)
            require(outcome(report) == previous_checked(mode, group, value), (mode, sql, report))
            checked.append(report)
    require(fingerprint(checked) == CHECKED_BEFORE[mode], (mode, spelling, "prior checked reports changed"))


def check_batch(binary, path, mode, spelling, items, rows, selections):
    reports = [r["static"] for r in rows]
    stages, changes, reasons, checked_changes = Counter(), Counter(), Counter(), Counter()
    checked = []
    for (group, value, kind, _), row, doc in zip(items, rows, reports, strict=True):
        state = selections[value][0]
        sql = row["source"]
        body = kind.startswith("plpgsql")
        # PL/pgSQL registers before planning the statement. The live checks
        # above already verified that registration and all execution states.
        # Compare the static expression only to Parse and Describe.
        if body:
            bodies.check(kind, row, ("00000", state), mode)
        elif kind == "do":
            bodies.check(kind, row, (state, None), mode)
        else:
            bodies.decision(doc, state, sql)
        if kind == "select":
            if state == "00000":
                require(doc["outputColumns"] == [dict(name="v", type="jsonb", nullable=True)]
                        and doc["typePrecision"] == "exact" and doc["outputCollations"] == [None]
                        and doc["catalogUnchanged"], (sql, doc))
            report = arrays.executable(binary, path, row, state)
            require(not doc.get("externalConditions") and not report.get("externalConditions"), (sql, doc, report))
            checked_changes[previous_checked(mode, group, value) + "/" + outcome(report)] += 1
            checked.append(report)
        stages[kind + "/" + state] += 1
        previous = history(group, value, kind)
        if previous == "unchanged":
            changes["unchanged"] += 1
        elif previous == "catalog":
            changes["catalog/" + doc["status"]] += 1
        else:
            result = doc["bodyAssurance"] if body else doc
            changes[("body" if body else "statement") + "/unsupported/" + result["status"]] += 1
            reasons[previous + "/" + result["status"]] += 1
    previous, retained = BEFORE[mode, spelling]
    require(preserved(items, reports) == retained, ("prior decisions or registrations changed", mode, spelling))
    require(changes == {"unchanged": 40, "catalog/valid": 13, "catalog/invalid": 1,
                        "statement/unsupported/valid": 383, "statement/unsupported/invalid": 179,
                        "body/unsupported/valid": 132, "body/unsupported/invalid": 60}, changes)
    require(len(checked) == 101, (mode, spelling, len(checked)))
    return dict(stages=stages, transitions=changes, deferredByCode=reasons, executableTransitions=checked_changes,
                priorReportsSha256=previous, reportsSha256=fingerprint(reports), retainedSha256=retained,
                executableChecks=len(checked), priorExecutableSha256=CHECKED_BEFORE[mode],
                executableSha256=fingerprint(checked))


def run(args, path):
    binary, bins, prior = args.binary.resolve(), args.local_bin.resolve(), args.prior_binary
    start = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "wrong prior executable")
    items = list(cases())
    sources = [sql for _, _, _, sql in items]
    overlap = set(sources).intersection(case[-1] for case in audit.cases())
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items) and len(overlap) == 40,
            "jsonb_delete programs or utility overlap changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED and len(set(rendered)) == len(items), "rendering changed")
        if mode == "fresh":
            catalog, selections, routines = oracle(bins, items, rendered)
            require(fingerprint((catalog, selections, routines)) == NATIVE, "native observations changed")
        alternate = typed(binary, path, rendered, schema)
        for sql, a, b in zip(sources, rows, alternate, strict=True):
            require(a["source"] == sql and b["source"] == a["canonical"].removesuffix(";")
                    and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
        spellings = {}
        for spelling, forms, batch in (("source", sources, rows), ("canonical", rendered, alternate)):
            require(fingerprint([(r["ast"], r["canonical"]) for r in batch]) == SYNTAX, (mode, spelling))
            if prior:
                verify_prior(prior, path, schema, mode, spelling, items, forms)
            spellings[spelling] = check_batch(binary, path if schema else None, mode, spelling,
                                              items, batch, selections)
        profiles[mode] = spellings
    require(start == digest(binary) and (not prior or digest(prior) == PRIOR), "parser changed during replay")
    overloads = Counter(str(oid) for _, oid, _, _ in selections.values() if oid is not None)
    runtime = {expr: state for expr, (_, _, state, _) in selections.items() if state not in (None, "00000")}
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (audit, arrays, bodies)},
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), pairs=len(items),
                sourcesSha256=SOURCES, canonicalSha256=RENDERED, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                auditOverlap=len(overlap), expressions=len(selections), overloads=overloads,
                runtimeFailuresByExpression=runtime, runtimeStates=Counter(runtime.values()),
                callsPerSpelling=sum(call is not None for _, call, _ in routines),
                profiles=profiles)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory() as temp:
        report = run(opts, Path(temp) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["pairs"], "jsonb_delete programs,", report["callsPerSpelling"], "calls per spelling,",
          report["profiles"]["fresh"]["source"]["transitions"])
