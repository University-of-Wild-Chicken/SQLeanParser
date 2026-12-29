#!/usr/bin/env python3
"""Compare PostgreSQL 16.15 trig and log10 resolution in queries and routine bodies.

Inspect Parse and Describe plus the resolved pg_proc OID before evaluating
each expression. Runtime domain errors remain separate from input coercion.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from typing import NamedTuple

import audit_scalar_coercion_calls as audit
import check_array_dimensions_cli as arrays
import check_fixed_numeric_variadic_cli as numeric
import check_json_delete_bodies_cli as routines
import check_range_literal_bodies_cli as bodies
from check_assurance_cli import EXE, PROFILES
from check_domain_production_pairs_cli import typed
from check_fixed_numeric_variadic_cli import Args, DOUBLE, OK, outcome
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

PRIOR = "e54e0d547ddacb2c1a89864e056c653f26d353299b0aa44c16827cd34dced8e7"
CATALOG = "375e5f02e7960ef39c7aaf338bd94c1d021c3c898e39d4886f576df5c091e956"
SOURCES = "d9d3a8d60f6ff88532e7c7169f9c5eb92032b719c0e56a55a5bf6435531c2064"
RENDERED = "34772782d2b2191c4e949f09d51a41d84fd516c18d24f6886619623ffe5fbb55"
SYNTAX = "159a22b5ee7a09364aebeadba735f01a85667dfcbbeda7cc9147e9b2c6fb56a7"
NATIVE = "2e824a76bd20725a0c35642e26f390474bb6dd78f8287db1f8c5e7273ba9bfc2"
BEFORE = {
    ("fresh", "source"): "1fe6f98a775c0cbbb01b29710e49999440bb1ccc315e896bdd0e2930361b3a8b",
    ("fresh", "canonical"): "f87d32f6e01fa4d6ffb8b355525d96e9e17b40c41a7d27869f4f76349db83986",
    ("explicit", "source"): "e4a628c21cb796c07e2e141856c91022da45ba0d4936f2cfe0ecc475424c8ab1",
    ("explicit", "canonical"): "626562b1cfab25a92d71b98202e02671e32eebdaf02063bc958c0456d581a5e8",
}
CHECKED_BEFORE = {
    "fresh": "167eb06b48b208b464b691745ba2be13eb451f79bbe4bfceffd8e0382e93f3e5",
    "explicit": "b2691cb7898202c2d03a253c580bfb6422cc420796866c1d3ff2369c3eadb179",
}
RETAINED = {
    ("fresh", "source"): "6684ffdc402ab02a4fd49b1028af71974829a08077329ea45bb21d2ce701dc01",
    ("fresh", "canonical"): "11f500d08921e69b256f12180424d4afb3a9807a70d2323290d70f0d9fd09fb9",
    ("explicit", "source"): "0758f54e624533d4c053a6fbd8bd2b02ac384617e2a32c8b7dc3807025abb98e",
    ("explicit", "canonical"): "60b3fe604afdb4f6ccbb020222b7fb7744c31f76fdc898e4af9efa7d49110946",
}
RADIAN = ("acos", "asin", "atan", "atan2", "cos", "cot", "sin", "tan")
NAMES = RADIAN + tuple(name + "d" for name in RADIAN) + (
    "acosh", "asinh", "atanh", "cosh", "sinh", "tanh", "log10")


class Sample(NamedTuple):
    group: str
    function: str
    args: Args
    runtime: str = OK


def samples():
    for i, name in enumerate(NAMES):
        value = "1" if name in ("acos", "acosd", "acosh", "atan2", "atan2d", "log10") else "0"
        binary = name in ("atan2", "atan2d")
        cast = ("::smallint", "", "::bigint", "::real", "::numeric")[i % 5]
        yield Sample("exact", name, Args(DOUBLE, value + "::float8", "0::float8" if binary else ""))
        yield Sample("implicit", name, Args(DOUBLE, value + cast, "0::real" if binary else ""))
        yield Sample("unknown", name, Args(DOUBLE, f"'{value}'", "'0'" if binary else ""))
        head = "0" if binary else ""
        yield Sample("null", name, Args(DOUBLE, "NULL", head))
        yield Sample("missing", name, Args(DOUBLE, "true" if i % 2 else "'1'::text", head, "42883"))
        yield Sample("bad", name, Args(DOUBLE, "'bad'", head, "22P02"))
    # Preserve the exact qualified projections and bodies of the coercion audit.
    for target, expr in audit.expressions():
        if target == DOUBLE and "VARIADIC " not in expr:
            function, _, argument = expr.partition("(")
            yield Sample("audit", function, Args(target, argument.removesuffix(")")))
    yield Sample("numeric", "log10", Args("numeric", "1::numeric"))
    yield Sample("real", "log10", Args(DOUBLE, "1::real"))
    yield Sample("arity", "atan2", Args(DOUBLE, "1", state="42883"))
    yield Sample("arity", "sin", Args(DOUBLE, "1", "0", "42883"))
    yield Sample("array", "sin", Args(DOUBLE, "ARRAY[1]", state="42883"))
    yield Sample("cast", "sin", Args(DOUBLE, "'bad'::integer", state="22P02"))
    yield Sample("order", "atan2", Args(DOUBLE, "true", "'bad'", "42883"))
    yield Sample("first", "atan2", Args(DOUBLE, "1", "'bad'", "22P02"))
    yield Sample("first", "atan2d", Args(DOUBLE, "1", "true", "42883"))
    yield Sample("overflow", "sinh", Args(DOUBLE, "'1e999'", state="22003"))
    for name, arg in (("acos", "2"), ("asind", "-2"), ("acosh", "0"), ("atanh", "2"), ("sin", "'Infinity'")):
        yield Sample("domain", name, Args(DOUBLE, arg), "22003")
    yield Sample("domain", "log10", Args(DOUBLE, "0"), "2201E")
    yield Sample("domain", "log10", Args("numeric", "0::numeric"), "2201E")


def cases():
    for sample in samples():
        args = sample.args
        head = args.head + "," if args.head else ""
        for form, marker in (("ordinary", ""), ("explicit", "VARIADIC ")):
            value = f"{sample.function}({head}{marker}{args.last})"
            for kind, sql in arrays.programs(args.target, value):
                yield sample, form, kind, sql


def catalog(db):
    rows = db.execute("""
        SELECT p.proname, p.oid, p.provariadic, p.proargtypes::text,
               p.prorettype, p.pronargdefaults, p.prokind, p.proisstrict, p.proretset
          FROM pg_proc p
         WHERE p.pronamespace = 'pg_catalog'::regnamespace AND p.proname = ANY(%s)
         ORDER BY p.proname COLLATE "C", p.oid""", (list(NAMES),)).fetchall()
    require(len(rows) == 24 and {r[0] for r in rows} == set(NAMES) and fingerprint(rows) == CATALOG,
            ("trig catalog changed", rows))
    return {(r[0], r[4]): r[1] for r in rows}


def projection(db, sql, sample, signatures):
    import psycopg
    args = sample.args
    oid = 1700 if args.target == "numeric" else 701
    state, fields = describe(db, sql)
    require(state == args.state and fields == ([("v", oid)] if state == OK else []), (sql, state, fields))
    if state != OK:
        return state, None, None, None
    # The stored query retains the selected overload before constant folding.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TEMP VIEW t AS " + sql)
        tree, = db.execute("SELECT ev_action::text FROM pg_rewrite WHERE ev_class='pg_temp.t'::regclass").fetchone()
        chosen, = [int(x) for x in re.findall(r":funcid (\d+)", tree) if int(x) in signatures.values()]
        require(chosen == signatures[sample.function.removeprefix("pg_catalog."), oid], (sql, chosen))
    try:
        with db.transaction(force_rollback=True):
            value, = db.execute("SELECT v::text FROM (" + sql.removesuffix(";") + ") AS t").fetchone()
            runtime = OK
    except psycopg.Error as error:
        runtime, value = error.sqlstate, None
    require(runtime == sample.runtime, (sql, runtime, sample.runtime))
    if runtime == OK:
        require((value is None) == (args.last == "NULL"), (sql, value))
    return state, chosen, runtime, value


def oracle(bins, items, rendered):
    observed, ordinary, selected = [], {}, set()
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "unexpected PostgreSQL settings")
        signatures = catalog(db)
        for (sample, form, kind, sql), canonical in zip(items, rendered, strict=True):
            if kind == "select":
                result = projection(db, sql, sample, signatures)
                require(projection(db, canonical, sample, signatures) == result, (sql, result))
                selection = result
                if result[1] is not None:
                    selected.add(result[1])
            else:
                result = routines.expected_routine(kind, selection)
                for spelling in (sql, canonical):
                    actual = routines.routine(db, kind, spelling)
                    require(actual == result, (spelling, actual, result))
            key = sample, kind
            if form == "ordinary":
                ordinary[key] = result
            else:
                require(ordinary.pop(key) == result, ("VARIADIC changed native outcome", sql, result))
            observed.append(result)
    require(not ordinary and selected == set(signatures.values()), ("uncovered signatures", selected))
    return observed


# The earlier implicit profile covered seven degree functions. The wider
# stock-function fallback resolved some projections, but no routine bodies.
DEGREES_BEFORE = {"acosd", "asind", "atan2d", "cosd", "cotd", "sind", "tand"}


def history(sample, form, kind):
    if sample.group in ("exact", "cast") or sample.args.target == "numeric":
        return "retained"
    if form == "explicit":
        return "pg_scalar_operands"
    if sample.function in DEGREES_BEFORE and sample.args.state != "42883":
        return "retained"
    if (kind == "select" and sample.group not in ("array", "arity")
            and sample.function.removeprefix("pg_catalog.") != "log10"):
        return "stock"
    return "function_signature"


def previous_checked(mode, sample, form):
    previous = history(sample, form, "select")
    if previous == "stock":
        return "checked" if sample.args.state == OK else "postgresql." + sample.args.state
    if previous == "retained":
        if sample.group == "cast":
            return "postgresql.22P02" if form == "explicit" else "expanded.rejected"
        if sample.args.state == "22P02":
            return "postgresql.22P02" if mode == "fresh" else "expanded.rejected"
        if form == "explicit" or sample.function in DEGREES_BEFORE:
            return "checked"
    return "expanded.rejected"


def preserved(items, reports):
    kept = []
    for (sample, form, kind, _), doc in zip(items, reports, strict=True):
        previous = history(sample, form, kind)
        if previous == "retained":
            kept.append(doc)
        elif previous == "stock":
            kept.append((outcome(doc), doc.get("outputColumns")))
        elif kind.startswith("plpgsql"):
            kept.append({k: v for k, v in doc.items() if k != "bodyAssurance"})
        elif kind == "do":
            kept.append(doc["inlineCompilation"])
    return fingerprint(kept)


def verify_prior(binary, path, schema, mode, spelling, items, forms):
    rows = typed(binary, path, forms, schema)
    docs = [r["static"] for r in rows]
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "prior syntax changed")
    require(fingerprint(docs) == BEFORE[mode, spelling] and preserved(items, docs) == RETAINED[mode, spelling],
            (mode, spelling, "prior trig reports changed"))
    checked = []
    for (sample, form, kind, sql), row, doc in zip(items, rows, docs, strict=True):
        previous = history(sample, form, kind)
        result = doc["bodyAssurance"] if kind.startswith("plpgsql") else doc
        if previous in ("retained", "stock"):
            bodies.decision(result, sample.args.state, sql)
            if previous == "stock":
                require(result["externalConditions"], (sql, result))
        else:
            require(result["status"] == "unsupported" and outcome(result) == previous, (sql, result))
        if kind == "select":
            report = assurance(binary, row["source"], "checked", path if schema else None)
            require(outcome(report) == previous_checked(mode, sample, form), (mode, sql, report))
            checked.append(report)
    require(fingerprint(checked) == CHECKED_BEFORE[mode], (mode, spelling, "prior checked reports changed"))


def check_select(binary, path, row, args):
    sql, doc = row["source"], row["static"]
    bodies.decision(doc, args.state, sql)
    require(doc["profile"] == PROFILES["contract"] and not doc.get("externalConditions"), (sql, doc))
    checked = assurance(binary, sql, "checked", path)
    require(checked["assurance"] == "executable", (sql, checked))
    if args.state != OK:
        require(checked["status"] == "rejected" and checked["evidence"] == "none"
                and outcome(checked) == "postgresql." + args.state, (sql, checked))
    else:
        column = dict(name="v", type=args.target, nullable=True)
        require(doc["typePrecision"] == "exact" and doc["catalogUnchanged"]
                and doc["outputColumns"] == [column] and doc["outputCollations"] == [None], (sql, doc))
        # The expanded executable ABI groups float8 and numeric under real.
        if checked["profile"] == PROFILES["checked"]:
            column = dict(column, type="real")
        require(checked["status"] == "checked" and checked["evidence"] == "checker-acceptance"
                and checked["typePrecision"] == "family" and checked["outputColumns"] == [column], (sql, checked))
    return checked


def check_batch(binary, path, mode, spelling, items, rows, observations):
    docs = [row["static"] for row in rows]
    changes, stages, checked_changes = Counter(), Counter(), Counter()
    checked = []
    for (sample, form, kind, _), row, doc, obs in zip(items, rows, docs, observations, strict=True):
        state = sample.args.state
        body = kind.startswith("plpgsql")
        if kind.startswith("sql"):
            require(doc["profile"] == "sqlean-pg16-routine-body-v0.1", (row["source"], doc))
        if kind == "select":
            report = check_select(binary, path, row, sample.args)
            checked.append(report)
            old = previous_checked(mode, sample, form)
            checked_changes[f"{form}/{old}/{outcome(report)}"] += 1
        elif sample.runtime == OK:
            bodies.check(kind, row, obs[:2], mode)
        else:
            # Successful analysis can precede a domain error during CALL
            # or DO. Only expression preparation belongs to the contract.
            bodies.check(kind, row, (OK, None if kind == "do" else OK), mode)
        stages[f"{kind}/{state}"] += 1
        change = history(sample, form, kind)
        if change not in ("retained", "stock"):
            result = doc["bodyAssurance"] if body else doc
            change = ("body/" if body else "statement/") + change + "/" + result["status"]
        changes[change] += 1
    require(preserved(items, docs) == RETAINED[mode, spelling], (mode, spelling, "retained trig reports changed"))
    require(changes == {
        "retained": 648, "stock": 95,
        "statement/pg_scalar_operands/valid": 492, "statement/pg_scalar_operands/invalid": 318,
        "statement/function_signature/valid": 306, "statement/function_signature/invalid": 235,
        "body/pg_scalar_operands/valid": 164, "body/pg_scalar_operands/invalid": 106,
        "body/function_signature/valid": 120, "body/function_signature/invalid": 92,
    } and len(checked) == 322, changes)
    return dict(stages=stages, transitions=changes, executableTransitions=checked_changes,
                priorReportsSha256=BEFORE[mode, spelling], reportsSha256=fingerprint(docs),
                retainedSha256=RETAINED[mode, spelling], executableChecks=len(checked),
                priorExecutableSha256=CHECKED_BEFORE[mode], executableSha256=fingerprint(checked))


def run(args, path):
    binary, bins, prior = args.binary.resolve(), args.local_bin.resolve(), args.prior_binary
    start = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "wrong prior executable")
    items = list(cases())
    sources = [item[-1] for item in items]
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items) == 2576, "trig programs changed")
    overlap = set(sources).intersection(sql for *_, sql in audit.cases())
    require(len(overlap) == 96 and overlap == {sql for sample, _, _, sql in items if sample.group == "audit"},
            "coercion audit overlap changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED and len(set(rendered)) == len(items), "trig rendering changed")
        if mode == "fresh":
            observations = oracle(bins, items, rendered)
            # Transcendental results may vary in the last bit between libm
            # versions. Compare values locally and pin all OIDs and states.
            require(fingerprint([r[:-1] for r in observations]) == NATIVE, "native observations changed")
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
                                              items, batch, observations)
        profiles[mode] = spellings
    require(start == digest(binary) and (not prior or digest(prior) == PRIOR), "parser changed during replay")
    calls = sum(kind != "select" and obs[1] is not None
                for (_, _, kind, _), obs in zip(items, observations, strict=True))
    execution = Counter(obs[2] for (_, _, kind, _), obs in zip(items, observations, strict=True)
                        if kind == "select" and obs[2] is not None)
    require(calls == 1500 and execution == {OK: 200, "22003": 10, "2201E": 4}, (calls, execution))
    helpers = (audit, arrays, numeric, bodies, routines)
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in helpers},
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), pairs=len(items),
                sourcesSha256=SOURCES, canonicalSha256=RENDERED, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                observationsSha256=fingerprint(observations), catalogSha256=CATALOG,
                functions=len(NAMES), signatures=24, sharedAuditPrograms=len(overlap), callsPerSpelling=calls,
                executionStates=execution, profiles=profiles)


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
    print(report["pairs"], "trig programs,", report["callsPerSpelling"], "calls per spelling,",
          report["profiles"]["fresh"]["source"]["transitions"])
