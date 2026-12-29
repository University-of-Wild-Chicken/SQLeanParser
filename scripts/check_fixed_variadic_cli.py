#!/usr/bin/env python3
"""Compare ordinary and explicit VARIADIC calls to fixed PostgreSQL signatures.

Check all declarations of each chosen stock function. Compare the same
arguments with and without the keyword in SELECT, SQL and PL/pgSQL.
No native input runs until both the source and canonical SQL are pinned.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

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

OK = "00000"
PRIOR = "32ae5e0166adc32e94c724b2de42935919a929ea04b1394485ff7d846a28b1b0"
CATALOG = "a56fde4cb8a47065c6d75e52d730ec387ae9e7af234de7cb3219a0ab3296a786"


class Params(NamedTuple):
    preceding: str
    last: str
    state: str = OK
    ordinary_gap: bool = False


# Each family starts with its original unqualified pair. Split off the
# last argument explicitly, since arrays and strings may contain commas.
INPUTS = {
    "cardinality": ("integer", (
        Params("", "ARRAY[1,2]"),
        Params("", "ARRAY['x','z']"),
        Params("", "NULL::boolean[]"),
        Params("", "ARRAY[[4,5],[6,7]]"),
        Params("", "42", "42883"),
    )),
    "array_ndims": ("integer", (
        Params("", "ARRAY[1,2]"),
        Params("", "ARRAY[date '2025-02-28']"),
        Params("", "NULL::text[]"),
        Params("", "ARRAY[[1,2],[3,4]]"),
        Params("", "1", "42883"),
    )),
    "array_dims": ("text", (
        Params("", "ARRAY[1,2]"),
        Params("", "ARRAY[true,false]"),
        Params("", "NULL::bigint[]"),
        Params("", "ARRAY[['x'],['y']]"),
        Params("", "1", "42883"),
    )),
    "array_length": ("integer", (
        Params("ARRAY[1,2]", "1"),
        Params("ARRAY['x']", "1"),
        Params("NULL::text[]", "NULL::integer"),
        Params("ARRAY[[1,2]]", "2"),
        Params("42", "1", "42883"),
    )),
    "array_lower": ("integer", (
        Params("ARRAY[1,2]", "1"),
        Params("ARRAY[true,false]", "1"),
        Params("NULL::numeric[]", "1"),
        Params("'[2:3]={1,2}'::int[]", "1"),
        Params("42", "1", "42883"),
    )),
    "array_upper": ("integer", (
        Params("ARRAY[1,2]", "1"),
        Params("ARRAY[date '2025-02-28']", "1"),
        Params("ARRAY['x']", "NULL::int"),
        Params("ARRAY[[1,2]]", "2"),
        Params("42", "1", "42883"),
    )),
    "array_cat": ("integer[]", (
        Params("ARRAY[1,2]", "ARRAY[3]"),
        Params("ARRAY[1::smallint]", "ARRAY[2]"),
        Params("ARRAY[1]", "NULL::int[]"),
        Params("ARRAY[[1,2]]", "ARRAY[5,6]"),
        Params("ARRAY[1]", "'{2,3}'"),
        Params("ARRAY[7]", "'{oops}'", "22P02"),
    )),
    "array_append": ("integer[]", (
        Params("ARRAY[1,2]", "3"),
        Params("ARRAY[7]", "8::int"),
        Params("NULL::int[]", "NULL::int"),
        Params("ARRAY[]::integer[]", "4"),
    )),
    "array_prepend": ("integer[]", (
        Params("3", "ARRAY[1,2]"),
        Params("8::int", "ARRAY[7]"),
        Params("NULL::int", "NULL::int[]"),
        Params("4", "ARRAY[]::integer[]"),
    )),
    "array_remove": ("integer[]", (
        Params("ARRAY[1,2]", "1"),
        Params("ARRAY[7,8]", "8::int"),
        Params("ARRAY[NULL::int,1]", "NULL"),
        Params("ARRAY[1,2]", "'2'"),
    )),
    "array_replace": ("integer[]", (
        Params("ARRAY[1,2],1", "2"),
        Params("ARRAY[7,8],7", "8::int"),
        Params("ARRAY[1],1", "NULL::int"),
        Params("ARRAY[[7,8]],7", "8"),
        Params("ARRAY[1],'1'", "'3'"),
        Params("ARRAY[7],7", "'bad'", "22P02"),
    )),
    "array_position": ("integer", (
        Params("ARRAY[1,2]", "1"),
        Params("ARRAY[true,false]", "false"),
        Params("ARRAY[NULL::int,1]", "NULL"),
        Params("ARRAY['a','b'],'b'", "2"),
    )),
    "array_positions": ("integer[]", (
        Params("ARRAY[1,2]", "1"),
        Params("ARRAY[true,false]", "false"),
        Params("ARRAY[NULL::text,'a']", "NULL"),
        Params("ARRAY[1,2]", "'2'"),
    )),
    "array_to_string": ("text", (
        Params("ARRAY[1,2]", "'|'"),
        Params("ARRAY[true,false]", "'|'::text"),
        Params("ARRAY[NULL::text,'k'],'+'", "'none'"),
        Params("ARRAY[[1,2],[3,4]]", "','"),
    )),
    "string_to_array": ("text[]", (
        Params("'1,2'", "','"),
        Params("'a|b'::text", "'|'::text"),
        Params("'a,b'", "NULL::text"),
        Params("'a,none',','", "'none'"),
    )),
    "array_fill": ("integer[]", (
        Params("2", "ARRAY[3]"),
        Params("7::int", "ARRAY[2,2]"),
        Params("NULL::int", "ARRAY[1]"),
        Params("7,ARRAY[2]", "ARRAY[0]"),
    )),
    "to_json": ("json", (
        Params("", "ARRAY[1]"),
        Params("", "date '2023-02-28'"),
        Params("", "NULL::uuid"),
        Params("", "ARRAY[[7,8],[9,0]]"),
        Params("", "'x'", "42804"),
    )),
    "to_jsonb": ("jsonb", (
        Params("", "true"),
        Params("", "ARRAY['a','c']"),
        Params("", "NULL::bigint"),
        Params("", "ARRAY[[true,false]]"),
        Params("", "NULL", "42804"),
    )),
    "array_to_json": ("json", (
        Params("", "ARRAY[1]"),
        Params("", "ARRAY[false]"),
        Params("", "NULL::int[]"),
        Params("ARRAY[[1,2]]", "true"),
    )),
    "jsonb_delete_path": ("jsonb", (
        Params("'{}'::jsonb", "ARRAY['a']"),
        Params("'{}'::jsonb", "'{b}'::text[]"),
        Params("'{}'::jsonb", "NULL::text[]"),
        Params("'{}'::jsonb", "ARRAY['b'::text]"),
        Params("'{}'", "'{b}'", ordinary_gap=True),
        Params("'{}'::jsonb", "ARRAY['b'::varchar]", ordinary_gap=True),
    )),
    "jsonb_strip_nulls": ("jsonb", (
        Params("", "'{}'::jsonb"),
        Params("", "'{\"a\":null}'::jsonb"),
        Params("", "NULL::jsonb"),
        Params("", "'[1,2]'::jsonb"),
        Params("", "'{\"a\":null}'", ordinary_gap=True),
    )),
    "jsonb_insert": ("jsonb", (
        Params("'{}'::jsonb,ARRAY['a']", "'1'::jsonb"),
        Params("'{}','{x}'", "'42'"),
        Params("'{}'::jsonb,ARRAY['k']", "NULL::jsonb"),
        Params("'[]','{0}','true'", "false"),
        Params("'{}','{x}'", "'bad'", "22P02"),
    )),
    "jsonb_set_lax": ("jsonb", (
        Params("'{}'::jsonb,ARRAY['a']", "'1'::jsonb"),
        Params("'{}','{x}'", "'42'"),
        Params("'{}'::jsonb,ARRAY['k']", "NULL::jsonb"),
        Params("'{}','{k}','2'", "true"),
        Params("'{}','{k}',NULL::jsonb,true", "'delete_key'"),
    )),
    "jsonb_set": ("jsonb", (
        Params("'{}'::jsonb,ARRAY['a']", "'1'::jsonb"),
        Params("'{}','{x}'", "'42'"),
        Params("'{}'::jsonb,ARRAY['k']", "NULL::jsonb"),
        Params("'{}','{k}','2'", "false"),
    )),
    "jsonb_pretty": ("text", (
        Params("", "'{}'::jsonb"),
        Params("", "'{\"a\":2}'::jsonb"),
        Params("", "NULL::jsonb"),
        Params("", "'[1,2]'::jsonb"),
        Params("", "'{\"a\":2}'", ordinary_gap=True),
    )),
    "jsonb_object": ("jsonb", (
        Params("", "ARRAY['k','v']"),
        Params("", "'{x,3}'::text[]"),
        Params("", "NULL::text[]"),
        Params("", "ARRAY[['k','v']]"),
        Params("ARRAY['a']", "ARRAY['z']"),
        Params("", "'{x,3}'", ordinary_gap=True),
    )),
    "jsonb_exists": ("boolean", (
        Params("'{}'::jsonb", "'a'"),
        Params("'{\"k\":1}'::jsonb", "'k'::text"),
        Params("'{}'::jsonb", "NULL::text"),
        Params("'{}'::jsonb", "'foo'::text"),
        Params("'{\"k\":1}'", "'k'::text", ordinary_gap=True),
        Params("'{}'::jsonb", "'foo'::varchar", ordinary_gap=True),
    )),
}


def cases():
    for name, (target, samples) in INPUTS.items():
        for i, args in enumerate(samples):
            function = ("pg_catalog." if i % 3 == 1 else "") + name
            head = args.preceding + "," if args.preceding else ""
            for form, keyword in (("ordinary", ""), ("explicit", "VARIADIC ")):
                expr = f"{function}({head}{keyword}{args.last})"
                for kind, sql in arrays.programs(target, expr):
                    yield form, name, i, kind, sql


def catalog(db):
    rows = list(db.execute("""
        SELECT p.proname, p.oid, p.provariadic, p.proargtypes::text,
               p.prorettype, p.pronargdefaults, p.prokind
          FROM pg_proc p
         WHERE p.pronamespace = 'pg_catalog'::regnamespace AND p.proname = ANY(%s)
         ORDER BY p.proname COLLATE "C", p.oid
    """, (list(INPUTS),)))
    require({r[0] for r in rows} == set(INPUTS) and len(rows) == 33
            and all(r[2] == 0 and r[6] == "f" for r in rows)
            and fingerprint(rows) == CATALOG, ("fixed signatures changed", rows))
    return rows


def native(db, kind, sql, state, oid):
    if kind == "select":
        expected = [("v", oid)] if state == OK else []
        result = describe(db, sql)
        require(result == (state, expected), (sql, state, expected, result))
        if state != OK:
            return state, None
        with db.transaction(force_rollback=True):
            raw = db.execute(sql).pgresult.get_value(0, 0)
            return state, raw.decode() if raw is not None else None
    result = bodies.native(db, kind, sql)
    if kind == "do":
        expected = state, None
    elif kind.startswith("plpgsql"):
        expected = OK, state
    else:
        expected = state, OK if state == OK else None
    require(result == expected, (sql, result, expected))
    return result


def oracle(bins, items, rendered):
    with local_cluster(bins) as db:
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body validation disabled")
        declarations = catalog(db)
        targets = sorted({t for t, _ in INPUTS.values()})
        oids = {t: db.execute("SELECT %s::regtype::oid", (t,)).fetchone()[0] for t in targets}
        observations, ordinary = [], {}
        for (form, name, i, kind, sql), canonical in zip(items, rendered, strict=True):
            target, samples = INPUTS[name]
            state = samples[i].state
            obs = native(db, kind, sql, state, oids[target])
            require(native(db, kind, canonical, state, oids[target]) == obs, (sql, canonical))
            key = name, i, kind
            if form == "ordinary":
                ordinary[key] = obs
            else:
                require(ordinary.pop(key) == obs, ("VARIADIC changes native outcome", sql, obs))
            observations.append(obs)
        require(not ordinary, "unpaired ordinary programs")
        return declarations, oids, observations


def history(form, name, i, kind):
    if form == "explicit":
        return "pg_scalar_operands"
    if not INPUTS[name][1][i].ordinary_gap:
        return "unchanged"
    if kind == "select" and not (name == "jsonb_delete_path" and i == 5):
        return "catalog"
    return "function_signature"


def preserved(items, reports):
    projection = []
    for (form, name, i, kind, sql), doc in zip(items, reports, strict=True):
        status = history(form, name, i, kind)
        if status == "unchanged":
            projection.append((sql, doc))
        elif status == "catalog":
            projection.append((sql, doc["status"], doc.get("outputColumns")))
        elif kind.startswith("plpgsql"):
            projection.append((sql, {k: v for k, v in doc.items() if k != "bodyAssurance"}))
        elif kind == "do":
            projection.append((sql, doc["inlineCompilation"]))
    return fingerprint(projection)


SOURCES = "fe26e85d33e822981baa035afb212d8e2c6c5ba210b72ba32f807b628e27ead6"
RENDERED = "aeb33c30a1e3dcef671cfb1923763900d42da8f45bc61f7f76323d95186f4718"
SYNTAX = "838ba7b86c1ebf0c499e6e6dacafa407b47f668aeb7bb9e453f9e0e48bc852ee"
NATIVE = "ff992349aba8d6f16e1e0c1f8a9766a0a320db6b3322dd996877740b22b07642"
# Each pair pins the complete prior report and the retained components,
# including PL/pgSQL registrations whose bodies were previously open.
BEFORE = {
    ("fresh", "source"): (
        "3e4490fa1b11f3c7f250a5001c3630a082e8da2923bf67ee687f54770d07cdc2",
        "f438c4982e3f28eeb2eb426a6b89e448c9b26b437bcb82d90f10aa791795b08c",
    ),
    ("fresh", "canonical"): (
        "311d0d39f79ed991af80eeacb1f84c1a7c62bf7a520f5a70ec8bb22ec94cc7fc",
        "53d807b14b2dc152878eebc68616cc10e8660a500e2048d619c1872ee3b86620",
    ),
    ("explicit", "source"): (
        "3cdfc74dd6a75239918c68d298476aeac037febb679dfd9482d14c4791119ca4",
        "5ce27d26b6d1d76f745759c3f2581bdb368966112ec09f6ba2b414dba67e480a",
    ),
    ("explicit", "canonical"): (
        "1a106070f5ae963dfbbf820ba6f212c09071ffc7dbffb02238b05472cf9598b3",
        "3443b78ff59c081ab321d72ca940146607e9ae7aa66608c226911b7b28688844",
    ),
}
CHECKED_BEFORE = {
    "fresh": "b2c8d05f223132f0048e593406af92842afd665702a6e88149ae8507a3364287",
    "explicit": "b2c623092559667aea4626bef71a531a019f39ccc204112bc8e5afa4b4660f70",
}


def prior_executable(mode, form, name, i):
    # The prior expanded checker rejected these ordinary projections even
    # though their exact contracts had already determined the result types.
    if form == "explicit":
        return "expanded.rejected"
    rejected = {"array_append": (0, 1, 3), "array_prepend": (0, 1, 3),
                "array_to_string": (0, 1, 2, 3), "jsonb_delete_path": (0, 3, 5),
                "jsonb_set": (0, 2), "jsonb_object": (0, 3, 4)}
    if mode == "explicit":
        for n in ("array_remove", "array_position", "array_positions", "array_fill"):
            rejected[n] = (0, 1, 2, 3)
        rejected["array_to_json"] = (0, 1, 3)
    if i in rejected.get(name, ()):
        return "expanded.rejected"
    state = INPUTS[name][1][i].state
    return "checked" if state == OK else "postgresql." + state


def result_code(doc):
    return doc.get("diagnostic", {}).get("code", doc["status"])


def verify_prior(prior, path, schema, mode, spelling, items, forms):
    rows = typed(prior, path, forms, schema)
    docs = [r["static"] for r in rows]
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "prior syntax changed")
    require((fingerprint(docs), preserved(items, docs)) == BEFORE[mode, spelling],
            (mode, spelling, "prior fixed signature reports changed"))
    checked = []
    for (form, name, i, kind, sql), row, doc in zip(items, rows, docs, strict=True):
        change = history(form, name, i, kind)
        result = doc["bodyAssurance"] if kind.startswith("plpgsql") else doc
        if change in ("pg_scalar_operands", "function_signature"):
            require(result["status"] == "unsupported" and result_code(result) == change, (sql, result))
        else:
            bodies.decision(result, INPUTS[name][1][i].state, sql)
            if change == "catalog":
                require(doc.get("externalConditions"), (sql, doc))
        if kind == "select":
            executable = assurance(prior, row["source"], "checked", path if schema else None)
            require(result_code(executable) == prior_executable(mode, form, name, i), (mode, sql, executable))
            checked.append(executable)
    require(fingerprint(checked) == CHECKED_BEFORE[mode], (mode, spelling, "prior checked projections changed"))


def projection(binary, path, name, i, row, state):
    sql, doc = row["source"], row["static"]
    bodies.decision(doc, state, sql)
    checked = assurance(binary, sql, "checked", path)
    require(checked["assurance"] == "executable", (sql, checked))
    if state != OK:
        require(checked["status"] == "rejected" and result_code(checked) == "postgresql." + state, (sql, checked))
        return checked
    target, samples = INPUTS[name]
    t = {"integer": "int32", "boolean": "bool"}.get(target, target)
    nullable = name not in ("array_append", "array_prepend") and (name != "jsonb_set" or samples[i].last == "NULL::jsonb")
    column = dict(name="v", type=t, nullable=nullable)
    collation = "default" if t in ("text", "text[]") else None
    require(doc["outputColumns"] == [column] and doc["outputCollations"] == [collation]
            and doc["typePrecision"] == "exact" and doc["catalogUnchanged"], (sql, column, doc))
    # The compact checker renders both integral scalar and array families
    # with the shorter ABI names. Exact retries keep the contract spelling.
    if checked["profile"] == "sqlean-expanded-v0":
        column = dict(column, type={"int32": "int", "integer[]": "int[]"}.get(t, t))
    require(checked["status"] == "checked" and checked["evidence"] == "checker-acceptance"
            and checked["typePrecision"] == "family" and checked["outputColumns"] == [column], (sql, checked))
    return checked


def check_batch(binary, path, mode, spelling, items, rows, observations):
    stages, transitions, executable_transitions = Counter(), Counter(), Counter()
    checked, docs = [], [r["static"] for r in rows]
    for (form, name, i, kind, _), row, doc, obs in zip(items, rows, docs, observations, strict=True):
        if kind == "select":
            executable = projection(binary, path, name, i, row, obs[0])
            checked.append(executable)
            old = prior_executable(mode, form, name, i)
            executable_transitions[f"{form}/{old}/{result_code(executable)}"] += 1
        else:
            bodies.check(kind, row, obs, mode)
        body = kind.startswith("plpgsql")
        result = doc["bodyAssurance"] if body else doc
        stages[f"{form}/{kind}/{obs[1] if body else obs[0]}"] += 1
        status = history(form, name, i, kind)
        if status in ("pg_scalar_operands", "function_signature"):
            status += "/body" if body else "/statement"
        transitions[status + "/" + result["status"]] += 1
    before, retained = BEFORE[mode, spelling]
    require(preserved(items, docs) == retained, (mode, spelling, "prior decisions or registrations changed"))
    require(transitions == {"unchanged/valid": 896, "unchanged/invalid": 88, "catalog/valid": 6,
                            "function_signature/statement/valid": 36, "function_signature/body/valid": 14,
                            "pg_scalar_operands/statement/valid": 714, "pg_scalar_operands/statement/invalid": 66,
                            "pg_scalar_operands/body/valid": 238, "pg_scalar_operands/body/invalid": 22},
            (mode, spelling, transitions))
    require(len(checked) == 260, (mode, spelling, len(checked)))
    return dict(stages=stages, transitions=transitions, executableTransitions=executable_transitions,
                priorReportsSha256=before, reportsSha256=fingerprint(docs), retainedSha256=retained,
                executableChecks=len(checked), priorExecutableSha256=CHECKED_BEFORE[mode],
                executableSha256=fingerprint(checked))


def run(args, path):
    binary, bins, prior = args.binary.resolve(), args.local_bin.resolve(), args.prior_binary
    start = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "wrong prior executable")
    items = list(cases())
    sources = [x[-1] for x in items]
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items), "fixed variadic programs changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED and len(set(rendered)) == len(items), "canonical programs changed")
        if mode == "fresh":
            signatures, oids, observations = oracle(bins, items, rendered)
            require(fingerprint((signatures, oids, observations)) == NATIVE, "native fixed call observations changed")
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
                for (*_, kind, _), obs in zip(items, observations, strict=True))
    require(calls == 1472, calls)
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (arrays, bodies)},
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), pairs=len(items),
                sourcesSha256=SOURCES, canonicalSha256=RENDERED, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                signaturesSha256=CATALOG, declarations=len(signatures), names=len(INPUTS), nativeTypeOids=oids,
                pairsByFunction={n: len(samples) for n, (_, samples) in INPUTS.items()},
                callsPerSpelling=calls, profiles=profiles)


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
    print(report["pairs"], "fixed-signature programs,", report["callsPerSpelling"], "calls per spelling,",
          report["profiles"]["fresh"]["source"]["transitions"])
