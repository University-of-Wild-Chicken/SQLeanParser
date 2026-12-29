#!/usr/bin/env python3
"""Check JSON conversions and transformations against PostgreSQL 16.15.

The eight uses of each expression are disjoint from the array and JSON audit.
Compare both spellings and distinguish routine creation from first invocation.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit_array_json_bodies as audit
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

PRIOR = "916f4c61d8927fe8322fb5ba1f0b6b5ecd6cd903f3f2afe2f6716305f6a58cff"
SOURCES = "617b22daaa53d2dbcf1b9a199eabe108ca6cb5f0c295d86125adf3afe086e093"
RENDERED = "a254193e936811750b2ebc848eaa92a1c8f54d27573924a91f03b4c58a980c3c"
SYNTAX = "fd0c4f99b5bccd4f5e394f544a2600ac22bdb00e27bf54a406246703fa309c3f"
NATIVE = "4e2a810238ea66b302e19ac65295c741936c9dd5209eebeb62ac6fa40e55ce66"
# Pin both the complete prior contracts and the components that must survive.
BEFORE = {
    ("fresh", "source"): (
        "c40e920ddb2d136ae3b0448e16743de50ffd7b6cfadd3e56c2b4d54c86087438",
        "bd353fc0ccaa55c15198d8b22f395fb7d086428b66f7981f2ff01ab717491c7d",
    ),
    ("fresh", "canonical"): (
        "18bfd8fbbaec7493744396412982256f5ae8e339b604ab3baa2f01917c46fb2c",
        "22506d35566237dba19e726d522e4a6a6e72c714bcfa8ffb4d837bbca82f1bf4",
    ),
    ("explicit", "source"): (
        "0191e27e2379698fb502c9552b4a4be9b3f12ad81900a72297172e8f876db1ad",
        "4bbe1ad8996a341e9e155c78fce9ac5cb4204a6318a873f19286b93763d76af8",
    ),
    ("explicit", "canonical"): (
        "0655fa63dc673c718ab333f5ee6efb1b089d3f97f6cc6b49077f8bdb9577bacf",
        "069636cc6156eb8fb3128af7cea8504c2e93113d09f08435f589d67be33f43ae",
    ),
}
CHECKED_BEFORE = {
    "fresh": "bb3cc29515f96f24662e4f346a7d6317fd5e81a8cf826b236d475e2eee4cda16",
    "explicit": "f59bacd70c7a3683a0c69cea7e60faa4ef97329198adcac82e4bc3235b493535",
}


def conversions():
    # Use the dimension corpus, skipping arrays already present in the audit.
    for group, array in arrays.ARRAYS:
        if group == "nonarray" or array in ("ARRAY[true,false]", "ARRAY[1::bigint,2::bigint]"):
            continue
        yield "cast" if group == "malformed" else "array", array
    for array in ("ARRAY[NULL,NULL]", "ARRAY[true,NULL]", "ARRAY[2::bigint,NULL]", "ARRAY['{}'::json]"):
        yield "array", array
    for value in ("1", "2::smallint", "3::bigint", "1.5::numeric", "4::real", "5::double precision",
                  "true", "'abc'::text", "'a'::bytea", "DATE '2024-02-29'", "'[]'::json", "'{}'::jsonb",
                  "NULL::boolean", "NULL::integer", "NULL::text", "int4range(1,2)"):
        yield "scalar", value
    for value in ("NULL", "'abc'"):
        yield "unknown", value
    for args in ("", "ARRAY[1,2], true"):
        yield "arity", args


def transforms(name):
    # jsonb_insert and jsonb_set_lax take jsonb, text[], jsonb and optional
    # boolean. Only jsonb_set_lax has an optional fifth (text) argument.
    yield "typed", "'{}'::jsonb, ARRAY['k'], '1'::jsonb"
    yield "typed", "'[]'::jsonb, '{0}'::text[], 'null'::jsonb, true"
    yield "literal", "'{}', '{k}', '1'"
    yield "literal", "'{}', '{k}', '1', 'on'"
    yield "literal", "'{}', '{k}', '1', 'off'"
    yield "literal", "'[]', '{0}', '1', true"
    yield "null", "'{}', '{k}', NULL"
    yield "null", "NULL, NULL, NULL"
    yield "null", "'{}', '{k}', 'null', NULL"
    yield "null", "'{}', NULL::text[], '[]'::jsonb"
    yield "path", "'{}', ARRAY['k'::varchar], '1'"
    yield "path", "'{}', ARRAY['k'::char], '1'"
    yield "path", "'{}', '{k}'::varchar[], '1'"
    for args in ("'oops', '{k}', '1'", "'{}', '{k', '1'", "'{}', '{k}', 'oops'",
                 "'{}', '{k}', '1', 'oops'", "'oops', '{k', 'oops', 'oops'"):
        yield "malformed", args
    # Wrong argument types pre-empt implicit coercion, but explicit casts
    # are checked before lookup.
    yield "type", "'oops', '{k', 'oops', 1"
    yield "cast", "'oops'::jsonb, '{k', 'oops', 1"
    for args in ("'{}'::json, '{k}', '1'", "'{}'::text, '{k}', '1'", "'{}', ARRAY[1], '1'",
                 "'{}', '{k}'::text, '1'", "'{}', '{k}', '1'::json", "'{}', '{k}', '1', 'on'::text"):
        yield "type", args
    yield "arity", "'{}', '{k}'"
    if name == "jsonb_insert":
        yield "arity", "'{}', '{k}', '1', true, 'delete_key'"
    else:
        yield "arity", "'{}', '{k}', '1', true, 'delete_key', false"
        yield "type", "'{}', '{k}', '1', true, 1"
        yield "lax", "'{}', '{k}', NULL, true, 'delete_key'"
        yield "lax", "'{}'::jsonb, ARRAY['k'], NULL::jsonb, true, 'use_json_null'::text"
        yield "lax", "'{}', '{k}', NULL, false, 'return_target'::varchar"
        yield "lax", "'{}', '{k}', '1', true, 'raise_exception'"


def cases():
    for index, name in enumerate(("to_json", "to_jsonb", "jsonb_insert", "jsonb_set_lax")):
        arguments = conversions() if name.startswith("to_") else transforms(name)
        for i, (group, args) in enumerate(arguments):
            prefix = "pg_catalog." if (i + index) % 3 == 0 else ""
            value = f"{prefix}{name}({args})"
            for kind, sql in arrays.programs("json" if name == "to_json" else "jsonb", value):
                yield group, name, kind, sql


def native(db, name, kind, sql):
    if kind != "select":
        return bodies.native(db, kind, sql)
    state, fields = describe(db, sql)
    require(fields == ([("v", 114 if name == "to_json" else 3802)] if state == "00000" else []),
            (sql, state, fields))
    return state, None


def oracle(bins, items, rendered):
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015 and db.execute("SHOW check_function_bodies").fetchone() == ("on",),
                "unexpected PostgreSQL settings")
        observations = []
        for (_, name, kind, sql), canonical in zip(items, rendered, strict=True):
            observation = native(db, name, kind, sql)
            other = native(db, name, kind, canonical)
            require(observation == other, (sql, observation, canonical, other))
            observations.append(observation)
        return observations


def history(group, kind):
    if group == "cast":
        return "unchanged"
    if kind == "select" and group not in ("path", "type", "arity", "malformed"):
        return "catalog"
    return "deferred"


def preserved(items, reports):
    # Preserve the catalog SELECT decisions and all successful declarations,
    # including PL/pgSQL registrations with a previously deferred first call.
    projection = []
    for (group, _, kind, _), report in zip(items, reports, strict=True):
        prior = history(group, kind)
        if prior == "unchanged":
            projection.append(report)
        elif prior == "catalog":
            projection.append((report["status"], report.get("outputColumns"),
                               report.get("diagnostic", {}).get("code")))
        elif kind.startswith("plpgsql"):
            projection.append({k: v for k, v in report.items() if k != "bodyAssurance"})
        elif kind == "do":
            projection.append(report["inlineCompilation"])
    return fingerprint(projection)


def executable_history(mode, group, name):
    # Malformed int[] casts already had the precise checked diagnostic
    # in fresh mode. Explicit mode instead had a generic rejection.
    if mode == "fresh" and group == "cast" and name.startswith("to_"):
        return "postgresql.22P02"
    if history(group, "select") == "catalog":
        return "postgresql.42804" if group == "unknown" else "checked"
    return "expanded.rejected"


def checked_result(report):
    return report.get("diagnostic", {}).get("code", report["status"])


def verify_prior(binary, path, schema, mode, spelling, items, forms):
    rows = typed(binary, path, forms, schema)
    reports = [r["static"] for r in rows]
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "prior syntax changed")
    require((fingerprint(reports), preserved(items, reports)) == BEFORE[mode, spelling],
            (mode, spelling, "prior JSON reports changed"))
    checked = []
    for (group, name, kind, sql), row, old in zip(items, rows, reports, strict=True):
        change = history(group, kind)
        if change == "deferred":
            result = old["bodyAssurance"] if kind.startswith("plpgsql") else old
            require(result["status"] == "unsupported" and result["diagnostic"]["code"] == "function_signature",
                    (sql, result))
        elif change == "catalog":
            require(old.get("externalConditions") and old["status"] in ("valid", "invalid"), (sql, old))
        if kind == "select":
            report = assurance(binary, row["source"], "checked", path if schema else None)
            require(checked_result(report) == executable_history(mode, group, name), (mode, sql, report))
            checked.append(report)
    require(fingerprint(checked) == CHECKED_BEFORE[mode], (mode, spelling, "prior checked reports changed"))


def check_batch(binary, path, mode, spelling, items, rows, observations):
    reports = [r["static"] for r in rows]
    stages, changes, checked_changes, stock = Counter(), Counter(), Counter(), Counter()
    checked = []
    for (group, name, kind, _), row, doc, obs in zip(items, rows, reports, observations, strict=True):
        sql = row["source"]
        if kind == "select":
            bodies.decision(doc, obs[0], sql)
            if obs[0] == "00000":
                target = "json" if name == "to_json" else "jsonb"
                require(doc["outputColumns"] == [dict(name="v", type=target, nullable=True)]
                        and doc["typePrecision"] == "exact" and doc["outputCollations"] == [None]
                        and doc["catalogUnchanged"], (sql, doc))
            executable = arrays.executable(binary, path, row, obs[0])
            # The explicit profile uses a narrower stock-call certificate
            # for a subset of known scalar inputs. Keep both tiers aligned.
            if doc.get("externalConditions"):
                require(mode == "explicit" and group == "scalar" and obs[0] == "00000"
                        and doc["profile"] == executable["profile"] == "sqlean-pg16-stock-call-inputs-v0.1"
                        and doc["stockFunction"] == executable["stockFunction"] == name
                        and doc["externalConditions"] == executable["externalConditions"], (sql, doc, executable))
                stock[name] += 1
            else:
                require(not executable.get("externalConditions"), (sql, executable))
            checked_changes[executable_history(mode, group, name) + "/" + checked_result(executable)] += 1
            checked.append(executable)
        else:
            bodies.check(kind, row, obs, mode)
        body = kind.startswith("plpgsql")
        stages[kind + "/" + (obs[1] if body else obs[0])] += 1
        change = history(group, kind)
        if change == "deferred":
            result = doc["bodyAssurance"] if body else doc
            changes[("body" if body else "statement") + "/unsupported/" + result["status"]] += 1
        elif change == "catalog":
            changes["catalog/" + doc["status"]] += 1
        else:
            changes["unchanged"] += 1
    previous, retained = BEFORE[mode, spelling]
    require(preserved(items, reports) == retained, ("prior decisions or registrations changed", mode, spelling))
    require(changes == {"unchanged": 64, "catalog/valid": 122, "catalog/invalid": 4,
                        "statement/unsupported/valid": 646, "statement/unsupported/invalid": 218,
                        "body/unsupported/valid": 256, "body/unsupported/invalid": 74}, changes)
    require(len(checked) == 173, (mode, spelling, len(checked)))
    require(stock == ({"to_json": 9, "to_jsonb": 9} if mode == "explicit" else {}), (mode, spelling, stock))
    return dict(stages=stages, transitions=changes, stockCertificates=stock, executableTransitions=checked_changes,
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
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items)
            and set(sources).isdisjoint(item[-1] for item in audit.cases()), "JSON programs changed or overlap audit")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED and len(set(rendered)) == len(items), "JSON rendering changed")
        if mode == "fresh":
            observations = oracle(bins, items, rendered)
            require(fingerprint(observations) == NATIVE, "native PostgreSQL JSON observations changed")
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
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (audit, arrays, bodies)},
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), pairs=len(items),
                sourcesSha256=SOURCES, canonicalSha256=RENDERED, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                callsPerSpelling=sum(call is not None for _, call in observations), profiles=profiles)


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
    print(report["pairs"], "JSON programs,", report["callsPerSpelling"], "calls per spelling,",
          report["profiles"]["fresh"]["source"]["transitions"])
