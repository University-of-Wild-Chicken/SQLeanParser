#!/usr/bin/env python3
"""Check scalar and explicit VARIADIC JSON extraction against PostgreSQL 16.15.

Compare independent Parse/Describe, execution, SQL and PL/pgSQL creation,
first invocation and DO. Run only pinned constant programs and their pinned
canonical spellings in a private cluster.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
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
OK = "00000"
OIDS = {"json": 114, "jsonb": 3802, "text": 25}


def arguments(t):
    obj = audit.OBJECT.removesuffix("jsonb") + t
    other = "json" if t == "jsonb" else "jsonb"
    # Ordinary arguments each receive type text, even a string whose
    # contents happen to look like an array.
    for path in ("'a'::text", "'a'::varchar,'b'::char", "NULL", "'a',NULL",
                 "'a','b','-1'", "'c'", "'missing'", "'{a,b}'"):
        yield "scalar", f"{obj},{path}"
    yield "scalar", "'{}','a'"
    yield "scalar", "NULL,'a'"
    for args in ("", obj, f"{obj},1", f"{obj},ARRAY['a']", f"{obj},'a',ARRAY['b']",
                 "'{}'::text,'a'", "'bad',1"):
        yield "signature", args
    yield "literal", "'bad','a'"
    yield "cast", f"{obj},'a','x'::int"

    # VARIADIC supplies one text[] argument. PostgreSQL applies the array
    # coercion for varchar[] and bpchar[], and accepts multidimensional paths.
    for path in ("ARRAY['a','b']", "ARRAY['a'::varchar,'b'::varchar]", "ARRAY['a'::char,'b'::char]",
                 "ARRAY[NULL,'a']", "ARRAY[['a','b']]", "ARRAY[]::text[]", "NULL::text[]", "NULL",
                 "'{a,b,0}'", "'{}'", "'{a,NULL}'"):
        yield "packed", f"{obj},VARIADIC {path}"
    for args in ("'{}',VARIADIC '{a}'", "NULL,VARIADIC NULL", f"'[1,2]'::{t},VARIADIC ARRAY['99999999999999999']"):
        yield "packed", args
    for path in ("'a'::text", "1", "ARRAY[1]", "NULL::integer[]", "ARRAY[true]"):
        yield "packed-signature", f"{obj},VARIADIC {path}"
    for args in ("VARIADIC ARRAY['a']", f"{obj},'a',VARIADIC ARRAY['b']",
                 "'bad',VARIADIC ARRAY[1]", "'{}'::text,VARIADIC ARRAY['a']",
                 f"'{{}}'::{other},VARIADIC ARRAY['a']"):
        yield "packed-signature", args
    for path in ("'bad'", "'{a,}'", "'{{a},{b,c}}'"):
        yield "packed-literal", f"{obj},VARIADIC {path}"
    yield "packed-literal", "'bad',VARIADIC ARRAY['a']"
    yield "cast", f"{obj},VARIADIC '{{a,}}'::text[]"
    yield "cast", f"'bad'::{t},VARIADIC ARRAY[1]"

    # json accepts an escaped NUL, but extraction must decode it. jsonb
    # decodes during input conversion, before the extraction call is resolved.
    value = r"""'{"a":"\u0000"}'::""" + t
    yield "runtime" if t == "json" else "nul-input", f"{value},'a'"
    yield "packed-runtime" if t == "json" else "nul-input", f"{value},VARIADIC '{{a}}'"


def expressions():
    for target, expr in audit.expressions():
        if "_extract_path" in expr:
            yield "audit", expr, target
    for t in ("json", "jsonb"):
        for suffix, target in (("", t), ("_text", "text")):
            for i, (group, args) in enumerate(arguments(t)):
                prefix = "pg_catalog." if i % 3 == 0 else ""
                yield group, f"{prefix}{t}_extract_path{suffix}({args})", target


def cases():
    for group, expr, target in expressions():
        for kind, sql in arrays.programs(target, expr):
            yield group, expr, kind, sql


def prior_gap(group):
    if group == "signature":
        return "function_signature"
    if group.startswith("packed"):
        return "pg_scalar_operands"
    return None


def static_state(group):
    if group in ("signature", "packed-signature"):
        return "42883"
    if group in ("literal", "packed-literal", "cast"):
        return "22P02"
    if group == "nul-input":
        return "22P05"
    return OK


def native(db, group, kind, sql, target):
    import psycopg
    state = static_state(group)
    runtime = "22P05" if group in ("runtime", "packed-runtime") else state
    if kind == "select":
        fields = [("v", OIDS[target])] if state == OK else []
        observed = describe(db, sql)
        require(observed == (state, fields), (sql, observed, state, fields))
        if state != OK:
            return state, None, None
        # Compare the text-protocol result, including SQL NULL vs JSON null.
        value = None
        try:
            with db.transaction(force_rollback=True):
                raw = db.execute(sql).pgresult.get_value(0, 0)
                value = raw.decode() if raw is not None else None
                result = OK
        except psycopg.Error as exc:
            result = exc.sqlstate
        require(result == runtime, (sql, result, runtime))
        return state, result, value
    observed = bodies.native(db, kind, sql)
    if kind == "do":
        expected = runtime, None
    elif kind.startswith("plpgsql"):
        expected = OK, runtime
    else:
        expected = state, runtime if state == OK else None
    require(observed == expected, (sql, observed, expected))
    return *observed, None


def oracle(bins, items, rendered):
    targets = {expr: target for _, expr, target in expressions()}
    with local_cluster(bins) as db:
        require(db.execute("SHOW check_function_bodies").fetchone() == ("on",), "body validation disabled")
        observations = []
        for (group, expr, kind, sql), alt in zip(items, rendered, strict=True):
            obs = native(db, group, kind, sql, targets[expr])
            require(native(db, group, kind, alt, targets[expr]) == obs, (sql, alt, obs))
            observations.append(obs)
        return observations


def preserved(items, reports):
    # Include entire previously decided reports and all registration and
    # inline-compilation certificates for deferred PL/pgSQL expressions.
    result = []
    for (group, _, kind, sql), doc in zip(items, reports, strict=True):
        if prior_gap(group) is None:
            result.append((sql, doc))
        elif kind.startswith("plpgsql"):
            result.append((sql, {k: v for k, v in doc.items() if k != "bodyAssurance"}))
        elif kind == "do":
            result.append((sql, doc["inlineCompilation"]))
    return fingerprint(result)


SOURCES = "76e16fd44bd45808830f1cdba9b6048f992bad89e9fd7282a987af686553d29d"
RENDERED = "870d604e81762774a9feff7640c056f94a21dc80cd48bd97ed2cc0e41a574851"
SYNTAX = "056f433e4ae64f3ea444df47a01bdb73100a8a39b24cef976178c6bec2dd6e81"
NATIVE = "0e033f9955b1ad1ce64c3cd9037c8f65687b4631d6857df35b64a55dc4dd1637"
# Each pair pins all prior reports and the retained components separately.
BEFORE = {
    ("fresh", "source"): (
        "2288731cb54640a5d905fec847c3a6c8931d731d77c357ca66a7aeefbf60853f",
        "02e8a43cfbd5d8427ec58249db73bed28adca99e51405e7900dbfa25daadbd6a",
    ),
    ("fresh", "canonical"): (
        "5ea96aa314a5c753d011b95d65e1bd07e3af0489cb41f5ef9a512a967fcf5e93",
        "0e080e37c81bbf226d9e3fd32eb4dfa47e0bd247fffdf604f214e2a1b47087c1",
    ),
    ("explicit", "source"): (
        "996ec80c26f38b9a28c6ed901459a5fa324f8a14ea640ca83dc56d54ea3fa5cd",
        "3ec49a81756ab62d555e4f32241d8ab20cc75bc5efea8500d1c37fddcd838858",
    ),
    ("explicit", "canonical"): (
        "5e41cc7d07cf0ce2bcb2e180c6bd75171049ede72a0b1dfc6d631e473c84b476",
        "bc5790881401d40b021546bbda60ff918cbe708c15597ae3e4faa2cdcaea1f07",
    ),
}
CHECKED_BEFORE = {
    "fresh": "344980123d29402dbe5ee8693e702e16465a22e926f1e774f4421f0486467e7f",
    "explicit": "01f3c3c15987e9b349ac8f94531f1478c2d88f3aaef1fd82473bfe972c1d62ad",
}


def prior_executable(mode, group):
    # The compact supplied profile also lost the SQLSTATE for malformed
    # literals, even when their declarative reports were already exact.
    if prior_gap(group) or (mode == "explicit" and static_state(group) != OK):
        return "expanded.rejected"
    return "checked" if static_state(group) == OK else "postgresql." + static_state(group)


def result_code(doc):
    return doc.get("diagnostic", {}).get("code", doc["status"])


def verify_prior(binary, path, schema, mode, spelling, items, forms):
    rows = typed(binary, path, forms, schema)
    docs = [r["static"] for r in rows]
    require(fingerprint([(r["ast"], r["canonical"]) for r in rows]) == SYNTAX, "prior extraction syntax changed")
    require((fingerprint(docs), preserved(items, docs)) == BEFORE[mode, spelling],
            (mode, spelling, "prior JSON extraction reports changed"))
    checked = []
    for (group, _, kind, sql), row, doc in zip(items, rows, docs, strict=True):
        report = doc["bodyAssurance"] if kind.startswith("plpgsql") else doc
        if gap := prior_gap(group):
            require(report["status"] == "unsupported" and result_code(report) == gap, (sql, report))
        else:
            bodies.decision(report, static_state(group), sql)
        if kind == "select":
            executable = assurance(binary, row["source"], "checked", path if schema else None)
            require(result_code(executable) == prior_executable(mode, group), (mode, sql, executable))
            checked.append(executable)
    require(fingerprint(checked) == CHECKED_BEFORE[mode], (mode, spelling, "prior checked reports changed"))


def check_body(group, kind, row, obs, mode):
    if group not in ("runtime", "packed-runtime"):
        bodies.check(kind, row, obs[:2], mode)
        return
    # Parse/Describe and SQL registration succeeded. The observed 22P05
    # is an execution failure, outside the static expression judgment.
    doc, sql = row["static"], row["source"]
    bodies.decision(doc, OK, sql)
    if kind == "do":
        require(doc["inlineCompilation"]["status"] == "valid", sql)
    if kind.startswith("plpgsql"):
        require(doc["stage"] == "plpgsql-creation" and doc["bodyAssurance"]["stage"] == "plpgsql-body", sql)
        bodies.decision(doc["bodyAssurance"], OK, sql)


def check_batch(binary, path, mode, spelling, items, rows, observations):
    docs = [r["static"] for r in rows]
    targets = {expr: target for _, expr, target in expressions()}
    stages, changes, checked_changes = Counter(), Counter(), Counter()
    checked = []
    for (group, expr, kind, _), row, doc, obs in zip(items, rows, docs, observations, strict=True):
        sql = row["source"]
        if kind == "select":
            bodies.decision(doc, obs[0], sql)
            if obs[0] == OK:
                target = targets[expr]
                require(doc["outputColumns"] == [dict(name="v", type=target, nullable=True)]
                        and doc["typePrecision"] == "exact" and doc["catalogUnchanged"]
                        and doc["outputCollations"] == ["default" if target == "text" else None], (sql, doc))
            executable = arrays.executable(binary, path, row, obs[0])
            require(not doc.get("externalConditions") and not executable.get("externalConditions"), (sql, doc))
            checked_changes[prior_executable(mode, group) + "/" + result_code(executable)] += 1
            checked.append(executable)
        else:
            check_body(group, kind, row, obs, mode)
        body = kind.startswith("plpgsql")
        result = doc["bodyAssurance"] if body else doc
        stages[kind + "/" + static_state(group)] += 1
        gap = prior_gap(group)
        stage = ("body/" if body else "statement/") + gap if gap else "retained"
        changes[stage + "/" + result["status"]] += 1
    before, retained = BEFORE[mode, spelling]
    require(preserved(items, docs) == retained, (mode, spelling, "prior decisions or registrations changed"))
    require(changes == {"retained/valid": 432, "retained/invalid": 160,
                        "statement/pg_scalar_operands/valid": 348, "statement/pg_scalar_operands/invalid": 336,
                        "body/pg_scalar_operands/valid": 116, "body/pg_scalar_operands/invalid": 112,
                        "statement/function_signature/invalid": 168, "body/function_signature/invalid": 56},
            (mode, spelling, changes))
    require(len(checked) == 216, (mode, spelling, len(checked)))
    return dict(stages=stages, transitions=changes, executableTransitions=checked_changes,
                priorReportsSha256=before, reportsSha256=fingerprint(docs), retainedSha256=retained,
                executableChecks=len(checked), priorExecutableSha256=CHECKED_BEFORE[mode],
                executableSha256=fingerprint(checked))


def run(args, path):
    binary, bins, prior = args.binary.resolve(), args.local_bin.resolve(), args.prior_binary
    start = digest(binary)
    if prior:
        require(digest(prior) == PRIOR, "wrong prior executable")
    items = list(cases())
    sources = [sql for _, _, _, sql in items]
    overlap = set(sources).intersection(item[-1] for item in audit.cases())
    require(fingerprint(items) == SOURCES and len(set(sources)) == len(items) and len(overlap) == 96
            and overlap == {sql for group, _, _, sql in items if group == "audit"}, "JSON extract programs changed")
    profiles = {}
    for mode, schema in (("fresh", None), ("explicit", dict(tables=[]))):
        rows = typed(binary, path, sources, schema)
        rendered = [r["canonical"] for r in rows]
        require(fingerprint(rendered) == RENDERED and len(set(rendered)) == len(items), "JSON extract rendering changed")
        if mode == "fresh":
            observations = oracle(bins, items, rendered)
            require(fingerprint(observations) == NATIVE, "native PostgreSQL extraction observations changed")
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
    execution = Counter(obs[1] for (_, _, kind, _), obs in zip(items, observations, strict=True)
                        if kind == "select" and obs[0] == OK)
    require(calls == 880 and execution == {OK: 108, "22P05": 4}, (calls, execution))
    return dict(binarySha256=start, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                helpers={Path(m.__file__).name: digest(Path(m.__file__)) for m in (audit, arrays, bodies)},
                serverVersion=160015, postgresSha256=digest(bins / "postgres"), pairs=len(items),
                sourcesSha256=SOURCES, canonicalSha256=RENDERED, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                sharedAuditPrograms=len(overlap), callsPerSpelling=calls, executionStates=execution,
                expressionFamilies=Counter(g for g, _, _ in expressions()), profiles=profiles)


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
    print(report["pairs"], "JSON extraction programs,", report["callsPerSpelling"], "calls per spelling,",
          report["profiles"]["fresh"]["source"]["transitions"])
