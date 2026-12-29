#!/usr/bin/env python3
"""Check closed SELECTs whose session calls occur only outside the targets."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_session_parameters_cli as params
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_session_arrays_cli import compare


def clause_cases():
    # The projection has no session call. Parse and Describe never execute it.
    for target, condition in [
        ("1", "current_setting($1)=$2"),
        ("1", "has_table_privilege($1,$2)"),
        ("1", "current_schemas($1) && ARRAY['pg_catalog']::name[]"),
        ("$1::name", "current_schemas(true) @> ARRAY[$1]"),
        ("$1", "current_database()=$1"),
        ("1", "pg_collation_for($1) IS NULL"),
        ("1", "current_schemas($1)"),
        ("1", "pg_my_temp_schema()=$1"),
        ("1", "current_setting($2) IS NOT NULL"),
        ("1", "current_setting($1,$1)='x'"),
        ("true AS ok", "current_setting($1,true) IS NULL"),
        ("1", "NOT (current_setting($1)='off')"),
        ("$1::name AS k, $2::text AS k", "current_setting($1)=$2"),
        ("1", "current_setting($1, 'bad') IS NULL"),
        ("1", "pg_catalog.current_schemas($1) = $2"),
        ("1", "current_schemas($1) @> ARRAY[$2]"),
        ("ARRAY[$1]::name[] AS names", "current_schemas(true) @> ARRAY[$1]"),
        ("1", "current_schemas($1) && ARRAY[]"),
        ("1", "current_setting($0) IS NULL"),
        ("$1", "current_setting($1)=$2"),
        ("1", "pg_has_role($1,$2) OR has_schema_privilege($1,$3)"),
    ]:
        yield "control" if "$0" in condition else "where", f"SELECT {target} WHERE {condition}"
    for target, clause in [
        ("'x'", "current_setting($1)"),
        ("1", "current_schemas($1) LIMIT $1"),
        ("1", "current_setting($1), 2"),
        ("$1::text", "current_setting($1)"),
        ("1", "current_setting($1) DESC NULLS LAST OFFSET $3 LIMIT $2"),
        ("$1", "pg_my_temp_schema()=$1"),
        ("1", "pg_catalog.current_schemas($1), current_setting($2,$1)"),
    ]:
        yield "order", f"SELECT {target} ORDER BY {clause}"
    for position, tail in [
        ("limit", "pg_my_temp_schema() OFFSET $1"),
        ("offset", "pg_my_temp_schema() LIMIT $1"),
        ("offset", "current_setting($1)"),
        ("limit", "current_setting($1)::int"),
        ("offset", "current_setting($1)::int LIMIT $1"),
        ("limit", "current_schemas($1) OFFSET $1"),
        ("offset", "current_setting($1)::int"),
    ]:
        yield position, f"SELECT 1 {position.upper()} {tail}"


def unparameterized():
    # The array syntax occurs exclusively in a clause. The projection
    # by itself requires neither parameter inference nor a session.
    for clause in (
        "WHERE pg_collation_for(ARRAY[current_user::text]) IS NULL",
        "WHERE pg_collation_for(ARRAY[true]) IS NOT NULL",
        "ORDER BY pg_collation_for(ARRAY[current_user])",
        "LIMIT pg_collation_for(ARRAY[current_user])",
        "OFFSET pg_collation_for(ARRAY[current_user::text])::int",
    ):
        yield "closed", f"SELECT 1 {clause}"
    # The declarative tier already decided these rows. Preserve it
    # exactly and require the independent executable checker to agree.
    for clause in (
        "WHERE current_schemas(true) && ARRAY[current_user]",
        "WHERE current_schemas(true) @> ARRAY['public']::name[]",
        "WHERE current_schemas(true) @> ARRAY['public']",
        "WHERE current_schemas(false) = ARRAY[true]",
    ):
        yield "executable", f"SELECT 1 {clause}"


def controls():
    for target, tail in [
        ("1", "FROM pg_type WHERE current_setting($1)=$2"),
        ("1", "WHERE other.current_setting($1)=$2"),
        ("1", "WHERE $1"),
        ("1", "ORDER BY current_schemas($1) USING <"),
        ("1", "WHERE current_database()='postgres'"),
        ("current_setting($1)", "WHERE $1 IS NULL"),
        ("1", "GROUP BY current_setting($1)"),
        ("1", "LIMIT $1"),
        ("1", "OFFSET $1"),
    ]:
        yield "control", f"SELECT {target} {tail}"


PREVIOUS_BINARY = "1774aa23ff5143a374d96a178dffdfbad82dae61e6e878868b00e0f2cd5f40f8"
SYNTAX = "c098b009e4799f1c5f44a40ee88f7ff4632aa3ea264b95dc42d95a7b4c9ef7a2"
NATIVE = "888105f160f2a6da5c4672d44e3fc08926e8a3058665e347ff31df5cfde931b1"
BEFORE = "5e92a510a70e67b7407e8d998faceeb511d932eaf0de354b8df6993cfa5bb0b6"
PRESERVED = "97979d4f654aaf2653c80ec1407bed5fae9be075ca99b4da87c2ec215dcd6073"
NEGATIVE_CHECKED = "d21b6353d62edf2be6c48196b1acbd8986d01543fc84c3cab68eed43b5547a80"
PROFILES = {"fresh": None, "explicit": {"tables": []}, "rich": {"tables": [], "rawModeVariables": ["v"]}}


def inspect_case(sql, answer, observation):
    code, _, fields = observation
    require(answer["profile"] == params.PROFILE and answer["assurance"] == "declarative"
            and answer["externalConditions"] and "16.15" in " ".join(answer["externalConditions"]),
            ("expected Parse inference", sql, answer))
    kind = compare(answer, observation, sql)
    require(kind == ("descriptor" if code == "00000" else "sqlstate"), (sql, kind, code))
    if code == "00000":
        # These outputs are parameters, casts or constants with the
        # stock collation of their resolved types. Describe omits it.
        labels = {16: None, 19: "C", 23: None, 25: "default", 1003: "C"}
        require(answer["outputCollations"] == [labels[t] for _, t in fields], (sql, answer))
    return answer["priorDiagnostic"]["code"]


def independent(binary, path, sql, contract, observation):
    state, inputs, fields = observation
    require(not inputs and params.direct(binary, path, sql, "contract") == contract, (sql, contract))
    actual = params.direct(binary, path, sql, "checked")
    if state == "00000":
        expected = dict(assurance="executable", catalogUnchanged=True, evidence="checker-acceptance",
                        outputColumns=[dict(name="?column?", type="int", nullable=False)],
                        profile="sqlean-expanded-v0", status="checked", typePrecision="family")
        require(fields == [("?column?", 23)] and contract["status"] == "valid" and actual == expected,
                ("checked WHERE", sql, contract, actual, observation))
    else:
        require(state == "42883" and contract["status"] == "invalid" and actual["status"] == "rejected"
                and actual["diagnostic"]["code"] == "expanded.rejected", (sql, observation, actual))
    return actual


def run(opts, path):
    binary = opts.binary.resolve()
    before = digest(binary)
    cases = [*clause_cases(), *controls(), *unparameterized()]
    texts = [sql for _, sql in cases]
    parsed = typed(binary, path, texts, None)
    pairs = [(sql, it["canonical"]) for sql, it in zip(texts, parsed, strict=True)]
    forms = [sql for pair in pairs for sql in pair]
    require(len(set(texts)) == 53 and fingerprint(pairs) == SYNTAX, "changed source or rendering")
    with local_cluster(opts.local_bin.resolve()) as conn:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        observed = [params.observe(conn, sql) for sql in forms]
    require(observed[::2] == observed[1::2] and fingerprint(observed) == NATIVE,
            "changed Parse or Describe observations")
    preserved, previous, profiles = [], [], {}
    for mode, schema in PROFILES.items():
        answers = params.paired(binary, path, forms, schema)
        prior, negative, checks = [], [], Counter()
        states, reasons, clauses = Counter(), Counter(), Counter()
        for i, ((clause, src), pair) in enumerate(zip(cases, pairs, strict=True)):
            a, b = answers[2*i:2*i+2]
            if clause == "executable" and mode != "rich":
                replies = [independent(binary, path if schema else None, sql, a, observed[2*i])
                           for sql in pair]
                require(replies[0] == replies[1], ("checked spelling drift", src))
                checks[replies[0]["status"]] += 1
                if observed[2*i][0] != "00000":
                    negative.append(replies)
            if mode == "rich" or clause in {"control", "executable"}:
                preserved.extend([a, b])
                prior.extend([a, b])
                continue
            observation = observed[2*i]
            reasons[inspect_case(src, a, observation)] += 1
            states[observation[0]] += 1
            clauses[clause] += 1
            for sql, answer in zip(pair, (a, b), strict=True):
                params.tiers(binary, path if schema else None, sql, answer)
                prior.append(params.previous(answer))
        previous.append(prior)
        if mode != "rich":
            require(reasons == {"parameter_binding": 32, "function_signature": 7}, (mode, reasons))
            require(checks == {"checked": 2, "rejected": 2} and fingerprint(negative) == NEGATIVE_CHECKED,
                    ("independent negatives changed", negative))
            profiles[mode] = dict(states=states, priorDiagnostics=reasons, clauses=clauses, independent=checks,
                                  reportsSha256=fingerprint(answers))
    require(len(preserved) == 162 and fingerprint(preserved) == PRESERVED and fingerprint(previous) == BEFORE,
            ("prior declaration, expression or profile changed", fingerprint(preserved), fingerprint(previous)))
    require(digest(binary) == before, "changed binary during replay")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), priorBinarySha256=PREVIOUS_BINARY,
                serverVersion=160015, postgresSha256=digest(opts.local_bin / "postgres"), pairs=len(pairs),
                pairsSha256=SYNTAX, nativeSha256=NATIVE, previousSha256=BEFORE, retainedSha256=PRESERVED,
                nativeParseAttempts=len(forms), retainedReports=len(preserved), profiles=profiles,
                changedPerProfile=39, additionallyCheckedPerProfile=2, assuranceChecks=(39+4)*2*2*2)


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.parent.mkdir(exist_ok=True, parents=True)
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["changedPerProfile"], "session clause decisions per profile,", report["assuranceChecks"],
          "direct checks,", report["retainedReports"], "unchanged reports")
