#!/usr/bin/env python3
"""Check PostgreSQL parameter zero at parsing, analysis, registration and first use."""

from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES
from check_domain_production_pairs_cli import typed
from check_guarded_utility_syntax_cli import describe
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require, strict_json
from check_postgresql_raw_actions_cli import compile_oracle, digest
from check_postgresql_typed_script_cli import native_counts
from check_sql_polymorphic_families_cli import assurance

# Reviewed before sending either spelling to the private server.
REVIEWED = "3c4fd33d3eb577141136ebaf9759cf6fc6829a01f93fc2dd95cdafcf6fc2e9de"


def cases():
    """Each SQLSTATE belongs to the indicated PostgreSQL stage."""
    for query in [
        "SELECT $0", "SELECT $00", "SELECT $000::int", "SELECT $0::int",
        "SELECT CAST($000 AS bigint)", "SELECT $0 + $1::int", "SELECT $0 = $0",
        "SELECT $0 + absent", "VALUES ($0::int)", "SELECT $0::text UNION SELECT 1",
        "SELECT $0 WHERE false", "SELECT (SELECT $0::int)", "SELECT 12 LIMIT $0",
        "SELECT 1 FROM (SELECT $0) v", "SELECT 1 WHERE $0::bool",
        "SELECT 1 ORDER BY $0::int", "WITH v AS (SELECT $0::int) SELECT * FROM v",
    ]:
        yield query, "analysis", "42P02"
    yield "SELECT $0 FROM absent", "analysis", "42P01"
    yield "SELECT absent + $0", "analysis", "42703"
    yield "SELECT $0::absent", "analysis", "42704"
    yield "SELECT '$0'", "analysis", "00000"
    yield "SELECT 1 /* $0 */", "analysis", "00000"
    for definition in [
        "PREPARE p AS SELECT $0::int", "PREPARE p(int) AS SELECT $0::int",
        "CREATE FUNCTION foo(i int) RETURNS int LANGUAGE sql AS $$SELECT $0::int$$",
        "CREATE FUNCTION foo(i int) RETURNS int LANGUAGE sql RETURN $0",
        "CREATE FUNCTION foo() RETURNS int LANGUAGE SQL AS $$SELECT $0$$",
    ]:
        yield definition, "registration", "42P02"
    yield "PREPARE p AS SELECT $1::int", "registration", "00000"
    yield "CREATE FUNCTION foo(i int) RETURNS int LANGUAGE SQL AS $$SELECT $1$$", "registration", "00000"
    for cmd in ["PERFORM $0", "EXECUTE 'SELECT $0::int'", "EXECUTE 'SELECT $0::int' USING 1,2"]:
        yield f"DO $$BEGIN {cmd}; END$$", "inline", "42P02"
    yield 'DO $$DECLARE "$0" int := 7; BEGIN ASSERT $0 = 7; END$$', "inline", "00000"
    for kind in ("int", "anyelement", "anycompatible"):
        sql = f"CREATE FUNCTION foo(i {kind}) RETURNS {kind} LANGUAGE plpgsql AS $$BEGIN RETURN $0; END$$"
        yield sql, "invocation", "42P02" if kind == "int" else "00000"


def forms(binary, path):
    rows = list(cases())
    queries = [q for q, _, _ in rows]
    first = typed(binary, path, queries, None)
    canonical = [x["canonical"] for x in first]
    again = typed(binary, path, canonical, None)
    for (query, _, _), item, replay in zip(rows, first, again, strict=True):
        require(item["source"] == query.removesuffix(" /* $0 */") and item["canonical"] == replay["canonical"]
                and item["ast"] == replay["ast"], ("round trip", query, item["canonical"]))
    param = first[3]["ast"]["query"]["query"]["body"]["select"]["items"][0]["expr"]["arg"]
    require(param == {"constructor": "parameter", "parameter": {"numbered": {"index": 0}}}, param)
    pairs = [(q, c, stage, state) for (q, stage, state), c in zip(rows, canonical, strict=True)]
    require(fingerprint(pairs) == REVIEWED, ("unreviewed zero parameter examples", fingerprint(pairs)))
    return pairs


def observe(db, text, stage):
    import psycopg
    db.execute("DEALLOCATE ALL")
    state, fields = describe(db, text)
    if stage == "analysis":
        return state, fields
    require(state == "00000", ("utility failed during Parse", text, state))
    attempted = False
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            if stage == "invocation":
                attempted = True
                require(db.execute("SELECT foo(2)").fetchall() == [(None,)], ("unexpected call result", text))
        return "00000", []
    except psycopg.Error as error:
        require(stage != "invocation" or attempted, ("CREATE failed before invocation", text, error))
        return error.sqlstate, []


def check(row, state, tier, stage, text):
    positive, negative = ("checked", "rejected") if tier == "checked" else ("valid", "invalid")
    if stage == "inline" and tier == "typed":
        require(row["inlineCompilation"]["status"] == "valid", row)
    if stage == "invocation":
        creation = row if tier == "typed" else row["creationAssurance"]
        require(creation["status"] == positive, ("registration", text, creation))
        if tier == "typed":
            row = row["bodyAssurance"]
        proof = row["zeroReturn"]
        kind = next((t for t in ("anyelement", "anycompatible") if t in text), "integer")
        require(proof["parameter"] == 0 and proof["arguments"] == [2] and proof["argumentTypes"] == ["integer"]
                and proof["sqlstate"] == (None if state == "00000" else state)
                and proof["resultIsNull"] is (True if state == "00000" else None)
                and proof["declaredType"] == kind
                and row["externalConditions"], (text, proof))
    if state == "00000":
        require(row["status"] == positive, (text, tier, row))
        return
    # The general table and column lookup judgments use internal codes.
    binding = {"42P01": "relation_binding", "42703": "column_binding"}
    expected = binding.get(state, "postgresql." + state)
    if tier == "checked" and state in binding:
        expected = "expanded.rejected"
        require("absent" in row["diagnostic"]["message"], row)
    require(row["status"] == negative and row["diagnostic"]["code"] == expected, (text, tier, row))


def run(args, tmp):
    binary = args.binary.resolve()
    before = digest(binary)
    path = tmp / "schema.json"
    pairs = forms(binary, path)
    malformed = ["SELECT $0_1", "SELECT $0x", "SELECT $", "SELECT $0_"]
    all_sql = list(dict.fromkeys(q for pair in pairs for q in pair[:2]))
    bins = args.local_bin.resolve()
    with connection(args) as pg:
        version, raw = native_counts(pg, compile_oracle(bins, tmp), all_sql + malformed)
    require(version == "160015" and all(raw[q] == "00000|1" for q in all_sql), "raw parser drift")
    for q in malformed:
        p = subprocess.run([binary, "--postgres-typed"], input=q, capture_output=True, text=True, timeout=30)
        require(raw[q] == "42601" and strict_json(p.stdout)["status"] == "grammar-rejected", q)

    observations, counts = [], Counter()
    with local_cluster(bins) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        for source, form, stage, state in pairs:
            a, b = (observe(db, q, stage) for q in (source, form))
            require(a == b and a[0] == state, (source, a, b, state))
            observations.append(a)
            counts[stage + "/" + state] += 1

    checks = 0
    for schema in (None, {"tables": []}):
        for index in (0, 1):
            docs = typed(binary, path, [pair[index] for pair in pairs], schema)
            for pair, item in zip(pairs, docs, strict=True):
                text, stage, state = pair[index], pair[2], pair[3]
                check(item["static"], state, "typed", stage, text)
                for tier in ("contract", "checked"):
                    check(assurance(binary, text, tier, path if schema else None), state, tier, stage, text)
                    checks += 1
    for tier in ("contract", "checked"):
        for query in ("SELECT $0::int", "SELECT $1::int, $0", "SELECT $1::int"):
            p = subprocess.run([binary, "--assurance", tier, "--param-types", "integer"],
                               input=query, capture_output=True, text=True, timeout=30)
            doc = strict_json(p.stdout)
            require(not p.stderr and p.returncode == EXIT_CODES[doc["status"]], query)
            check(doc, "42P02" if "$0" in query else "00000", tier, "analysis", query)
            checks += 1
    require(digest(binary) == before, "parser changed")
    return dict(binarySha256=before, driverSha256=digest(Path(__file__)), postgresSha256=digest(bins / "postgres"),
                serverVersion=int(version), pairs=len(pairs), pairsSha256=REVIEWED, malformed=len(malformed),
                observationsSha256=fingerprint(observations), native=counts, assuranceChecks=checks)


if __name__ == "__main__":
    args = arguments()
    with TemporaryDirectory(prefix="sqlean-zero-") as folder:
        report = run(args, Path(folder))
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["pairs"], "parameter pairs,", report["assuranceChecks"], "assurance checks")
