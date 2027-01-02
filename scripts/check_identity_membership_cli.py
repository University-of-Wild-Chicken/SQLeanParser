#!/usr/bin/env python3
"""Compare the expressions.sql IN and NOT IN calls with their PL/pgSQL definitions installed."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from audit_supplied_statements import population
from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_identity_explain_cli import context, paired
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest

PROFILE = "sqlean-pg16-installed-identity-membership-v0.1"
FILE = "src/test/regress/sql/expressions.sql"
FIXTURE = ROOT / "fixtures/statement_families/sources/postgres" / FILE
SOURCE = "74fe833c16e9f6faf297962bb8af947d00341c9d5a91b7c50dc3ad87ee8cd573"
LINES = [*range(118, 125), *range(126, 134)]
RESULTS = [True, None, None, True, None, None, True, False, True, None, False, None, None, None, False]
SYNTAX = "a34a0a4c0a49168035cb625560b0df164ffcf6b26d5f4a26eb7b70d46ab376dd"
CONTROL = "b8ce6cc391a956f84323299d1baa8b05a7784055d7ca9bdfc2b82af99783267d"
NATIVE = "dca5291e9c0ebbcb0b8be8b69cd2b4de11cac8dbe305a9863275e404e46063e5"
PRIOR = [
    dict(assurance="declarative", diagnostic=dict(code="function_signature",
         message="User-defined functions and other built-ins require a separate signature profile"),
         evidence="none", profile="sqlean-basic-select-v0.37", status="unsupported"),
    dict(assurance="executable", diagnostic=dict(code="expanded.rejected",
         message="unsupported scalar function/conditional signature"), evidence="none",
         profile="sqlean-expanded-v0", status="rejected"),
]
# Keep boundary checks separate from the fifteen upstream inputs.
EXTRAS = [
    ("SELECT public.return_int_input(-2147483648) IN (0, -2147483648, NULL) AS matched", True),
    ("SELECT return_int_input(2147483647) NOT IN (2147483646, NULL::int)", None),
    ("SELECT return_int_input(0) IN (1, 2, 2)", False),
    ("SELECT return_int_input(2) NOT IN (NULL, 2, 2)", False),
    ("SELECT return_text_input('') IN ('A', NULL, '')", True),
    ("SELECT return_text_input('A') NOT IN ('a', 'aa')", True),
    ("SELECT return_text_input(NULL::text) IN ('a', NULL)", None),
    ("SELECT public.return_text_input('a ') IN ('a', NULL)", None),
]


def select(report):
    require(digest(FIXTURE) == SOURCE, "Changed expressions.sql")
    lines = FIXTURE.read_text().splitlines()
    rows = {r["locations"][0][1]: r for r in population(report).values() if r["locations"][0][0] == FILE}
    helpers = ["\n".join(lines[i-1:i+4]) for i in (106, 112)]
    queries = [lines[i-1] for i in LINES]
    require([rows[i]["sql"] for i in (106, 112, *LINES)] == helpers + queries, "Changed statements")
    return helpers, queries, [rows[i]["canonical"] for i in LINES]


def kinds(query):
    text = "return_text_input" in query
    return ("return_text_input" if text else "return_int_input", 25 if text else 23,
            " not in " in query.lower(), "matched" if " AS matched" in query else "?column?")


def check(pair, query, value):
    callee, oid, negated, label = kinds(query)
    contract, executable = pair
    expected = dict(schema="public", callee=callee, typeOid=oid, negated=negated, value=value)
    require(contract["assurance"] == "declarative" and contract["evidence"] == "declarative-derivation"
            and contract["status"] == "valid" and contract["profile"] == PROFILE
            and contract["typePrecision"] == "exact" and contract["catalogUnchanged"]
            and contract["outputColumns"] == [dict(name=label, type="bool", nullable=value is None)]
            and contract["outputCollations"] == [None] and contract["externalConditions"]
            and contract["identityMembership"] == expected and contract["identityMembership"]["value"] is value
            and "diagnostic" not in contract and "outputCatalog" not in contract, (query, contract))
    require(executable == dict(contract, assurance="executable", evidence="checker-acceptance",
                               status="checked", typePrecision="family"), (query, executable))


def observe(db, sql, label):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            result = db.execute(sql, prepare=False)
            require([(c.name, c.type_code) for c in result.description] == [(label, 16)], sql)
            (value,), = result.fetchall()
            return ["00000", label, 16, value]
    except psycopg.Error as exc:
        return [exc.sqlstate]


def native(bins, definitions, sql, printed, expected):
    observed = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path TO public")
        require(db.execute("SELECT current_schemas(true)").fetchone()[0] == ["pg_catalog", "public"], "path")
        for key, ddls in definitions.items():
            outcomes = []
            with db.transaction(force_rollback=True):
                for ddl in ddls:
                    db.execute(ddl)
                for q, canonical, value in zip(sql, printed, expected, strict=True):
                    label = kinds(q)[-1]
                    one, two = (observe(db, s, label) for s in (q, canonical))
                    require(one == two, (q, canonical, one, two))
                    if key == "empty":
                        require(one == ["42883"], (key, q, one))
                    elif key == "changed":
                        # The altered function returns NULL for every integer input.
                        require(one == ["00000", label, 16, value if kinds(q)[1] == 25 else None], (key, q, one))
                    else:
                        require(one == ["00000", label, 16, value], (key, q, one))
                    outcomes.append(one)
            observed[key] = outcomes
    return observed


def controls(definitions, sql):
    integer, text = definitions
    installed = context(dict(tables=[]), *definitions)
    yield "open", dict(tables=[]), sql
    yield "empty", context(dict(tables=[])), sql
    yield "changed", context(dict(tables=[]), integer.replace("return $1;", "return NULL;"), text), sql[:6]
    for key, ddl in [
        ("computed", integer.replace("return $1;", "return $1 + 1;")),
        ("volatile", integer.replace("stable", "volatile")),
        ("wrong-type", integer.replace("int)", "bigint)")),
        ("schema", integer.replace("public.", "elsewhere.")),
    ]:
        yield key, context(dict(tables=[]), ddl), sql[:1]
    yield "path", dict(installed, routineRegistry=dict(installed["routineRegistry"], searchPath=["elsewhere"])), sql[:1]
    yield "variables", dict(installed, rawModeVariables=["x"]), sql[:1]
    yield "overload", context(dict(tables=[]), integer, text.replace("return_text_", "return_int_")), sql[:1]
    yield "clauses", installed, [
        "SELECT return_int_input(1) IN (1, 2147483648)",
        "SELECT return_int_input(1) IN (1, 1+2)",
        "SELECT return_int_input(1) IN (1, 2) WHERE true",
        "SELECT return_int_input(1) IN (1, 2), 0",
        "SELECT return_int_input(1) IN ('1', '2')",
        "SELECT return_int_input(1) IN (1, return_int_input(2))",
        "SELECT return_text_input('a') IN ('a' COLLATE \"C\", 'z')",
    ]


def run(args, path):
    binary = digest(args.binary)
    postgres = digest(args.local_bin / "postgres")
    helpers, original, rendered = select(args.vendored_report)
    definitions = [s.replace("create function ", "create function public.") for s in helpers]
    queries, values = original + [q for q, _ in EXTRAS], RESULTS + [v for _, v in EXTRAS]
    path.write_text('{"tables":[]}')
    docs = typed(args.binary, path, definitions + queries)
    syntax = fingerprint([[d["ast"], d["canonical"]] for d in docs])
    printed = [d["canonical"] for d in docs[2:]]
    require(printed[:len(original)] == rendered, "Changed upstream canonical forms")
    emitted = [d["canonical"] for d in docs[:2]]
    require(syntax == SYNTAX, ("changed syntax", syntax))
    modified = [definitions[0].replace("return $1;", "return NULL;"), definitions[1]]
    installs = dict(empty=[], source=helpers, qualified=definitions, printed=emitted, changed=modified)
    observations = native(args.local_bin, installs, queries, printed, values)
    require(fingerprint(observations) == NATIVE, ("changed native results", fingerprint(observations)))
    installed = {}
    for key, ddls, group in [
        ("qualified", definitions, list(range(len(queries)))),
        ("printed", emitted, list(range(len(original)))),
        ("reversed", definitions[::-1], [0, 6]),
        ("int", definitions[:1], [0, 4, 7]),
        ("text", definitions[1:], [6, 14]),
    ]:
        pairs = paired(args.binary, path, context(dict(tables=[]), *ddls), [queries[i] for i in group])
        for i, reports in zip(group, pairs, strict=True):
            if args.before:
                require(reports[0] == PRIOR, (queries[i], reports[0]))
            else:
                check(reports[0], queries[i], values[i])
        installed[key] = [reports[0] for reports in pairs]
    retained = {}
    for key, schema, batch in controls(definitions, original):
        pairs = paired(args.binary, path, schema, batch)
        require(all(r["profile"] != PROFILE and "identityMembership" not in r for p in pairs for r in p[0]),
                ("unexpected new decision", key))
        retained[key] = [schema, batch, [p[0] for p in pairs]]
    require(fingerprint(retained) == CONTROL, ("changed controls", fingerprint(retained)))
    require(digest(args.binary) == binary and digest(args.local_bin / "postgres") == postgres, "changed binaries")
    count = sum(map(len, installed.values()))
    controls_count = sum(len(p[1]) for p in retained.values())
    rows = [dict(line=line, callee=kinds(q)[0], negated=kinds(q)[2], value=v)
            for line, q, v in zip(LINES, original, RESULTS, strict=True)]
    return dict(binarySha256=binary, postgresSha256=postgres, postgresCommit=COMMIT, serverVersion=160015,
                driverSha256=digest(Path(__file__)), fixtureSha256=SOURCE, syntaxSha256=syntax,
                installedSha256=fingerprint(installed), controlsSha256=CONTROL, nativeSha256=NATIVE,
                priorSha256=fingerprint({k: [PRIOR] * len(v) for k, v in installed.items()}),
                before=args.before, statements=rows, extraQueries=len(EXTRAS),
                resultCounts=Counter(json.dumps(r["value"]) for r in rows),
                installedContexts={k: len(v) for k, v in installed.items()}, controls=controls_count,
                nativeChecks=len(installs)*len(queries)*2, assuranceChecks=(count+controls_count)*4)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--vendored-report", type=Path, required=True)
    cli.add_argument("--report-json", type=Path)
    cli.add_argument("--before", action="store_true")
    args = cli.parse_args()
    with TemporaryDirectory(prefix="sqlean-in-") as temp:
        report = run(args, Path(temp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("PL/pgSQL identity membership", report["resultCounts"], report["installedContexts"], report["controls"])


if __name__ == "__main__":
    main()
