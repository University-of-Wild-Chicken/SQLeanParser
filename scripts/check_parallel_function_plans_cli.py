#!/usr/bin/env python3
"""Check installed int4 PL/pgSQL calls in native EXPLAIN and its SELECT child on PostgreSQL 16.15."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_identity_explain_cli import child, context, paired
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_explain_cli import FORMS, INPUT, INPUT_SHA, select
from check_regression_tables_cli import describe, verify

PRIOR = "e464a029b1e0b085aced91167b9b0514b5ba14f6d51eb0e470630d7a4f379d20"
PROFILE = "sqlean-pg16-parallel-int4-call-v0.1"
EXPLAIN = "sqlean-pg16-explain-v0.1"
SOURCE = ROOT / "fixtures/statement_families/sources/postgres"
SITES = {
    # One SQL text occurs twice, either side of CREATE OR REPLACE.
    "unsafe": (438, 138, 131, 135, "distinct_func", "a", "unsafe", "distinct", None),
    "safe": (438, 149, 142, 146, "distinct_func", "a", "safe", "distinct", None),
    "restricted": (449, 83, 5, 6, "sp_parallel_restricted", None, "restricted", "projection", None),
    "group": (452, 97, 5, 6, "sp_parallel_restricted", None, "restricted", "grouped-sum", None),
    "add": (472, 277, 270, 275, "sp_simple_func", "var1", "safe", "projection", 10),
}
COLUMNS = {438: [("distinct_func", 23, False)], 449: [("sp_parallel_restricted", 23, True)],
           452: [("sum", 20, True)], 472: [("ten", 23, True), ("sp_simple_func", 23, True)]}
VALUES = {438: [(1,)], 449: [(2,), (5,)], 452: [(4,), (5,), (None,)], 472: [(2, 12), (12, 22)]}
PLAN = ["00000", [["QUERY PLAN", 25, -1]]]
ABSENT = ["42883", None]
AMBIGUOUS = "EXPLAIN (COSTS OFF) SELECT ten, sp_parallel_restricted(ten) AS ten FROM tenk1 ORDER BY ten;"
INPUTS = "2130771c654407b8f307c6e80c659851adfa630b9a02b82c58c2f9d36012d0d1"
SYNTAX = "c56a80d5e3c28d3c88ce85c976cdb299ccaad7ba063409e9869d3272fa55e282"
NATIVE = "4dab2fb82d67d679670ae140b341746badbb4766b91c3bcd24401416a8cb2161"
BEFORE = "6ba9c3380e48c9f82c9c641333b36a1d693b36ad02b4dab61e747ad8aa7c1561"
GUARDS = "5c3f8da90a3eafecad61a758c3638de305d857596682cf326998ad9564dddf0c"


def inputs(report):
    require(digest(INPUT) == INPUT_SHA, "changed table inventory")
    tables = json.loads(INPUT.read_bytes())["schema"]
    plans = select(report, tables)
    cases = {}
    for label, (i, site, first, last, name, parameter, safety, kind, addend) in SITES.items():
        row = plans[i]
        sql = row["sql"]
        path = "src/test/regress/sql/" + ("select_distinct.sql" if i == 438 else "select_parallel.sql")
        require([path, site] in [loc[:2] for loc in row["locations"]], ("missing use", i, site))
        lines = (SOURCE / path).read_text().splitlines(keepends=True)
        source = "".join(lines[first-1:last]).strip()
        require(source.count(name + "(") == 1 and source.endswith(";"), ("definition", first, source))
        helper = source.replace(name + "(", "public." + name + "(")
        call = dict(schema="public", callee=name, safety=safety, inputOid=23, resultOid=23, kind=kind, addend=addend)
        cases[label] = dict(index=i, file=path, line=site, declarationLine=first, parameter=parameter,
                            source=source, helper=helper, sql=sql, printed=row["canonical"], call=call)
    require(fingerprint(cases) == INPUTS, ("changed parallel inputs", fingerprint(cases)))
    return tables, cases


def syntax(binary, path, tables, cases):
    path.write_text(json.dumps(tables))
    pin = []
    for label, case in cases.items():
        sql = case["sql"]
        before = typed(binary, path, [case["helper"], sql, child(sql)])
        printed = [doc["canonical"] for doc in before]
        after = typed(binary, path, printed)
        require(printed[1:] == [case["printed"], child(case["printed"])] and
                all(a[k] == b[k] for a, b in zip(before, after, strict=True) for k in ("canonical", "ast")),
                ("unstable declaration or query", label))
        case["renderedHelper"] = printed[0]
        pin.append([label, printed, [doc["ast"] for doc in before]])
    require(fingerprint(pin) == SYNTAX, ("changed helper or query AST", fingerprint(pin)))


def installed(db, case, ddl):
    db.execute(ddl)
    name = case["call"]["callee"]
    lookup = db.execute("""SELECT l.lanname, p.prokind, p.provolatile, p.proparallel,
             p.proisstrict, p.proretset, p.prorettype::oid, p.proargtypes::oid[], p.proargnames
        FROM pg_proc p JOIN pg_language l ON l.oid=p.prolang
        WHERE p.pronamespace='public'::regnamespace AND p.proname=%s""", (name,)).fetchall()
    names = [case["parameter"]] if case["parameter"] else None
    require(lookup == [("plpgsql", "f", "v", case["call"]["safety"][0], False, False, 23, [23], names)],
            ("installed routine", name, lookup))


def native(bins, tables, cases):
    observations = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for table in tables["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({cols})")
        db.execute("""INSERT INTO tenk1 (unique1,ten,stringu1) VALUES
            (2,2,'GRAAAA'),(2,12,'unused'),(5,150,'GRAAAA'),(NULL,NULL,NULL)""")
        for label, case in cases.items():
            i = case["index"]
            descriptor = ["00000", [[name, oid, -1] for name, oid, _ in COLUMNS[i]]]
            record = {}
            for mode in (None, "source", "helper", "renderedHelper"):
                with db.transaction(force_rollback=True):
                    if mode:
                        installed(db, case, case[mode])
                    for sql in (case["sql"], case["printed"]):
                        # Only pinned non-ANALYZE plans and their isolated, bounded SELECTs run.
                        require(re.match(r"^EXPLAIN\s*\([^)]+\)\s*SELECT\b", sql, re.I)
                                and not re.search(r"\bANALYZE\b", sql, re.I), ("unsafe plan", sql))
                        for form, expected in ((sql, PLAN), (child(sql), descriptor)):
                            with db.transaction(force_rollback=True):
                                result = describe(db, form)
                            require(result == (expected if mode else ABSENT), (label, form, mode, result))
                            record["absent" if mode is None else "explain" if form == sql else "select"] = result
                        if mode:
                            plan = db.execute(sql)
                            require(plan.description[0].type_code == 25 and plan.fetchall(), (label, sql))
                            values = db.execute(child(sql)).fetchall()
                            require(Counter(values) == Counter(VALUES[i]) if i == 452 else values == VALUES[i],
                                    (label, sql, values))
                            # GROUP BY carries no ordering guarantee.
                            record["rows"] = sorted(values, key=lambda r: (r[0] is None, r[0])) if i == 452 else values
            observations[label] = record
        # The two target expressions differ, so PostgreSQL cannot resolve ORDER BY.
        # Substituting the identity argument would incorrectly hide this ambiguity.
        with db.transaction(force_rollback=True):
            installed(db, cases["restricted"], cases["restricted"]["helper"])
            for text in (AMBIGUOUS, child(AMBIGUOUS)):
                with db.transaction(force_rollback=True):
                    require(describe(db, text) == ["42702", None], ("ambiguous sort", text))
                simplified = text.replace("sp_parallel_restricted(ten)", "ten")
                require(describe(db, simplified)[0] == "00000", ("collapsed sort", simplified))
    require(fingerprint(observations) == NATIVE, ("native result drift", fingerprint(observations)))
    return observations


def controls(tables, cases):
    # Preserve historical no-registry and empty-registry judgments in both forms.
    plans = [case["sql"] for label, case in cases.items() if label != "safe"]
    for label, schema in (("tables", tables), ("empty", context(tables))):
        yield label, schema, [stmt for q in plans for stmt in (q, child(q))]
    add, group = cases["add"], cases["group"]
    ddl, query = add["helper"], add["sql"]
    for label, old, new in (
        ("effect", "var1 + 10", "var1 / 0"),
        ("extra-body", "return var1", "perform 1; return var1"),
        ("wrong-input", "var1 integer", "var1 text"),
        ("wrong-return", "returns integer", "returns bigint"),
        ("other-schema", "public.", "other."),
        ("other-name", "sp_simple_func", "other_func"),
    ):
        require(ddl.count(old) == 1, (label, ddl))
        yield label, context(tables, ddl.replace(old, new)), [query, child(query)]
    installed_schema = context(tables, ddl)
    for label, schema in (
        ("extra", dict(installed_schema, rawModeVariables=[])),
        ("multiple", context(tables, ddl, group["helper"])),
        ("path", dict(tables, routineRegistry=dict(searchPath=["elsewhere"], definitions=[ddl]))),
    ):
        yield label, schema, [query, child(query)]
    yield "colliding-alias", context(tables, cases["restricted"]["helper"]), [AMBIGUOUS, child(AMBIGUOUS)]
    yield "analyze", installed_schema, [query.replace("costs off", "analyze, costs off")]
    for label, case, old, new in (
        ("wrong-field", add, "sp_simple_func(ten)", "sp_simple_func(stringu1)"),
        ("nested", add, "sp_simple_func(ten)", "sp_simple_func(sp_simple_func(ten))"),
        ("other-group", group, "group by(sp_parallel_restricted(unique1))", "group by(sp_parallel_restricted(ten))"),
    ):
        require(case["sql"].count(old) == 1, (label, case["sql"]))
        q = case["sql"].replace(old, new)
        yield label, context(tables, case["helper"]), [q, child(q)]


def guard_reports(binary, path, tables, cases):
    held = []
    for label, schema, statements in controls(tables, cases):
        results = paired(binary, path, schema, statements)
        for sql, result in zip(statements, results, strict=True):
            contract, checked = result[0]
            require(all("parallelCall" not in doc and doc.get("explainedProfile") != PROFILE
                        and doc["profile"] != PROFILE for doc in (contract, checked)), (label, sql, result))
            if label == "empty":
                verify(contract, ABSENT, sql)
            elif label in ("tables", "colliding-alias"):
                require(contract["status"] == "unsupported" and
                        contract["diagnostic"]["code"] in ("function_signature", "group_key"), (label, sql, contract))
            held.append([label, schema, sql, result])
    require(len(held) == 43 and fingerprint(held) == GUARDS, ("changed boundaries", len(held), fingerprint(held)))
    return held


def verify_result(case, sql, pair, plan, observation):
    contract, checked = pair[0]
    verify(contract, observation["explain" if plan else "select"], sql)
    require(contract["profile"] == (EXPLAIN if plan else PROFILE) and
            contract.get("explainedProfile") == (PROFILE if plan else None) and
            contract["parallelCall"] == case["call"] and contract["externalConditions"] and
            contract["catalogUnchanged"] and checked == dict(contract, status="checked", assurance="executable",
                evidence="checker-acceptance", typePrecision="family"), (sql, contract, checked))
    nullable = [False] if plan else [c[2] for c in COLUMNS[case["index"]]]
    require([c["nullable"] for c in contract["outputColumns"]] == nullable and
            contract["outputCollations"] == (["default"] if plan else [None] * len(nullable)), (sql, contract))


def replay(binary, path, tables, cases, observations, baseline):
    signature = digest(binary)
    require(not baseline or signature == PRIOR, ("wrong prior binary", signature))
    records = []
    for label, case in cases.items():
        sql = case["sql"]
        forms = [sql, child(sql)]
        for key in ("helper", "renderedHelper"):
            env = context(tables, case[key])
            results = paired(binary, path, env, forms)
            for plan, text, pair in zip((True, False), forms, results, strict=True):
                if baseline:
                    contract = pair[0][0]
                    require(contract["status"] == "unsupported" and
                            contract["diagnostic"]["code"] == ("group_key" if label == "group" else "function_signature"),
                            ("expected prior deferral", label, text, contract))
                else:
                    verify_result(case, text, pair, plan, observations[label])
                records.append([label, key, text, pair])
    report_sha = fingerprint(records)
    require(len(records) == 20 and (not baseline or report_sha == BEFORE), ("changed baseline", report_sha))
    held = guard_reports(binary, path, tables, cases)
    require(digest(binary) == signature, "parser changed during replay")
    return dict(binarySha256=signature, reportsSha256=report_sha,
                installed=Counter(pair[0][0]["status"] for _, _, _, pair in records),
                controls=Counter(pair[0][0]["status"] for _, _, _, pair in held),
                controlsSha256=fingerprint(held), typedChecks=2*(len(records)+len(held)),
                directAssuranceChecks=4*(len(records)+len(held)))


def run(args, path):
    tables, cases = inputs(args.vendored_report)
    syntax(args.binary, path, tables, cases)
    observations = native(args.local_bin, tables, cases)
    result = dict(postgresCommit=COMMIT, serverVersion=160015, postgresSha256=digest(args.local_bin / "postgres"),
                  driverSha256=digest(Path(__file__)), cohortSha256=FORMS, schemaSha256=INPUT_SHA,
                  inputsSha256=INPUTS, syntaxSha256=SYNTAX, nativeSha256=NATIVE, native=observations,
                  cases=cases, indices=sorted(COLUMNS), sourceSites=len(cases),
                  nativePlans=6*len(cases), nativeChildExecutions=6*len(cases), nativeDescriptions=16*len(cases)+4,
                  ambiguousSort=dict(sql=AMBIGUOUS, sqlstate="42702", substitutedState="00000"),
                  priorReportsSha256=BEFORE, baselineOnly=args.baseline_only)
    if args.prior_binary:
        syntax(args.prior_binary, path, tables, cases)
        result["prior"] = replay(args.prior_binary, path, tables, cases, observations, True)
    result.update(replay(args.binary, path, tables, cases, observations, args.baseline_only))
    return result


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--vendored-report", type=Path, required=True)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--prior-binary", type=Path)
    mode.add_argument("--baseline-only", action="store_true")
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as tmp:
        result = run(args, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Parallel function plans and SELECTs", result["installed"], "controls", result["controls"])


if __name__ == "__main__":
    main()
