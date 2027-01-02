#!/usr/bin/env python3
"""Compare installed PL/pgSQL int4 identity scans and actual PostgreSQL 16.15 planning."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re

import psycopg

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require, COMMIT
from check_postgresql_raw_actions_cli import digest
from check_regression_explain_cli import select, FORMS, INPUT, INPUT_SHA
from check_regression_tables_cli import describe, verify
from check_sql_polymorphic_families_cli import assurance

SOURCE = ROOT / "fixtures/factor_sources/sources/postgres/src/test/regress/sql/join.sql"
INPUTS = "a92c2b889603e0ec91bc4d5dab38cc240b6f8411e48325946216888fd887000c"
PROFILE = "sqlean-pg16-installed-int4-range-v0.1"
INDICES = list(range(176, 186))
BEFORE = "9a0abf8188b61b2ae5044ddd8f18fb500381e6617fa79933f828eb8c408b745d"
SYNTAX = "ab43955624f058add9bd5c4b26b96531838eee4741afe1025fbf593a5358d24f"
NATIVE = "5b17dee9c3cefdbca6bb1a30019d7728b89da24feb94cc067965b29b4d3ff6b2"
GUARDS = "6c20c2b408ee537ff433e3d1076230a235533370a4f954d49a447085a07a97a1"


def inputs(report):
    require(digest(INPUT) == INPUT_SHA, "changed table inventory")
    tables = json.loads(INPUT.read_bytes())["schema"]
    plans = select(report, tables)
    source = "".join(SOURCE.read_text().splitlines(keepends=True)[1534:1536]).strip()
    helper = source.replace("function f_immutable_int4", "function public.f_immutable_int4")
    rows = [plans[i] for i in INDICES]
    sql = [r["sql"] for r in rows]
    canonical = [r["canonical"] for r in rows]
    require(all(r["locations"][0][0] == "src/test/regress/sql/join.sql" for r in rows)
            and fingerprint([helper, sql, canonical]) == INPUTS, "changed regression calls or helper")
    return tables, source, helper, sql, canonical


def child(sql):
    start = re.search(r"\bselect\s", sql, re.I)
    require(start is not None, ("missing SELECT child", sql))
    return sql[start.start():]


def projected(sql):
    needle = "f_immutable_int4(1) x"
    require(sql.count(needle) == 1, ("unexpected scan", sql))
    return sql.replace(needle, "(SELECT 1 AS x) AS x")


def native(bins, tables, helpers, sql, canonical):
    results = {}
    with local_cluster(bins) as db:
        for table in tables["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({cols})")
        namespace = "public"
        db.execute(f"SET search_path={namespace}")
        for mode, ddl in helpers.items():
            with db.transaction(force_rollback=True):
                if ddl is not None:
                    db.execute(ddl)
                    lookup = db.execute(f"""SELECT lanname, p.provolatile, p.proretset, p.prorettype::oid,
                        p.proargtypes::oid[], p.proargnames FROM pg_proc p JOIN pg_language l ON l.oid=p.prolang
                        WHERE p.oid='{namespace}.f_immutable_int4(integer)'::regprocedure""").fetchone()
                    require(lookup == ("plpgsql", "i", False, 23, [23], ["i"]), (mode, lookup))
                records = []
                for i, source, rendered in zip(INDICES, sql, canonical, strict=True):
                    pair = []
                    for text in (source, rendered):
                        with db.transaction(force_rollback=True):
                            ex = describe(db, text)
                        with db.transaction(force_rollback=True):
                            sub = describe(db, child(text))
                        expected = "42883" if ddl is None else "22012" if mode == "division" else "00000"
                        try:
                            with db.transaction(force_rollback=True):
                                plan = db.execute(text)
                                require(plan.description[0].type_code == 25 and plan.fetchall(), (i, text))
                                state = "00000"
                        except psycopg.Error as exc:
                            state = exc.sqlstate
                        require(state == expected, (mode, text, expected, state))
                        if ddl is None:
                            require(ex == sub == ["42883", None], (text, ex, sub))
                        else:
                            require(ex == ["00000", [["QUERY PLAN", 25, -1]]] and sub[0] == "00000",
                                    (mode, text, ex, sub))
                            require(sub == describe(db, child(projected(source))), ("descriptor drift", i))
                        pair.append([ex, sub, state])
                    require(pair[0] == pair[1], ("native rendering drift", mode, i))
                    records.append(pair[0])
                results[mode] = records
    require(results["source"] == results["qualified"] == results["printed"], "helper rendering drift")
    require(fingerprint(results) == NATIVE, ("native planning drift", fingerprint(results)))
    return results


def context(schema, *definitions):
    return dict(schema, routineRegistry=dict(searchPath=["public"], definitions=list(definitions)))


def paired(binary, path, schema, sql):
    path.write_text(json.dumps(schema))
    original = typed(binary, path, sql)
    printed = typed(binary, path, [x["canonical"] for x in original])
    reports = []
    for q, a, b in zip(sql, original, printed, strict=True):
        require(all(a[k] == b[k] for k in ("canonical", "ast", "static")), ("unstable rendering", q))
        pair = [[assurance(binary, s, level, path) for level in ("contract", "checked")]
                for s in (q, a["canonical"])]
        require(pair[0] == pair[1] and pair[0][0] == a["static"], ("direct replay drift", q))
        reports.append(pair)
    return reports


def controls(tables, helper, sql):
    bad = helper.replace("return i;", "return i/0;")
    for label, schema in (("tables", tables), ("empty", context(tables)), ("division", context(tables, bad))):
        yield label, schema, sql
    for label, ddl in (
        ("computed", helper.replace("return i;", "return i+1;")),
        ("stable", helper.replace("immutable", "stable")),
        ("other", helper.replace("public.", "other.")),
        ("wrong_type", helper.replace("integer", "bigint")),
    ):
        yield label, context(tables, ddl), [sql[2]]
    installed = context(tables, helper)
    yield "extra", dict(installed, rawModeVariables=[]), [sql[2]]
    yield "second", context(tables, helper, helper.replace("f_immutable_int4", "another")), [sql[2]]
    yield "form", installed, [
        sql[2].replace("(1) x", "(1) WITH ORDINALITY x"),
        sql[2].replace("(1) x", "(1) x(first_col)"),
        sql[2].replace("(1) x", "(2147483648) x"),
        sql[2].replace("(1) x", "(tenk1.unique1) x"),
        sql[2].replace("(costs off)", "(analyze, costs off)"),
        sql[2].replace("f_immutable_int4", "public.f_immutable_int4"),
    ]


def run(args, path):
    binary = digest(args.binary)
    tables, source, helper, sql, canonical = inputs(args.vendored_report)
    path.write_text(json.dumps(tables))
    docs = typed(args.binary, path, [helper, *sql, *[projected(q) for q in sql]])
    require([x["canonical"] for x in docs[1:11]] == canonical, "changed canonical SQL")
    pin = fingerprint([[x["ast"], x["canonical"]] for x in docs])
    require(pin == SYNTAX, ("changed helper or plan AST", pin))
    helpers = dict(empty=None, source=source, qualified=helper, printed=docs[0]["canonical"],
                   division=helper.replace("return i;", "return i/0;"))
    native_results = native(args.local_bin, tables, helpers, sql, canonical)
    for record, item in zip(native_results["source"], docs[11:], strict=True):
        verify(item["static"], record[0], item["source"])
    installed = paired(args.binary, path, context(tables, helper), sql)
    if args.before:
        require(fingerprint(installed) == BEFORE, ("changed prior report", fingerprint(installed)))
    else:
        for i, q, pair, observation in zip(INDICES, sql, installed, native_results["qualified"], strict=True):
            contract, checked = pair[0]
            verify(contract, observation[0], q)
            require(checked == dict(contract, status="checked", assurance="executable",
                                    evidence="checker-acceptance", typePrecision="family"), (q, checked))
            require(contract["profile"] == "sqlean-pg16-explain-v0.1" and contract["catalogUnchanged"]
                    and contract["explainedProfile"] == PROFILE and contract["externalConditions"]
                    and contract["outputCollations"] == ["default"] and contract["identityRange"] == dict(
                        callee="f_immutable_int4", schema="public", language="plpgsql", parameter="i",
                        argument=1, typeOid=23, alias="x", lateral=i in (179, 180)), (q, contract))
    held = []
    for mode, schema, batch in controls(tables, helper, sql):
        rows = paired(args.binary, path, schema, batch)
        for q, pair in zip(batch, rows, strict=True):
            contract, checked = pair[0]
            require(all("identityRange" not in row and row.get("explainedProfile") != PROFILE for row in pair[0]),
                    ("unproved identity", mode, q))
            if mode == "empty":
                verify(contract, ["42883", None], q)
            if mode in ("division", "tables"):
                require(contract["status"] == "unsupported" and
                        contract["diagnostic"]["code"] == "table_function_descriptor", (mode, q, contract))
            held.append([mode, schema, q, pair])
    require(len(held) == 42 and fingerprint(held) == GUARDS, ("changed negative controls", fingerprint(held)))
    require(digest(args.binary) == binary, "parser changed")
    return dict(postgresCommit=COMMIT, serverVersion=160015, binarySha256=binary,
                driverSha256=digest(Path(__file__)), postgresSha256=digest(args.local_bin / "postgres"),
                cohortSha256=FORMS, schemaSha256=INPUT_SHA, inputSha256=INPUTS,
                indices=INDICES, contexts=10+len(held), installed=Counter(p[0][0]["status"] for p in installed),
                typedChecks=2*(10+len(held)), directAssuranceChecks=4*(10+len(held)),
                nativePlans=2*len(helpers)*len(sql), native=native_results, nativeSha256=NATIVE,
                controlsSha256=GUARDS, syntaxSha256=pin, reportsSha256=fingerprint(installed), priorSha256=BEFORE)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--local-bin", type=Path, required=True)
    cli.add_argument("--vendored-report", type=Path, required=True)
    cli.add_argument("--binary", type=Path, default=EXE)
    cli.add_argument("--before", action="store_true")
    cli.add_argument("--report-json", type=Path)
    args = cli.parse_args()
    with TemporaryDirectory() as directory:
        report = run(args, Path(directory) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Installed identity plans", dict(report["installed"]), "and 42 controls")
