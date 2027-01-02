#!/usr/bin/env python3
"""Compare six installed aggregate calls with their PostgreSQL 16.15 declarations and descriptors."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_installed_identity_explain_cli import context, paired
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import FORMS, INPUT, INPUT_SHA, describe, select, verify

PROFILE = "sqlean-pg16-supplied-aggregate-select-v0.1"
CREATE = "src/test/regress/sql/create_aggregate.sql"
USES = "src/test/regress/sql/aggregates.sql"
# Declaration line, routine name, argument OIDs, result OID, state OID,
# transition name and stock OID, final OID, label and seeded value.
SPECS = {
    7: (6, "newavg", [23], 1700, 1016, "int4_avg_accum", 1963, 1964, "avg_1", 1),
    8: (18, "newsum", [23], 23, 23, "int4pl", 177, 0, "sum_1500", 2),
    9: (36, "newcnt", [2276], 20, 20, "int8inc_any", 2804, 0, "cnt_1000", 2),
    10: (24, "newcnt", [], 20, 20, "int8inc", 1219, 0, "cnt_1000", 3),
    11: (30, "oldcnt", [], 20, 20, "int8inc", 1219, 0, "cnt_1000", 3),
    12: (49, "sum2", [20, 20], 20, 20, "sum3", None, 0, "sum2", 10),
}
# Each test is evaluated with only the corresponding aggregate installed.
# PostgreSQL accepts additional signatures outside this exact operand fragment.
BOUNDARIES = [
    (7, "SELECT newavg(q1) FROM int8_tbl", "42883"),
    (7, "SELECT newavg(*) FROM onek", "42883"),
    (8, "SELECT newsum(q1) FROM int8_tbl", "42883"),
    (9, "SELECT newcnt(q1) FROM int8_tbl", "00000"),
    (9, "SELECT newcnt(*) FROM onek", "42883"),
    (10, "SELECT newcnt() FROM onek", "42809"),
    (10, "SELECT newcnt(four) FROM onek", "42883"),
    (11, "SELECT oldcnt(four) FROM onek", "42883"),
    (11, "SELECT oldcnt() FROM onek", "42809"),
    (12, "SELECT sum2(four,four) FROM onek", "00000"),
    (12, "SELECT sum2(q1) FROM int8_tbl", "42883"),
]
SOURCE = "76ac719228806da7451e718621c6343bf6597f438646017d54bc24b703f5a7da"
SYNTAX = "e8c908043c69287c9ba5e725ac04604e46cdecbb54361daa7778476850e245a3"
NATIVE = "1bb58eb418b540ddbe268b71ff7ec08ab0774f3d115073944c9b2fd956361aae"
BEFORE = "3b34d9d05efe75d2ce5e98478a30327c648b8c8f07626c1924ed6761342ee30d"
GUARDS = "df78b5bb8e8996758a086cbf8772d0a9997259ba94250f8b32b05d71c735dbb7"


def metadata(i):
    _, name, inputs, result, state, transition, oid, final, _, _ = SPECS[i]
    return dict(schema="public", name=name, inputOids=inputs, actualOids=[23] if inputs == [2276] else inputs,
                resultOid=result, stateOid=state, transitionName=["pg_catalog" if oid else "public", transition],
                transitionOid=oid, finalOid=final, star=not inputs)


def inputs(report):
    require(digest(INPUT) == INPUT_SHA, "changed table inventory")
    tables = json.loads(INPUT.read_bytes())["schema"]
    selected = select(report, tables)
    # newavg is shared with test_pg_dump. Inspect every recorded occurrence.
    lines = sorted([46, *[v[0] for v in SPECS.values()]])
    ddl = {loc[1]: (r["sql"], r["canonical"]) for r in json.loads(report.read_bytes())["rows"]
           for loc in r["locations"] if loc[0] == CREATE and loc[1] in lines and r["native"] == "accepted"}
    require(sorted(ddl) == lines and all([USES, 165 + i] in [x[:2] for x in selected[i]["locations"]]
            for i in SPECS), "changed aggregate declarations or calls")
    forms = {i: (selected[i]["sql"], selected[i]["canonical"]) for i in SPECS}
    pin = fingerprint([ddl, forms, SPECS])
    require(pin == SOURCE, ("changed aggregate inputs", pin))
    return tables, forms, ddl


def helpers(ddl):
    raw, printed = ddl[46]
    require(raw.count("function sum3(") == printed.count('FUNCTION "sum3"(') == 1, "changed helper")
    return (raw.replace("function sum3(", "function public.sum3("),
            printed.replace('FUNCTION "sum3"(', 'FUNCTION "public"."sum3"('))


def syntax(binary, path, tables, forms, ddl):
    path.write_text(json.dumps(tables))
    pairs = [*[ddl[k] for k in sorted(ddl)], helpers(ddl), *forms.values()]
    original, printed = [typed(binary, path, list(batch)) for batch in zip(*pairs, strict=True)]
    for (_, canonical), a, b in zip(pairs, original, printed, strict=True):
        require(canonical == a["canonical"] == b["canonical"] and a["ast"] == b["ast"],
                ("unstable aggregate rendering", canonical))
    edge = typed(binary, path, [q for _, q, _ in BOUNDARIES])
    pin = fingerprint([[doc["ast"], doc["canonical"]] for doc in original + edge])
    require(pin == SYNTAX, ("changed aggregate syntax", pin))
    return [doc["canonical"] for doc in edge]


def catalog(db, i):
    m = metadata(i)
    rows = db.execute("""SELECT p.prokind, p.proretset, p.provariadic::oid, p.prorettype::oid, p.proparallel,
               a.aggkind, a.aggnumdirectargs, a.aggtranstype::oid, a.agginitval, a.aggfinalfn::oid,
               t.oid, tn.nspname, t.proname, t.proargtypes::oid[], t.prorettype::oid,
               t.proisstrict, t.provolatile, t.prokind, t.proretset, l.lanname
        FROM pg_proc p JOIN pg_aggregate a ON a.aggfnoid=p.oid
        JOIN pg_proc t ON t.oid=a.aggtransfn JOIN pg_namespace tn ON tn.oid=t.pronamespace
        JOIN pg_language l ON l.oid=t.prolang
        WHERE p.pronamespace='public'::regnamespace AND p.proname=%s AND pg_function_is_visible(p.oid)
          AND p.proargtypes::text=%s""",
        (m["name"], " ".join(map(str, m["inputOids"])))).fetchall()
    require(len(rows) == 1, ("missing or ambiguous aggregate", i, rows))
    row = rows[0]
    if i == 12:
        support = db.execute("SELECT 'public.sum3(bigint,bigint,bigint)'::regprocedure::oid").fetchone()[0]
    else:
        support = m["transitionOid"]
    expected = ("a", False, 0, m["resultOid"], "s" if i == 10 else "u", "n", 0,
                m["stateOid"], "{0,0}" if i == 7 else "0", m["finalOid"], support, *m["transitionName"],
                [m["stateOid"], *m["inputOids"]], m["stateOid"], True, "i", "f", False,
                "sql" if i == 12 else "internal")
    require(row == expected, ("pg_proc/pg_aggregate", i, row, expected))
    return [*row[:10], m["transitionOid"], *row[11:]]


def native(bins, tables, forms, ddl, rendered):
    observations = {}
    with local_cluster(bins) as db:
        db.execute("SET search_path=public")
        for table in tables["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute(f"CREATE TABLE public.{table['name']} ({cols})")
        for pair in forms.values():
            for sql in pair:
                require(describe(db, sql) == ["42883", None], ("unexpected installed aggregate", sql))
        for text in ddl[49]:
            try:
                with db.transaction(force_rollback=True):
                    db.execute(text)
            except psycopg.Error as e:
                require(e.sqlstate == "42883", (text, e.sqlstate))
            else:
                raise AssertionError("sum2 created without its transition function")
        for i, (line, _, _, result, _, _, _, _, label, expected) in SPECS.items():
            for style, declaration in enumerate(ddl[line]):
                with db.transaction(force_rollback=True):
                    if i == 12:
                        db.execute(helpers(ddl)[style])
                    db.execute(declaration)
                    support = catalog(db, i)
                    descriptors = [describe(db, sql) for sql in forms[i]]
                    require(descriptors == [["00000", [[label, result, -1]]]]*2, (i, descriptors))
                    empty = [db.execute(sql).fetchall() for sql in forms[i]]
                    require(empty == [[(None if i == 7 else 0,)]]*2, ("empty input", i, empty))
                    db.execute("INSERT INTO onek(four) VALUES (0),(2),(NULL)")
                    db.execute("INSERT INTO int8_tbl(q1,q2) VALUES (1,2),(3,4),(NULL,5)")
                    seeded = [db.execute(sql).fetchall() for sql in forms[i]]
                    require(seeded == [[(expected,)]]*2, ("seeded input", i, seeded))
                    for (index, sql, state), other in zip(BOUNDARIES, rendered, strict=True):
                        if i == index:
                            for q in (sql, other):
                                with db.transaction(force_rollback=True):
                                    edge = describe(db, q)
                                require(edge == (["00000", [[SPECS[i][1], 20, -1]]] if state == "00000" else
                                                 [state, None]), (i, q, edge))
                    row = dict(descriptor=descriptors[0], catalog=support, empty=empty[0][0][0],
                               seeded=int(seeded[0][0][0]))
                    require(observations.setdefault(i, row) == row, ("DDL rendering drift", i))
        # Separately replay the actual unqualified declarations together, including both newcnt overloads.
        for line in sorted(ddl):
            db.execute(ddl[line][0])
        for i, pair in forms.items():
            require(catalog(db, i) == observations[i]["catalog"], ("overload drift", i))
            for text in pair:
                require(describe(db, text) == observations[i]["descriptor"], ("overload descriptor", i, text))
    pin = fingerprint([observations, BOUNDARIES])
    require(pin == NATIVE, ("changed native observations", pin))
    return observations


def installed(tables, ddl, i, style=0):
    supports = [helpers(ddl)[style]] if i == 12 else []
    return dict(context(tables, *supports), aggregateDefinition=ddl[SPECS[i][0]][style])


def controls(tables, forms, ddl):
    original = [q for q, _ in forms.values()]
    yield "tables", tables, original
    yield "closed", context(tables), original
    for i, sql, state in BOUNDARIES:
        yield "native-" + state, installed(tables, ddl, i), [sql]
    # The remaining controls vary only the evidence submitted to the CLI.
    helper = helpers(ddl)[0]
    for label, supports in (
        ("missing-support", []), ("unqualified", [ddl[46][0]]),
        ("changed-body", [helper.replace("$2 + $3", "$2 + $1")]),
        ("not-strict", [helper.replace(" strict", "")]),
        ("wrong-return", [helper.replace("returns int8", "returns int4")]),
        ("extra-support", [helper, helper.replace("sum3", "another")]),
    ):
        yield label, dict(context(tables, *supports), aggregateDefinition=ddl[49][0]), [forms[12][0]]
    base = installed(tables, ddl, 7)
    yield "metadata", dict(base, rawModeVariables=[]), [forms[7][0]]
    yield "path", dict(base, routineRegistry=dict(searchPath=["another"], definitions=[])), [forms[7][0]]
    yield "competing", dict(base, routineRegistry=dict(searchPath=["public"], definitions=[
        "CREATE FUNCTION public.newavg(int) RETURNS int LANGUAGE SQL AS 'SELECT $1'"])), [forms[7][0]]
    yield "unrelated", dict(base, aggregateDefinition=ddl[18][0]), [forms[7][0]]
    for label, name in (("relation", "onek"), ("array", "_int8_tbl")):
        env = dict(base, aggregateDefinition=ddl[6][0].replace("newavg", name))
        yield label, env, [forms[7][0].replace("newavg", name)]


def guards(binary, path, tables, forms, ddl):
    held = []
    for label, env, statements in controls(tables, forms, ddl):
        pairs = paired(binary, path, env, statements)
        for sql, pair in zip(statements, pairs, strict=True):
            contract, checked = pair[0]
            require(all("installedAggregate" not in row and row["profile"] != PROFILE for row in (contract, checked)),
                    ("unproved binding", label, sql, pair))
            if label == "closed":
                verify(contract, ["42883", None], sql)
            elif label == "tables":
                require(contract["status"] == "unsupported" and
                        contract["diagnostic"]["code"] in ("function_signature", "pg_scalar_operands"),
                        (label, sql, contract))
            held.append([label, env, sql, pair])
    pin = fingerprint(held)
    require(len(held) == 35 and pin == GUARDS, ("changed controls", len(held), pin))
    return held


def replay(binary, path, tables, forms, ddl, facts, baseline):
    signature = digest(binary)
    records = []
    for i, (sql, _) in forms.items():
        reports = []
        for style in (0, 1):
            env = installed(tables, ddl, i, style)
            pair, = paired(binary, path, env, [sql])
            contract, checked = pair[0]
            if baseline:
                require(contract["status"] == "unsupported" and
                        contract["diagnostic"]["code"] == ("pg_scalar_operands" if i in (10, 11) else "function_signature")
                        and checked["status"] == "rejected" and checked["diagnostic"]["code"] == "expanded.rejected",
                        (i, style, contract, checked))
            else:
                verify(contract, facts[i]["descriptor"], sql)
                require(contract["profile"] == PROFILE and contract["catalogUnchanged"]
                        and contract["externalConditions"] and contract["installedAggregate"] == metadata(i)
                        and contract["outputColumns"][0]["nullable"] is True and contract["outputCollations"] == [None]
                        and checked == dict(contract, status="checked", assurance="executable",
                                            evidence="checker-acceptance", typePrecision="family"), (i, contract, checked))
            reports.append(pair)
            records.append([i, style, pair])
        require(reports[0] == reports[1], ("registry rendering drift", i))
    pin = fingerprint(records)
    require(not baseline or pin == BEFORE, ("changed prior reports", pin))
    held = guards(binary, path, tables, forms, ddl)
    require(digest(binary) == signature, "parser changed during replay")
    return dict(binarySha256=signature, reportsSha256=pin, controlsSha256=fingerprint(held),
                controls=Counter(p[0][0]["status"] for _, _, _, p in held),
                installed=Counter(p[0][0]["status"] for _, _, p in records),
                typedChecks=2*(len(records)+len(held)), directAssuranceChecks=4*(len(records)+len(held)))


def run(args, path):
    tables, forms, ddl = inputs(args.vendored_report)
    rendered = syntax(args.binary, path, tables, forms, ddl)
    facts = native(args.local_bin, tables, forms, ddl, rendered)
    result = dict(postgresCommit=COMMIT, serverVersion=160015, postgresSha256=digest(args.local_bin / "postgres"),
                  driverSha256=digest(Path(__file__)), schemaSha256=INPUT_SHA, cohortSha256=FORMS,
                  inputsSha256=SOURCE, syntaxSha256=SYNTAX, nativeSha256=NATIVE, native=facts,
                  declarationFile=CREATE, declarations=ddl, installedSupport=helpers(ddl),
                  selectFile=USES, indices=list(SPECS), forms=forms, signatures={i: metadata(i) for i in SPECS},
                  sites=[[i, 165+i, row[0]] for i, row in SPECS.items()],
                  nativeDescriptions=8*len(SPECS)+4*len(BOUNDARIES), nativeExecutions=8*len(SPECS),
                  nativeBoundaries=BOUNDARIES, priorReportsSha256=BEFORE, baselineOnly=args.baseline_only)
    if args.prior_binary:
        syntax(args.prior_binary, path, tables, forms, ddl)
        result["prior"] = replay(args.prior_binary, path, tables, forms, ddl, facts, True)
    result.update(replay(args.binary, path, tables, forms, ddl, facts, args.baseline_only))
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
    print("Installed aggregate SELECTs", result["installed"], "controls", result["controls"])


if __name__ == "__main__":
    main()
