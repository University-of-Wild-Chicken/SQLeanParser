#!/usr/bin/env python3
"""Check DISTINCT and ordering on lateral series projections in SELECT and EXPLAIN."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA, describe, verify
from check_sql_polymorphic_families_cli import assurance


PROFILE = "sqlean-pg16-supplied-lateral-series-v0.1"
CONTEXTS = "a9a751cec4f6639ecb0c9293f7f0fc8c755f0aed4163b965c0aa8e9fd9ea3422"
NATIVE = "e6fb3d0f4f2536f121bf1b3c54bfa7bf28692392403d9a20405fbe5cf6527957"
SYNTAX = "09e00e1ea7b873d2094b047df10b613ed8e6516d884b3c169d3b5611959ad7e4"
RETAINED = "75742f4f2c551815584bd39adfa94a213e078ecf245d241729338b4d10b77703"
PRIOR = "f74a5893a691305bf74cf7c17928eb2f6320a6c2c02dfaf2e001820063d8ac36"
EXPLAIN = "sqlean-pg16-explain-v0.1"
FIXTURE = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/incremental_sort.sql"
INVENTORY = dict(tables=[
    dict(name="scores", columns=[dict(name=n, type=t, nullable=b) for n, t, b in [
        ("code", "int", False), ("rating", "smallint", True), ("points", "bigint", True),
        ("label", "text", True), ("tag", "name", False), ("active", "boolean", False),
    ]]),
    dict(name="events", columns=[dict(name="score", type="int", nullable=False)]),
])


def upstream():
    # PostgreSQL regression EXPLAIN commands 110,112,113,115,117 in the
    # non-SELECT nine-table replay. Use the exact text after EXPLAIN.
    lines = FIXTURE.read_text().splitlines()
    for start, end, collations in [
        (244, 245, [None, "C"]), (250, 251, [None, "C"]), (252, 254, [None, "C"]),
        (264, 267, [None, None]), (274, 275, [None, "C"]),
    ]:
        sql = "\n".join(lines[start - 1:end])
        require(sql.startswith("explain (costs off) "), sql)
        yield sql.removeprefix("explain (costs off) "), "00000", [True, True], collations


def controls():
    tail = " FROM scores s, LATERAL (SELECT s.code AS k FROM generate_series(1, 8)) g"
    yield "SELECT DISTINCT g.k, tag" + tail, "00000", [False, False], [None, "C"]
    yield "SELECT DISTINCT g.k, tag || random()::text AS token" + tail, "00000", [False, False], [None, "C"]
    ordered = "SELECT g.k AS id, md5(label) AS digest" + tail + " ORDER BY digest, 1"
    yield ordered, "00000", [False, True], [None, "default"]
    # The stock scalar function rule conservatively permits a NULL result for md5.
    yield "SELECT DISTINCT g.k, pg_catalog.md5(tag)" + tail + " ORDER BY 2 DESC", "00000", [False, True], [None, "C"]
    yield ("SELECT DISTINCT g.k, s.active FROM scores AS s CROSS JOIN LATERAL "
           "(SELECT s.rating FROM pg_catalog.generate_series(1, 7) AS a(n)) g(k)"), "00000", [True, False], [None, None]
    yield ("SELECT DISTINCT g.k, g.j FROM scores s CROSS JOIN LATERAL "
           "(SELECT s.code, a.n FROM generate_series(s.code, s.points) a(n)) g(k,j)"), "00000", [False, False], [None, None]
    positions = ("SELECT DISTINCT g.k, g.rank FROM scores s CROSS JOIN LATERAL "
                 "(SELECT s.points, a.ord FROM generate_series(1,9,2) WITH ORDINALITY a(n,ord)) g(k,rank)")
    yield positions, "00000", [True, False], [None, None]
    yield ("SELECT DISTINCT s.code, (SELECT s.code FROM events e WHERE e.score=s.code) AS matched "
           "FROM scores s, generate_series(1,10) g"), "00000", [False, True], [None, None]
    yield ("SELECT DISTINCT s.points, (SELECT s.points FROM scores inner_s WHERE inner_s.code=s.code) "
           "FROM scores s, generate_series(1,10) g ORDER BY 1"), "00000", [True, True], [None, None]
    for position in (0, 3, 2147483647):
        yield "SELECT DISTINCT g.k, md5(label)" + tail + f" ORDER BY {position}", "42P10", [], []
    # Keep unresolved scope, type, and name conflicts outside positive certificates.
    for sql, code in [
        ("SELECT DISTINCT g.k, missing" + tail, "42703"),
        ("SELECT DISTINCT g.k, md5(s.active)" + tail, "42883"),
        ("SELECT DISTINCT g.k, tag" + tail.replace("s.code", "s.missing"), "42703"),
        ("SELECT DISTINCT g.k, tag" + tail.replace(" LATERAL", ""), "42P01"),
        ("SELECT DISTINCT g.k, tag" + tail.replace("1, 8", "true, 8"), "42883"),
        ("SELECT DISTINCT g.k, tag" + tail + " ORDER BY label", "42P10"),
        ("SELECT DISTINCT g.k, tag" + tail + " ORDER BY 2147483648", "42601"),
    ]:
        yield sql, code, None, None


def verify_pair(sql, explain, answer, reports, nullable, collations, prior):
    contract, checked = reports
    detail = sql, answer, contract, checked
    if nullable is None or prior:
        if answer[0] == "42P01":
            verify(contract, answer, sql)
            require(contract["diagnostic"]["code"] == "relation_reference", detail)
        else:
            require(contract["status"] == "unsupported", detail)
        require(checked["status"] in ("rejected", "unsupported") and
                all(d["evidence"] == "none" and "outputColumns" not in d for d in reports), detail)
        return
    verify(contract, answer, sql)
    wanted = dict(contract, assurance="executable", status="rejected")
    if contract["status"] == "valid":
        wanted.update(status="checked", evidence="checker-acceptance", typePrecision="family")
        cols = contract["outputColumns"]
        require(contract["catalogUnchanged"] and [c["nullable"] for c in cols] == ([False] if explain else nullable)
                and contract["outputCollations"] == (["default"] if explain else collations), detail)
    require(checked == wanted and contract["externalConditions"], detail)
    if explain:
        require(contract["profile"] == EXPLAIN and contract["explainedProfile"] == PROFILE, detail)
    else:
        require(contract["profile"] == PROFILE, detail)


def run(args, root, *, prior=False):
    binary, pg = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "changed regression tables")
    contexts, syntax, native, reports, held = [], [], [], [], []
    groups = {}
    path = root / "schema.json"
    with local_cluster(args.local_bin) as db:
        for cohort, tables, cases in [
            ("regression", json.loads(INPUT.read_bytes())["schema"], list(upstream())),
            ("synthetic", INVENTORY, list(controls())),
        ]:
            with db.transaction(force_rollback=True):
                db.execute("SET LOCAL search_path=public")
                for t in tables["tables"]:
                    fields = ", ".join(c["name"] + " " + c["type"] + ("" if c["nullable"] else " NOT NULL")
                                       for c in t["columns"])
                    db.execute(f"CREATE TABLE {t['name']} ({fields})")
                inputs = [(prefix + q, code, nullable, collations, bool(prefix))
                          for q, code, nullable, collations in cases for prefix in ("", "explain (costs off) ")]
                closed = dict(tables, routineRegistry=dict(searchPath=["public"], definitions=[]))
                for mode, schema in [("tables", tables), ("closed", closed)]:
                    path.write_text(json.dumps(schema))
                    counts = Counter()
                    source = typed(args.binary, path, [entry[0] for entry in inputs])
                    printed = typed(args.binary, path, [s["canonical"] for s in source])
                    for entry, a, b in zip(inputs, source, printed, strict=True):
                        sql, code, nullable, collations, explain = entry
                        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                                and a["static"] == b["static"], ("round trip", sql))
                        answers, pairs = [], []
                        for form in (sql, a["canonical"]):
                            # A failed Parse aborts only this savepoint. No Bind, Execute or EXPLAIN planning.
                            with db.transaction(force_rollback=True):
                                answers.append(describe(db, form))
                            pairs.append([assurance(args.binary, form, tier, path) for tier in ("contract", "checked")])
                        require(answers[0] == answers[1] and answers[0][0] == code, (sql, code, answers))
                        require(pairs[0] == pairs[1] and a["static"] == pairs[0][0], ("direct reports", sql, pairs))
                        verify_pair(sql, explain, answers[0], pairs[0], nullable, collations, prior)
                        counts[a["static"]["status"]] += 1
                        contexts.append([cohort, mode, entry])
                        syntax.append([a["canonical"], a["ast"]])
                        reports.append(pairs[0])
                        native.append(answers[0])
                        if nullable is None:
                            held.append(pairs[0])
                    groups[cohort + "-" + mode] = counts
    size = len(contexts)
    counts = sum(groups.values(), Counter())
    require(size == len({(cohort, mode, entry[0]) for cohort, mode, entry in contexts}) == 96, size)
    require(fingerprint([INPUT_SHA, INVENTORY, contexts]) == CONTEXTS, "changed lateral series inputs")
    require(fingerprint(native) == NATIVE, "changed PostgreSQL descriptors or SQLSTATEs")
    require(fingerprint(syntax) == SYNTAX, "changed source or printed SQL")
    require(len(held) == 28 and fingerprint(held) == RETAINED, "changed boundary reports")
    if prior:
        require(counts == dict(invalid=4, unsupported=92) and fingerprint(reports) == PRIOR, "changed predecessor")
    else:
        require(counts == dict(valid=56, invalid=16, unsupported=24), counts)
    require(binary == digest(args.binary) and pg == digest(args.local_bin / "postgres"), "changed executable")
    return dict(binarySha256=binary, driverSha256=digest(Path(__file__)), postgresSha256=pg, serverVersion=160015,
                counts=counts, cohorts=groups, contexts=size, contextsSha256=CONTEXTS,
                queries=size // 2, explain=size // 2, syntaxSha256=SYNTAX, nativeSha256=NATIVE,
                reportsSha256=fingerprint(reports), retainedSha256=RETAINED, priorReportsSha256=PRIOR,
                sqlstates=Counter(a[0] for a in native), nativeChecks=size * 2, typedChecks=size * 2,
                directAssuranceChecks=size * 4)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        if args.prior_binary:
            old = argparse.Namespace(binary=args.prior_binary, local_bin=args.local_bin)
            run(old, Path(tmp), prior=True)
        result = run(args, Path(tmp))
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Supplied lateral series", result["contexts"], result["counts"])


if __name__ == "__main__":
    main()
