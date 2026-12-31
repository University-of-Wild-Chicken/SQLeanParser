#!/usr/bin/env python3
"""Check PostgreSQL 16.15 FETCH WITH TIES binding on SELECT and CREATE VIEW."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA, describe
from check_sql_polymorphic_families_cli import assurance

PRIOR_BINARY = "5925973e70cfbcd89522a3f99abd4735dc77ccbfbde7127e764374b25db4bd2f"
BEFORE = "421bf8cd1ea3b7cb436f580847e23fcab7e29b75b1cb1931122e625dd82cf032"
RETAINED = "1846a7f5276de2f4e9eed105e8bfeb158c3146c273ab18df0530e073d957d521"
SYNTAX = "de84ced05dde27adac604fa433ef6fc12e84c3eb3f3a8c505155501b67b4a2b2"
FIXTURE = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/limit.sql"
VIEW = "limit_thousand_v_3"
SELECT = "SELECT thousand FROM onek WHERE thousand < 995\n\t\t"
ORDER = "ORDER BY thousand "
NULL_TIES = "FETCH FIRST NULL ROWS WITH TIES"
# Static binding only. A negative count raises an execution error if fetched.
CASES = [
    ("literal", ORDER + NULL_TIES, "2201W"),
    ("arithmetic", ORDER + "FETCH FIRST (NULL+1) ROWS WITH TIES", "00000"),
    ("parentheses", ORDER + "FETCH NEXT ((NULL)) ROW WITH TIES", "2201W"),
    ("offset-first", ORDER + "OFFSET 10 ROWS FETCH NEXT NULL ROWS WITH TIES", "2201W"),
    ("offset-last", ORDER + NULL_TIES + " OFFSET 10", "2201W"),
    ("negative-offset", ORDER + "OFFSET -1 " + NULL_TIES, "2201W"),
    ("bigint", ORDER + "FETCH FIRST (NULL::bigint) ROWS WITH TIES", "00000"),
    ("integer", ORDER + "FETCH FIRST (NULL::integer) ROWS WITH TIES", "00000"),
    ("cast", ORDER + "FETCH FIRST (CAST(NULL AS bigint)) ROWS WITH TIES", "00000"),
    ("positive", ORDER + "FETCH FIRST 5 ROWS WITH TIES OFFSET 10", "00000"),
    ("negative", ORDER + "FETCH FIRST -1 ROWS WITH TIES", "00000"),
    ("implicit", ORDER + "FETCH NEXT ROW WITH TIES", "00000"),
    ("only", ORDER + "FETCH FIRST NULL ROWS ONLY", "00000"),
    ("limit", ORDER + "LIMIT NULL", "00000"),
    ("wrong-type", ORDER + "FETCH FIRST (NULL::text) ROWS WITH TIES", "42804"),
    ("unknown-sort", "ORDER BY missing_column " + NULL_TIES, "42703"),
]
DIAGNOSTICS = {"2201W": "postgresql.2201W", "42804": "pagination_type", "42703": "column_binding"}


def pair(tail):
    query = SELECT + tail + ";"
    return query, f"CREATE VIEW {VIEW} AS {query}"


def snapshot(binary, path, forms):
    items = typed(binary, path, forms)
    printed = typed(binary, path, [item["canonical"] for item in items])
    for sql, a, b in zip(forms, items, printed, strict=True):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"]
                and a["static"] == b["static"], ("typed round trip", sql))
    for query, view in zip(items[::2], items[1::2], strict=True):
        require(query["ast"]["query"]["query"] == view["ast"]["view"]["command"]["create"]["query"],
                ("view body", view["canonical"]))
    syntax = fingerprint([[sql, item["ast"], item["canonical"]] for sql, item in zip(forms, items, strict=True)])
    require(syntax == SYNTAX, ("changed inputs or parser", syntax))
    return [item["static"] for item in items], [item["canonical"] for item in items]


def native(db, sql, view):
    import psycopg
    result = describe(db, sql)
    if not view:
        return result
    # PostgreSQL postpones CREATE VIEW child analysis until execution.
    require(result == ["00000", []], ("view parse", sql, result))
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=False)
            cols = db.execute("""SELECT attname, atttypid, atttypmod FROM pg_attribute
                WHERE attrelid='public.limit_thousand_v_3'::regclass AND attnum>0
                AND NOT attisdropped ORDER BY attnum""").fetchall()
            return ["00000", [list(c) for c in cols]]
    except psycopg.Error as error:
        return [error.sqlstate, None]


def reference(args, schema, forms, printed):
    answers = []
    with local_cluster(args.local_bin) as db:
        for table in schema["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute("CREATE TABLE " + table["name"] + "(" + cols + ")")
        for i, (sql, canonical) in enumerate(zip(forms, printed, strict=True)):
            a, b = (native(db, q, i % 2) for q in (sql, canonical))
            state = CASES[i // 2][2]
            expected = [state, [["thousand", 23, -1]] if state == "00000" else None]
            require(a == b == expected, ("PostgreSQL", sql, a, b, expected))
            answers.append(a)
        require(db.execute("SELECT to_regclass('public.limit_thousand_v_3')").fetchone() == (None,), "view leaked")
        # Grammar failures have no AST or canonical spelling.
        for tail in (NULL_TIES, ORDER + NULL_TIES + " FOR UPDATE SKIP LOCKED"):
            for sql in pair(tail):
                require(describe(db, sql) == ["42601", None], sql)
                p = subprocess.run([args.binary, "--postgres-typed"], input=sql, text=True,
                                   capture_output=True, timeout=30)
                doc = json.loads(p.stdout)
                require(p.returncode == 1 and not p.stderr and doc["status"] == "grammar-rejected"
                        and doc["diagnostic"]["code"] == "postgresql.42601", (sql, doc))
    return answers


def verify(doc, state, view, contract, sql):
    ok = state == "00000"
    status = ("valid" if ok else "invalid") if contract else ("checked" if ok else "rejected")
    require(doc["status"] == status and doc["assurance"] == ("declarative" if contract else "executable"),
            (sql, doc, state))
    if not ok:
        code = DIAGNOSTICS[state]
        if not contract and doc.get("profile") == "sqlean-expanded-v0":
            code = "expanded.rejected"
        require(doc["diagnostic"]["code"] == code and doc["evidence"] == "none"
                and not ({"outputColumns", "outputViews", "viewColumns"} & doc.keys()), (sql, doc))
        return
    require(doc["evidence"] == ("declarative-derivation" if contract else "checker-acceptance")
            and doc["typePrecision"] == ("exact" if contract else "family"), (sql, doc))
    if view:
        require(doc["outputColumns"] == [] and doc["outputViews"] == [dict(schema="public", name=VIEW)]
                and doc["viewColumns"] == [dict(name="thousand", nullable=True, type="integer", collation=None)],
                (sql, doc))
    else:
        require(doc["catalogUnchanged"] and
                doc["outputColumns"] == [dict(name="thousand", nullable=True, type="int32" if contract else "int")],
                (sql, doc))


def run(args, path):
    binary, postgres = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "Changed regression tables")
    schema = json.loads(INPUT.read_bytes())["schema"]
    path.write_text(json.dumps(schema))
    forms = [text for _, tail, _ in CASES for text in pair(tail)]
    fixture = FIXTURE.read_text()
    require(forms[1] in fixture and forms[3] in fixture, "Changed limit.sql examples")
    changed = {i for i in range(len(forms)) if CASES[i // 2][2] == "2201W"}
    if args.prior_binary:
        require(digest(args.prior_binary) == PRIOR_BINARY, "Changed baseline executable")
        prior, _ = snapshot(args.prior_binary, path, forms)
        require(fingerprint(prior) == BEFORE and all(prior[i]["status"] == "valid" for i in changed),
                "Changed prior decisions")
    results, printed = snapshot(args.binary, path, forms)
    native_results = reference(args, schema, forms, printed)
    retained = fingerprint([r for i, r in enumerate(results) if i not in changed])
    require(retained == RETAINED, ("Changed control decisions", retained))
    checked = []
    for i, (sql, canonical, result, obs) in enumerate(zip(forms, printed, results, native_results, strict=True)):
        verify(result, obs[0], i % 2, True, sql)
        pair_results = []
        for text in (sql, canonical):
            require(assurance(args.binary, text, "contract", path) == result, ("direct contract", text))
            check = assurance(args.binary, text, "checked", path)
            verify(check, obs[0], i % 2, False, text)
            pair_results.append(check)
        require(pair_results[0] == pair_results[1], ("checked round trip", sql))
        checked.append(pair_results[0])
    require(binary == digest(args.binary) and postgres == digest(args.local_bin / "postgres"), "Changed executable")
    return dict(serverVersion=160015, postgresCommit=COMMIT, postgresSha256=postgres, binarySha256=binary,
                driverSha256=digest(Path(__file__)), inventorySha256=INPUT_SHA, syntaxSha256=SYNTAX,
                priorBinarySha256=PRIOR_BINARY, priorStaticSha256=BEFORE, priorReplayed=bool(args.prior_binary),
                retainedSha256=retained, staticSha256=fingerprint(results), checkedSha256=fingerprint(checked),
                labels=[c[0] for c in CASES], contexts=len(forms), nativeStates=Counter(r[0] for r in native_results),
                nativeSha256=fingerprint(native_results), corrected=len(changed), retained=len(forms)-len(changed),
                typedChecks=2*len(forms), directAssuranceChecks=4*len(forms), grammarRejections=4,
                parseDescribeChecks=2*len(forms)+4, rolledBackViewAttempts=len(forms))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("FETCH WITH TIES", report["contexts"], report["nativeStates"], "corrected", report["corrected"])


if __name__ == "__main__":
    main()
