#!/usr/bin/env python3
"""Compare conditional wrapped-query rejections with PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from raw_obligations import deferred

PAIRS = "5e86fd079f4e457ed3b48caa30b3e02699fa2dde17616f8ff873da53b2a16b18"
TREES = "ef77a73806c6e963bda282a021efd2f3c0ca5b85bee81fcbc021738ac1616d22"
PRIOR = "8222931d4c41d4a8add323cef0dd3166867d8b41b585c043f453971d4dc1df6f"
NATIVE = "92961d992a46fa4f9baee153c83874ad997f0cef6ea555c8e24895cebe2f7416"
CONTROL_PAIRS = "874d0077f7530f94403acdb6f7545d7f41be7f8901821628b15537a052e82f88"
CONTROL_TREES = "8aee68fc8aad122eb8d6ea506875eab57008755eae043e37303f1203711856cd"
CONTROL_PRIOR = "bbf37485427c7d07a2d162676e2bb91164710831a53234f54c758670ba62e728"
CONTROL_NATIVE = "2c28775e72ffa1831221aeaf45875895b937390c282d4fffd2cc79e1d9e75367"
EXPLICIT = [
    ({"tables": [], "rawModeVariables": ["x"]},
     "e51734053e1246309e464b352f5108e9637ef600758ffccf0159d59f23fe58ea"),
    ({"tables": [], "cursorState": {"transaction": "active", "readOnly": False, "cursors": []}},
     "e462c90619adc1239c2c69ee5c6133a8fd2127c97c48907c71635e5441ea9f69"),
]
EXTRA = [
    "CREATE TABLE public.other AS SELECT 42 AS a ORDER BY DEFAULT",
    "CREATE MATERIALIZED VIEW IF NOT EXISTS public.other AS SELECT DISTINCT * WITH NO DATA",
    "CREATE TABLE public.other AS WITH a(x) AS (SELECT 42), b AS (SELECT) SELECT 1 WHERE DEFAULT",
    "COPY (SELECT ORDER BY DEFAULT) TO STDIN WITH (FORMAT TEXT)",
    "COPY (SELECT * ) TO STDOUT",
    "DECLARE other CURSOR FOR SELECT 1 ORDER BY DEFAULT",
    "WITH bad AS (SELECT 1 HAVING DEFAULT) DELETE FROM missing",
    "EXPLAIN (FORMAT JSON) SELECT 2 GROUP BY DEFAULT",
    "PREPARE other AS SELECT 1 GROUP BY DEFAULT",
    "CREATE VIEW public.other AS SELECT 1 HAVING DEFAULT",
]
# Keep earlier errors, incomplete sources and already resolved judgments intact.
UNCHANGED = [
    "COPY (SELECT ORDER BY DEFAULT) TO STDIN (bad_option)",
    "DECLARE c SCROLL NO SCROLL CURSOR FOR SELECT *",
    "CREATE TABLE other AS WITH x AS (SELECT), x AS (SELECT) SELECT ORDER BY DEFAULT",
    "CREATE TABLE other AS WITH x(a) AS (SELECT) SELECT ORDER BY DEFAULT",
    "CREATE TABLE other AS SELECT missing_field GROUP BY DEFAULT",
    "CREATE VIEW public.other AS SELECT * FROM absent",
    "CREATE VIEW public.other AS SELECT absent() HAVING DEFAULT",
    "PREPARE other(no_type) AS SELECT 1 GROUP BY DEFAULT",
    "EXPLAIN (ANALYZE FALSE, TIMING TRUE) SELECT GROUP BY DEFAULT",
    "CREATE TABLE other AS SELECT * FROM pg_catalog.pg_class WHERE DEFAULT",
    "DECLARE other CURSOR FOR SELECT GROUP BY DEFAULT",
]
# These controls still bypass sourceLookup. The compact bootstrap contract
# resolves the competing error before the destination needs registration.
CTAS_ERRORS = {
    2: ("duplicate-cte", "42712"),
    3: ("cte-alias-count", "42P10"),
    4: ("target-column", "42703"),
    9: ("where-default", "42601"),
}


def previous_ctas(row, rule, state):
    require(row["controlQuery"] == dict(rule=rule, sqlstate=state) and row["status"] == "invalid"
            and row["diagnostic"]["code"] == "postgresql." + state and row["externalConditions"]
            and row["profile"] == "sqlean-pg16-control-query-utility-v0.1"
            and row["evidence"] == "none" and not any(k.startswith("output") for k in row), row)
    return dict(assurance=row["assurance"], diagnostic=row["priorDiagnostic"], evidence="none",
                profile="sqlean-pg16-materialization-v0.1", staticContract=row["staticContract"],
                status="unsupported")


def previous(row):
    if "sourceLookup" not in row:
        return row
    plan = {"staticContract": row["staticContract"]} if "staticContract" in row else {}
    return dict(assurance=row["assurance"], diagnostic=row["sourceLookup"]["priorDiagnostic"],
                evidence="none", profile=row["profile"], **plan, status="unsupported")


def observe(db, sql):
    import psycopg
    # All reviewed commands fail before opening a portal or starting a transfer.
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
    except psycopg.Error as exc:
        return dict(state=exc.sqlstate, detail=exc.diag.message_primary, trigger=exc.diag.source_function)
    raise AssertionError(("unexpected success", sql))


def inspect(row, ast, native):
    proof = row["sourceLookup"]
    tag = next(iter(ast))
    if tag == "materialization":
        kind = "materialized-view" if ast[tag]["command"]["create"]["materialized"] else "table"
    else:
        kind = {"copyCommand": "copy", "prepared": "prepare", "withStatement": "with"}.get(tag, tag)
    require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql.42601"
            and proof["kind"] == kind and proof["stage"] == "analysis" and row["externalConditions"]
            and proof["sqlstate"] == native["state"] == "42601" and proof["detail"] == native["detail"]
            and native["trigger"] in ("ExpandAllTables", "transformExprRecurse")
            and not any(k.startswith("output") for k in row), (row, native))


def tiers(args, path, pairs, rows):
    # The old executable tier delegated EXPLAIN before analyzing its child.
    ordinary, expected = [], []
    for pair, row in zip(pairs, rows, strict=True):
        if not (args.baseline and pair[1].startswith("EXPLAIN")):
            ordinary.append(pair)
            expected.append(row)
            continue
        for spelling in pair[1:]:
            for tier, rc, answer in [
                ("contract", 3, row),
                ("checked", 1, dict(assurance="executable", evidence="none", profile="sqlean-expanded-v0",
                                    status="rejected", diagnostic=dict(code="expanded.rejected",
                                        message="EXPLAIN requires the independent EXPLAIN contract"))),
            ]:
                result = subprocess.run([args.binary, "--assurance", tier, "--schema", path],
                                        input=spelling, capture_output=True, text=True, timeout=30)
                require(result.returncode == rc and not result.stderr and json.loads(result.stdout) == answer,
                        (spelling, tier, result))
    direct(args.binary, path, ordinary, expected)


def replay(args, path):
    raw = deferred("materialization.catalog", "copy.catalog", "cursor_environment", "group_by", "having")
    size = len(raw)
    require(size == 41, "changed raw source selection")
    all_cases = raw + [(f"extra{i}", q) for i, q in enumerate(EXTRA + UNCHANGED)]
    sources = [q for _, q in all_cases]
    docs = typed(args.binary, path, sources, {"tables": []})
    rows = [d["static"] for d in docs]
    trees = [d["ast"] for d in docs]
    pairs = [(i, q, doc["canonical"]) for (i, q), doc in zip(all_cases, docs, strict=True)]
    # Bind all executable text and trees before starting a database.
    require(digest(pairs[:size]) == PAIRS and digest(trees[:size]) == TREES and
            digest([p[1:] for p in pairs[size:]]) == CONTROL_PAIRS and digest(trees[size:]) == CONTROL_TREES,
            "unreviewed wrapper or query")
    restored = rows if args.baseline else list(map(previous, rows))
    start = size + len(EXTRA)
    if not args.baseline:
        for index, expected in CTAS_ERRORS.items():
            restored[start + index] = previous_ctas(rows[start + index], *expected)
        # The missing function in the view target precedes HAVING DEFAULT.
        view = rows[start + 6]
        require(view["status"] == "invalid" and view["evidence"] == "none" and view["externalConditions"]
                and view["contextCommand"] == dict(rule="view-source", sqlstate="42883")
                and view["priorDiagnostic"]["code"] == "having" and view["diagnostic"]["code"] == "postgresql.42883"
                and not any(k.startswith("output") for k in view), view)
        restored[start + 6] = dict(assurance=view["assurance"], diagnostic=view["priorDiagnostic"],
                                   evidence="none", profile=view["profile"], status="unsupported")
    require(digest(restored[:size]) == PRIOR and digest(restored[size:]) == CONTROL_PRIOR, "prior report changed")
    require(not any("sourceLookup" in r for r in rows[size + len(EXTRA):]), "overrode competing error")
    for schema, pin in EXPLICIT:
        explicit = typed(args.binary, path, sources, schema)
        require(digest([d["static"] for d in explicit]) == pin, "explicit context changed")
    forms, replayed = paired(args.binary, path, {"tables": [], "rawModeVariables": []}, sources)
    require(forms == [p[2] for p in pairs] and replayed == rows, "raw variable context changed")
    tiers(args, path, pairs[:start], rows[:start])
    if not args.baseline:
        changed = [*CTAS_ERRORS, 6]
        direct(args.binary, path, [pairs[start + i] for i in changed], [rows[start + i] for i in changed])
    records = []
    with local_cluster(args.local_bin) as db:
        for j, ((label, sql, form), ast, row) in enumerate(zip(pairs, trees, rows, strict=True)):
            native = observe(db, sql)
            require(native == observe(db, form), ("canonical query failure changed", label))
            if not args.baseline and j < start:
                inspect(row, ast, native)
            if not args.baseline and j - start in CTAS_ERRORS:
                require(native["state"] == row["controlQuery"]["sqlstate"], (label, row, native))
            if not args.baseline and j == start + 6:
                require(native["state"] == row["contextCommand"]["sqlstate"], (label, row, native))
            records.append(dict(id=label, sql=sql, canonical=form, native=native))
    observations = [r["native"] for r in records]
    require(digest(observations[:size]) == NATIVE and digest(observations[size:]) == CONTROL_NATIVE,
            "native error order changed")
    return dict(postgres=160015, baseline=args.baseline, pairSha256=PAIRS, treeSha256=TREES, priorSha256=PRIOR,
                nativeSha256=NATIVE, records=records[:size], controls=records[size:],
                counts=Counter(r["trigger"] for r in observations[:size]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    before = sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp:
        report = replay(args, Path(tmp) / "context.json")
    require(before == sha256(args.binary.read_bytes()).hexdigest(), "binary changed")
    report["parserSha256"] = before
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("PASS", len(report["records"]), "source pairs", report["counts"], len(report["controls"]), "controls")


if __name__ == "__main__":
    main()
