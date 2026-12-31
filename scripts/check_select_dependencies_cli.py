#!/usr/bin/env python3
"""SELECT range and regclass dependencies against PostgreSQL 16.15.

Only Parse the reviewed queries. Some upstream commands call volatile
functions that must never be run by this gate.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_vendored_postgresql_cli import collect

EMPTY = {"tables": []}
TABLE = "select.missing_relation"
CAST = "select.missing_regclass"
PROFILE = "sqlean-pg16-select-dependencies-v0.1"
# Indices into the sorted unique upstream corpus. The form digest below
# pins both spellings before Parse. KEPT includes CTEs and stock lookups.
TABLES = [
    15371, 15372, 16647, 17781, 17782, 17783, 18757, 18891, 18931, 19173, 19361, 19362, 19363,
    19364, 19365, 19366, 19367, 19368, 19415, 19877, 19878, 20152, 20647, 20862, 21215, 21216,
    21652, 21977, 21978, 21979, 21980, 21981, 21982, 21984, 21985, 22248, 22249, 22357, 22370,
    22385, 22386, 22692, 22693, 23462, 23468, 23469, 23584, 23585, 23586, 32971, 32972, 32973,
    32974, 33017, 33018, 33019, 33023, 33164, 34320, 34443, 34444, 34724, 34766, 34876, 35014,
    35015, 35019, 36107, 36248, 36266, 36267, 36268, 36595, 36767, 36861, 36868, 37069, 37070,
]
CASTS = [
    16213, 16214, 16215, 16216, 16346, 17536, 18271, 18786, 18787, 19022, 19030, 19072, 19177,
    19178, 19421, 19660, 19966, 20959, 21217, 21218, 21219, 21393, 21394, 21395, 21396, 21397,
    21399, 21400, 21401, 21402, 21403, 21446, 21447, 21588, 21603, 21623, 21964, 21965, 21993,
    22006, 22007, 22008, 22009, 22010, 22011, 22012, 22015, 22016, 22017, 22018, 22137, 22195,
    22196, 22250, 23347, 33376, 34691, 34692, 35041, 35338, 35339, 35340, 35341, 35342, 35343,
    35344, 35345, 35346, 35347, 35348, 35349, 35350, 35351, 35352, 36281, 36282, 36307, 36310,
    36311, 36312, 36313, 36381, 36516, 36517, 36605, 37059, 37060, 37136,
]
KEPT = [
    15352, 15353, 19174, 19232, 21369, 21622, 21999, 25073, 25074, 25079, 25080, 25081, 25092,
    25093, 25097, 25102, 25103, 25104, 25108, 25110, 25116, 25118, 25120, 25125, 25132, 25137,
    25150, 25170, 25171, 25175, 25182, 25185, 25187, 34641, 36588, 36589, 36602, 36603, 36950,
    37740, 37796, 37797, 37798, 37799, 37801,
]
EXPECTED = {**dict.fromkeys(TABLES, TABLE), **dict.fromkeys(CASTS, CAST)}


def corpus():
    commit, _, texts, _ = collect()
    rows = sorted(texts)
    require(commit == COMMIT and len(rows) == 37807 and
            digest(rows) == "f349f77e54a537594d8cebea40707cf7dac84c3599e123f4c267300cb218ec56" and
            len(set(TABLES + CASTS + KEPT)) == 211 and len(EXPECTED) == 166, "SELECT corpus drift")
    return rows


def changed():
    rows = corpus()
    return {rows[i]: ("invalid", reason) for i, reason in EXPECTED.items()}


def observe(db, text):
    from psycopg import pq
    # Empty statement name replaces the previous unnamed statement. Use
    # the extended protocol, and never request a Bind or Execute.
    reply = db.pgconn.prepare(b"", text.encode("utf-8"))
    if reply.status == pq.ExecStatus.COMMAND_OK:
        return "00000"
    require(reply.status == pq.ExecStatus.FATAL_ERROR, reply.status)
    return reply.error_field(pq.DiagnosticField.SQLSTATE).decode()


def inspect(row, reason):
    plan = row["staticContract"]
    require(row["status"] == "invalid" and row["profile"] == PROFILE and code(row) == reason and
            row["refutation"] == "select-dependency" and row["evidence"] == "none" and
            not {"outputCatalog", "outputColumns", "skipped", "catalogUnchanged"} & row.keys() and
            plan["status"] == "invalid" and plan["stage"] == "catalog-check" and
            plan["kind"] == "select-dependencies" and plan["resolution"] == "closed-relations" and
            plan["obstruction"] == reason and plan["obligations"] == [] and
            plan["conditions"] == row["externalConditions"] and plan["conditions"] and
            any("pg_catalog.regclass" in c for c in plan["conditions"]) == (reason == CAST), row)
    return plan["missingRelation"]


PRIOR_CHECKED = "bc0f3f09ba8993d7ab46fa27f0eed1689679e1b9b2de9057ebcc12045b4f0759"


def previous(binary, path, cases, rows, checked_digest=PRIOR_CHECKED):
    # Prior executable reports can differ from declarative deferrals.
    def replay(item):
        (i, original, form), row = item
        require(row["status"] == "unsupported", (i, row))
        checked = []
        for sql in (original, form):
            for tier in ("contract", "checked"):
                p = subprocess.run([binary, "--schema", path, "--assurance", tier],
                                   input=sql, text=True, capture_output=True, timeout=30)
                report = json.loads(p.stdout)
                require(p.returncode == EXIT_CODES[report["status"]] and not p.stderr, (i, tier, p))
                if tier == "contract":
                    require(report == row, (i, report, row))
                else:
                    checked.append(report)
        require(checked[0] == checked[1], (i, checked))
        return i, checked[0]

    with ThreadPoolExecutor(max_workers=3) as pool:
        reports = list(pool.map(replay, zip(cases, rows, strict=True)))
    require(digest(reports) == checked_digest,
            "prior SELECT executable reports changed")


def upstream(args, path, db):
    sql = corpus()
    ids = sorted(TABLES + CASTS + KEPT)
    texts = [sql[i] for i in ids]
    forms, rows = paired(args.binary, path, EMPTY, texts)
    items = list(zip(ids, texts, forms, strict=True))
    before = args.baseline or args.before_inputs
    prior = before or args.before_required_calls or args.before_select_requirements
    forms_pin = ("7f906d5373301ab7fab05cac5789f9f0668c53a2e0099b9dd6e399faa78d16d8"
                 if prior or args.before_obligations else
                 "3a1301a44f01ce528367d19c7a2926a7057473485592077e082c29975f30ec05")
    require(digest(items) == forms_pin, "unreviewed SELECT spelling")
    retained = [(i, row) for i, row in zip(ids, rows, strict=True) if i in KEPT]
    # Retain historical checks for scoped inputs, recursive order and
    # count, and the subsequent collation and mutation refutations.
    scoped = {25097, 25102, 25103, 25104, 25108, 25120, 25175, 37801}
    recursive = {25074, 25081, 25132}
    if not prior and not args.before_obligations:
        from check_scalar_operands_cli import restore
        from check_window_sources_cli import restore_windows
        from check_table_source_lookup_cli import restore_sources
        from check_expression_resolution_cli import restore_expressions
        retained = restore_expressions(retained, 13)
        retained = restore_windows(restore_sources(retained, 2, 11), 1)
        retained = restore(retained, 2, "63a0503ae9c4ef057052d9c9285788c10038f6b2b6777e3b1fcdd15aa05e8930")
    untouched = [(i, r) for i, r in retained if i not in scoped | recursive]
    if prior:
        require(len(untouched) == 34 and digest(untouched) ==
                "afbbafa5a91ecf0a63da03a2cdcead34628982e6f18f48990c5784c8d3b25742",
                "prior SELECT reports changed")
    else:
        untouched = [(i, row) for i, row in untouched if i not in {25092, 25093, 25125}]
        require(len(untouched) == 31 and digest(untouched) ==
                ("d08566874a42b4dcc90079590dc57408074e058f3da62a88b2a106b137a021d8"
                 if args.before_obligations else
                 "032af655b96040d1bb0e63fe6a2490a30a3c491498d28d6bcf977fdbbd6d41f6"),
                "unrelated SELECT reports changed")
    if before or args.before_required_calls:
        require(digest([(i, r) for i, r in retained if i not in scoped]) ==
                "06e49126a45f7fe60542c9576158d61ef2caae228ebf332c855fb0235e5a9474",
                "prior recursive controls changed")
        pin = ("fef50b4e44f8af12166f4ae041a4bd6ee0ed836c2295f0d1277f777d192f463c" if before else
               "1ae374e6167a3726c36b3deae3f23d97ad69545926e5991b45e76bab39b4de98")
    elif args.before_select_requirements:
        pin = "b4f7772baf25efeda1556bf5264d615dcce4c0435dc460860fdac20ff5d27a1a"
    else:
        pin = ("eb510f9c20173e42b455e923c193dbdd81fcf011196332e58c22e314d40c919d"
               if args.before_obligations else
               "94681c6e964b516e8de9079a278f7bba26702b148b9e5d88c4740d11a11ed993")
    require(digest(retained) == pin, "WITH dependency reports changed")
    if args.baseline:
        require(digest(rows) == "198c511f7a11b95bf5705e65f114c82b9e21517775df76e3f56db8ac22346b3b",
                "prior SELECT reports changed")
    states, paths, cases, reports = [], [], [], []
    for item, row in zip(items, rows, strict=True):
        i, original, form = item
        if i not in EXPECTED:
            continue
        if not args.baseline:
            paths.append((i, inspect(row, EXPECTED[i])))
        state = observe(db, original)
        require(state in {"42P01", "42883"} and state == observe(db, form), (i, original, state))
        states.append((i, state))
        cases.append(item)
        reports.append(row)
    require(digest(states) == "0a0d22764ea72403b3e42671fb6eabbf46f0dbfe12f2bda520e87f20d1602754", states)
    if args.baseline:
        previous(args.binary, path, cases, reports)
    else:
        require(digest(paths) == "95a2ba6bedac3a7d52ed628cac4e87422c02c08fc583317fa53de7cd24b8fed3", paths)
        direct(args.binary, path, cases, reports)
    print("PostgreSQL 16.15 SELECT dependencies", dict(Counter(EXPECTED.values())),
          "controls", len(retained) if before else (37 if args.before_required_calls else len(untouched)), "native", dict(Counter(s for _, s in states)))


def stock_probes(binary, path, db, table, probes, rendered, rows):
    """Check stock decisions before comparing the original open obligations."""
    from check_guarded_utility_syntax_cli import describe
    from check_initial_standalone_calls_cli import previous as prior_call
    from check_stock_query_analysis_cli import compare

    forms, supplied = paired(binary, path, dict(tables=[table]), probes)
    require(forms == rendered, "supplied catalog changed SELECT spelling")
    for i, state in [(1, "22P02"), (3, "00000"), (4, "00000"), (6, "42P01"),
                     (7, "0A000"), (8, "42P01"), (10, "42P01"), (11, "42P01")]:
        fields = [("regclass", 2205)] if state == "00000" else []
        require(describe(db, probes[i]) == describe(db, rendered[i]) == (state, fields), probes[i])
        row, old = rows[i], supplied[i]
        reason = {10: "namespace_alias", 11: "database_reference"}.get(i, "type_catalog_missing")
        require(old["status"] == "unsupported" and code(old) == reason and old["evidence"] == "none"
                and old["profile"] == ("sqlean-basic-select-v0.37" if i >= 10 else
                                       "sqlean-pg16-catalog-cast-v0.1")
                and not {"standaloneCalls", "controlPrincipal", "queryAnalysis"} & old.keys(), (i, old))
        if i == 3:
            native = dict(status="described", parameters=[], columns=[("regclass", "regclass")])
            require(row["standaloneCalls"]["rule"] == "registry" and prior_call(row, native) == old,
                    (i, row, old))
        elif i == 11:
            require(row["profile"] == "sqlean-pg16-initial-catalog-v0.1" and row["externalConditions"]
                    and row["controlPrincipal"] == dict(rule="database-range", sqlstate=state)
                    and row["status"] == "invalid" and row["evidence"] == "none" and "outputColumns" not in row
                    and code(row) == "postgresql." + state and row["priorDiagnostic"] == old["diagnostic"], row)
        else:
            compare(row, reason, dict(occurrence=probes[i], sqlstate=state, fields=[list(f) for f in fields]))
            require(row["queryAnalysis"]["rule"] == ("expression-input" if i == 10 else "registry-input")
                    and row["priorDiagnostic"] == old["diagnostic"], (i, row, old))
        rows[i] = old


def controls(args, path, db):
    queries = [
        ("SELECT * FROM unnest(ARRAY(SELECT x FROM t))", TABLE, ["t"]),
        ("SELECT * FROM unnest((SELECT array_agg(x ORDER BY x) FROM t))", TABLE, ["t"]),
        ("SELECT * FROM (VALUES(1)) a(x), LATERAL (SELECT x FROM t) b", TABLE, ["t"]),
        ("SELECT 't'::regclass", CAST, ["t"]),
        ("SELECT abs(('t'::regclass)::int)", CAST, ["t"]),
        ("SELECT 1 WHERE false AND 't'::regclass IS NULL", CAST, ["t"]),
        ("SELECT * FROM pg_class WHERE oid IN ('pg_class'::regclass, 't'::regclass)", CAST, ["t"]),
        ("VALUES (1), ('t'::regclass::int)", CAST, ["t"]),
        ("SELECT 'public.t'::pg_catalog.regclass", CAST, ["public", "t"]),
    ]
    texts = [text for text, _, _ in queries]
    forms, rows = paired(args.binary, path, EMPTY, texts)
    require((forms, rows) == paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), texts),
            "empty raw variable list changed SELECT resolution")
    for (text, reason, names), canonical, row in zip(queries, forms, rows, strict=True):
        if args.baseline:
            require(row["status"] == "unsupported", (text, row))
        else:
            require(inspect(row, reason) == names, (text, row))
        require(observe(db, text) == observe(db, canonical) == "42P01", text)
    table = dict(name="t", columns=[dict(name="x", type="int", nullable=False)])
    key = dict(table, name="other", primaryKey=["x"], namedKeys={"t": ["x"]})
    for env in (dict(tables=[table]), dict(tables=[key]), dict(EMPTY, extra=True), None):
        _, resolved = paired(args.binary, path, env, texts)
        require(all(row["profile"] != PROFILE and row.get("refutation") != "select-dependency"
                    for row in resolved), (env, resolved))
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE public.t(x int NOT NULL)")
        for original, form in zip(texts, forms, strict=True):
            require(observe(db, original) == observe(db, form) == "00000", original)
    # A compact catalog alone cannot prove the identity of a shadowed type.
    shadow = dict(searchPath=["alt", "pg_catalog"], relations=[],
                  enums=[dict(schema="alt", name="regclass", labels=["t"])])
    _, [row] = paired(args.binary, path, dict(EMPTY, typeCatalog=shadow), ["SELECT 't'::regclass"])
    require(row["status"] == "valid" and row["profile"] != PROFILE, row)
    with db.transaction(force_rollback=True):
        db.execute("CREATE SCHEMA alt")
        db.execute("CREATE TYPE alt.regclass AS ENUM ('t')")
        db.execute("SET LOCAL search_path = alt, pg_catalog")
        require(observe(db, "SELECT 't'::regclass") == "00000", "user-defined type ignored")
        require(observe(db, "SELECT 't'::pg_catalog.regclass") == "42P01", "qualified lookup")
    probes = [
        "SELECT 't'::text::regclass", "SELECT 't'::regclass[]", "SELECT 'T'::regclass",
        "SELECT '1234'::regclass", "SELECT 'pg_class'::regclass", "SELECT 't'::app.regclass",
        "SELECT 'pg_temp.t'::regclass", "SELECT 'a.b.t'::regclass", "SELECT '\"t\"'::regclass",
        "SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT missing_function(x)) q",
        "SELECT 1 FROM pg_temp.t", "TABLE postgres.public.t",
    ]
    rendered, open_rows = paired(args.binary, path, EMPTY, probes)
    if not (args.baseline or args.before_inputs or args.before_required_calls or
            args.before_select_requirements or args.before_obligations):
        from check_expression_resolution_cli import previous as prior_expression
        for i, state in [(0, "00000"), (2, "42P01"), (5, "3F000"), (9, "42883")]:
            row = open_rows[i]
            require((row["expressionResolution"]["sqlstate"] or "00000") == state and row["externalConditions"]
                    and observe(db, probes[i]) == observe(db, rendered[i]) == state, (probes[i], row))
            if state == "00000":
                require(row["status"] == "valid" and row["outputColumns"][0]["type"] == "regclass", row)
            else:
                require(row["status"] == "invalid" and code(row) == "postgresql." + state, row)
            open_rows[i] = prior_expression(row)
        stock_probes(args.binary, path, db, table, probes, rendered, open_rows)
    require(all(row["status"] == "unsupported" and row["profile"] != PROFILE for row in open_rows), open_rows)
    _, valid = paired(args.binary, path, EMPTY, [
        "WITH t AS (SELECT 1) SELECT * FROM t", "SELECT (WITH t AS (SELECT 1) SELECT * FROM t)",
        "SELECT to_regclass('t')",
    ])
    require(all(row["status"] == "valid" and row["profile"] != PROFILE for row in valid), valid)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true", help="before the original SELECT dependencies")
    versions.add_argument("--before-inputs", action="store_true", help="before the eight WITH dependencies")
    versions.add_argument("--before-required-calls", action="store_true", help="before recursive dependencies")
    versions.add_argument("--before-select-requirements", action="store_true")
    versions.add_argument("--before-obligations", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        controls(args, path, db)
        upstream(args, path, db)


if __name__ == "__main__":
    main()
