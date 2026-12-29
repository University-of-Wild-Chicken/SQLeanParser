#!/usr/bin/env python3
"""CREATE TABLE LIKE with compact and complete relation-name inputs."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, digest, direct, paired
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_table_creation_prerequisites_cli import NAMES
from check_table_declaration_actions_cli import legacy_control
from check_table_shape_obligations_cli import HEAD
from check_vendored_postgresql_cli import collect

IDS = (211, 213, 218, 219, 314, 358, 409, 411, 415, 417, 418, 419, 420, 421, 422, 430, 448, 529,
       535, 536, 537, 539, 540, 575, 598, 646, 661, 662, 664, 665, 714, 804, 808, 819, 838, 840,
       841, 842, 843, 844, 845, 846, 859, 904, 905, 906, 982, 987, 988, 992, 1031, 1032, 1033,
       1037, 1063, 1075, 1077, 1078, 1079, 1080, 1083, 1084, 1085, 1184, 1199, 1235, 1757, 1758,
       1831, 1832, 1833, 1834, 1839, 1841, 1842, 1844, 1845, 1886, 1887, 1983, 1986, 2094, 2196,
       2232, 2546, 2686, 2698, 2699, 2715, 2718, 2937, 2941, 2982, 3126, 3169, 3170, 3430, 3433, 3466, 3497)
ADDED = {808, 843, 844, 845, 846, 859, 988, 1080, 1083, 1084, 1085, 1986, 2196, 2232, 2715, 3170, 3497}
PAIRS = "359f377e35e6d1341cef2069ac096d75a569936ea583ebf77120f67d196f3739"
COMPACT = "2f800d539519f2e744919c198629759b1dc5fb25dc29bc1e5ab6e7967125c58c"
BEFORE = "14010ef71862aaa18d81bcd8e423684ae84369e02bd281e93f329008f25e924e"
AFTER = "5456ff196aa95e435f7b20f407943b9e0a2174dac4680343653452a682b62581"


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--report-json", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    if args.report_json:
        inputs = [args.binary, args.local_bin / "postgres", args.baseline]
        require(args.report_json.resolve() not in {p.resolve() for p in inputs if p},
                "refusing to overwrite inputs")
    return args


def upstream(ids):
    _, _, sources, _ = collect()
    population = sorted(q for q in sources if HEAD.match(q))
    require(len(population) == 3682 and
            digest(population) == "167f3257cce089e606d5cd5b450ea05e9c3cbb52e2bfc2030b4d7f22328a55b8",
            "changed CREATE TABLE population")
    require(list(ids) == sorted(set(ids)), ids)
    return [population[i] for i in ids]


def namespace_changes():
    return {q: ("invalid", "ddl.copy_source") for q in upstream(sorted(ADDED))}


def native(db, text):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(text, prepare=True)
    except psycopg.Error as error:
        return error.sqlstate
    return "00000"


def snapshot(db):
    return dict(tables=[], tableNamespace=db.execute(NAMES).fetchone()[0])


def missing(report, source):
    require(report["status"] == "invalid" and code(report) == "ddl.copy_source" and
            report.get("refutation") == "table-copy-source" and report.get("missingCopySource") == source and
            "outputCatalog" not in report and report["evidence"] == "none" and
            len(report["externalConditions"]) == 2, (source, report))


def controls(db, binary, path):
    # A table-only inventory does not settle the existence of a view.
    plain = "CREATE TEMP TABLE child (LIKE src)"
    qualified = "CREATE TEMP TABLE child (LIKE public.src)"
    guarded = "CREATE TEMP TABLE IF NOT EXISTS child (LIKE src)"
    multiple = "CREATE TEMP TABLE child (LIKE src, LIKE other_src)"
    stock = "CREATE TEMP TABLE child (LIKE pg_class)"
    alias = "CREATE TEMP TABLE child (LIKE pg_temp.src)"
    unlisted = "CREATE TEMP TABLE child (LIKE missing.src)"
    texts = [plain, qualified, guarded, multiple, stock, alias, unlisted]
    _, compact = paired(binary, path, {"tables": []}, texts)
    from check_definition_lookup_cli import refusal
    require(all("missingCopySource" not in r for r in compact) and
            code(compact[0]) == "ddl.like_source" and legacy_control(compact[0], "42P01")["status"] == "unsupported",
            compact)
    require(refusal(compact[2], "table", "42P01")["status"] == "unsupported", compact[2])
    for edit in (lambda env: env["tableNamespace"]["searchPath"].remove("pg_catalog"),
                 lambda env: env.update(rawModeVariables=["x"]),
                 lambda env: env.update(extra=True)):
        incomplete = snapshot(db)
        edit(incomplete)
        _, (result,) = paired(binary, path, incomplete, [plain])
        require(result["status"] == "unsupported" and "missingCopySource" not in result, result)
    for present in (False, True):
        with db.transaction(force_rollback=True):
            if present:
                db.execute("CREATE VIEW src AS SELECT 1 AS i")
            _, rows = paired(binary, path, snapshot(db), texts)
            if present:
                require(all(r["status"] == "unsupported" for r in rows[:2]), rows)
            else:
                missing(rows[0], ["src"])
                missing(rows[1], ["public", "src"])
            missing(rows[3], ["other_src" if present else "src"])
            require(all(r["status"] == "unsupported" for r in (rows[2], *rows[4:])), rows)
            expected = ["00000" if present else "42P01"] * 3 + ["42P01", "00000", "42P01", "3F000"]
            require([native(db, text) for text in texts] == expected, ("guards", present))
    with db.transaction(force_rollback=True):
        db.execute("CREATE VIEW child AS SELECT 1 AS i")
        sql = "CREATE TABLE IF NOT EXISTS child (LIKE missing_src)"
        env = snapshot(db)
        _, (skip,) = paired(binary, path, env, [sql])
        require(skip["status"] == "valid" and skip["catalogUnchanged"] and skip["outputCatalog"] == env and
                native(db, sql) == "00000", skip)
    # A registered standalone composite supports a real output transition.
    with db.transaction(force_rollback=True):
        db.execute("CREATE TYPE src AS (i integer)")
        sql = "CREATE TABLE child (LIKE src INCLUDING ALL)"
        env = snapshot(db)
        env["tableSources"] = dict(compositeTypes=[dict(id=["public", "src"], fields=[["i", "int4"]], usable=True)],
                                   tables=[], plainCopies=[["public", "src"]])
        _, (row,) = paired(binary, path, env, [sql])
        require(row["status"] == "valid" and "missingCopySource" not in row, row)
        table, = row["outputCatalog"]["tables"]
        db.execute(sql)
        fields = db.execute("""SELECT attname, format_type(atttypid,atttypmod), NOT attnotnull
                FROM pg_attribute WHERE attrelid='public.child'::regclass AND attnum>0 AND NOT attisdropped
                ORDER BY attnum""").fetchall()
        require(table["name"] == "child" and table["schema"] == "public" and
                [(c["name"], c["type"].lower(), c["nullable"]) for c in table["columns"]] == fields, (table, fields))


def main():
    args = arguments()
    sources = upstream(IDS)
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "env.json"
        db.execute("CREATE ROLE copy_owner NOLOGIN")
        db.execute("GRANT USAGE, CREATE ON SCHEMA public TO copy_owner")
        db.execute("SET ROLE copy_owner")
        env = snapshot(db)
        forms, current = paired(args.binary, path, {"tables": []}, sources)
        # This projection assumes a vacant namespace. Keep the older
        # prerequisite digest and check every new source refusal first.
        require(all(code(row) == "ddl.like_source" for row in current), "changed compact LIKE checks")
        pending = [legacy_control(row, "42P01") for row in current]
        pairs = list(zip(IDS, sources, forms, strict=True))
        require(digest(pairs) == PAIRS and digest(pending) == COMPACT, "changed inputs or compact reports")
        if args.baseline:
            old_forms, old = paired(args.baseline, path, env, sources)
            require(old_forms == forms and digest(old) == BEFORE, "changed pre-pass reports")
        canonical, rows = paired(args.binary, path, env, sources)
        require(canonical == forms and digest(rows) == AFTER, "changed namespace rendering or static decisions")
        observed = []
        for index, ((i, sql, form), compact, row) in enumerate(zip(pairs, pending, rows, strict=True)):
            require(compact["status"] == "unsupported" and code(compact) == "ddl_shape", i)
            if i in ADDED:
                missing(row, compact["staticContract"]["sources"][0])
                if args.baseline:
                    require(old[index]["status"] == "unsupported", i)
            else:
                require(row["status"] == "invalid" and code(row) == "postgresql.42P01" and
                        (not args.baseline or row == old[index]), ("precise diagnostic lost", i, row))
            states = [native(db, text) for text in (sql, form)]
            require(states == ["42P01", "42P01"], (i, sql, states))
            observed.append(states)
        require(env == snapshot(db), "namespace drift")
        selected = [(pair, row) for pair, row in zip(pairs, rows, strict=True) if pair[0] in ADDED]
        require(len(selected) == len(ADDED) == 17, "changed number of missing-copy witnesses")
        direct(args.binary, path, *zip(*selected))
        controls(db, args.binary, path)
        if args.report_json:
            args.report_json.write_text(json.dumps(dict(
                serverVersion=db.info.server_version, pairs=pairs, reports=rows, added=sorted(ADDED),
                observedSQLStates=observed, namespace=env["tableNamespace"],
                compactSha256=digest(current), priorCompactSha256=COMPACT),
                indent=2, sort_keys=True) + "\n")
    print("LIKE PostgreSQL 16.15: 100 compact source refusals, 17 namespace refutations and 83 precise rejections")


if __name__ == "__main__":
    main()
