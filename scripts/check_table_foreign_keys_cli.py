#!/usr/bin/env python3
"""Check CREATE TABLE foreign-key binding using PostgreSQL 16.15 catalogs."""
import argparse
from collections import Counter
from pathlib import Path
import json
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_production_pairs_cli import EMPTY
from check_table_declaration_defects_cli import execute
from check_vendored_postgresql_cli import collect

PAIRS = "48e37402a694978390aaeb6a830bdceeab6256043503dc258b414607a1a65441"
NATIVE = "a7141c6ceac9a1a4da6e4ec7ce4fb74425ab3d170ae83badfd2900776edbaaca"
DETAILS = "0f6cfe34fae45da42b7da6998f4c385bb220087761362c20f15e2f38d22fa3e0"
PRIOR = {112, 113, 114, 115}
SELF = {30, 31, 32, 33, 34, 69, 71, 72, 73, 88, 94, 96, 111, 117, 126, 127}
PLACED = {30, 32, 71, 72, 73, 88, 94, 96, 111, 117, 126, 127}
GUARDED, SYSTEM = 29, 64
PRESERVED = PRIOR | SELF | {GUARDED, SYSTEM}


def corpus():
    commit, _, sources, _ = collect()
    prefix = re.compile(r"(?i)^\s*create\s+(?:(?:global|local)\s+)?(?:(?:temp|temporary|unlogged)\s+)?table\b")
    # PostgreSQL rejects the ON UPDATE column list on line 470 with 0A000.
    excluded = ("src/test/regress/sql/foreign_key.sql", 470)
    rows = sorted(q for q, loc in sources.items() if prefix.match(q) and re.search(r"(?i)\breferences\b", q)
                  and tuple(loc[0][:2]) != excluded)
    require(commit == COMMIT and len(rows) == 129, "changed FK inputs")
    return rows


def changed():
    return [q for i, q in enumerate(corpus()) if i not in PRESERVED]


def open_lookup(report, state=None):
    from check_table_declaration_actions_cli import legacy_control
    report = legacy_control(report, state)
    info = report["staticContract"]
    require(report["status"] == info["status"] == "unsupported" and code(report) == "ddl_shape" and
            "refutation" not in report and "outputCatalog" not in report and
            info["kind"] == "table-prerequisites" and info["resolution"] == "registration", report)


def dependency(report, baseline, reason="ddl.reference_table"):
    if baseline:
        open_lookup(report)
        return
    info = report["staticContract"]
    require(report["status"] == info["status"] == "invalid" and code(report) == info["obstruction"] == reason and
            report["refutation"] == "foreign-key-target" and "outputCatalog" not in report and
            info["kind"] == "table-prerequisites" and info["resolution"] == "foreign-key-refutation" and
            info["stage"] == "catalog-check" and info["obligations"] == [] and not info["guarded"] and
            info["referencedTable"][-1] != info["target"][-1] and
            info["conditions"] == report["externalConditions"] and info["conditions"], report)
    return [info[k] for k in ("localColumns", "referencedTable", "referencedColumns")]


def schema(name, *columns):
    return dict(name=name, columns=[dict(name=k, type="integer") for k in columns])


def controls(db, binary, path, baseline):
    inline = "CREATE TABLE child (x int REFERENCES public.base(a))"
    pair = 'CREATE TABLE child (x int, y int, FOREIGN KEY(y,x) REFERENCES "Key"(b,a))'
    many = 'CREATE TABLE child (x int REFERENCES base(a), y int REFERENCES "Key"(a))'
    later = "CREATE TABLE child (x int PRIMARY KEY, y int REFERENCES child, z int REFERENCES base)"
    base, key = schema("base", "a"), schema("Key", "a", "b")
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE base (a integer PRIMARY KEY)")
        # Two target lookups, one supplied and one missing.
        for sql, rows, binding in [(many, [base], [["y"], ["Key"], ["a"]]),
                                   (pair, [base], [["y", "x"], ["Key"], ["b", "a"]])]:
            (form,), (report,) = paired(binary, path, dict(tables=rows), [sql])
            trace = dependency(report, baseline)
            require(baseline or trace == binding, (sql, trace))
            require(execute(db, sql, "child") == execute(db, form, "child") == "42P01", sql)
            direct(binary, path, [(0, sql, form)], [report])
        db.execute('CREATE TABLE "Key" (a integer PRIMARY KEY)')
        partial = schema("Key", "a")
        (form,), (report,) = paired(binary, path, dict(tables=[base, partial]), [pair])
        trace = dependency(report, baseline, "ddl.reference_columns")
        require(baseline or trace == [["y", "x"], ["Key"], ["b", "a"]], report)
        require(execute(db, pair, "child") == execute(db, form, "child") == "42703", pair)
        direct(binary, path, [(0, pair, form)], [report])
        db.execute('ALTER TABLE "Key" ADD COLUMN b integer, ADD UNIQUE(a,b)')
        # Restoring the target columns removes the objection. The compact
        # catalog still omits index, namespace and storage information.
        queries = [inline, pair, many, later]
        forms, reports = paired(binary, path, dict(tables=[base, key]), queries)
        for sql, form, report in zip(queries, forms, reports, strict=True):
            open_lookup(report)
            require(execute(db, sql, "child") == execute(db, form, "child") == "00000", sql)
        direct(binary, path, [(i, q, forms[i]) for i, q in enumerate(queries)], reports)

    (form,), (report,) = paired(binary, path, EMPTY, [later])
    trace = dependency(report, baseline)
    require(baseline or trace == [["z"], ["base"], []], report)
    require(execute(db, later, "child") == execute(db, form, "child") == "42P01", later)
    # A non-table relation may occupy the destination even when tables is empty.
    guarded = inline.replace("TABLE child", "TABLE IF NOT EXISTS child")
    with db.transaction(force_rollback=True):
        db.execute("CREATE VIEW child AS SELECT 1 AS x")
        (form,), (report,) = paired(binary, path, EMPTY, [guarded])
        if not baseline:
            from check_table_declaration_actions_cli import inspect_action
            require(inspect_action(report) == "postgresql.42P01" and
                    report["tableDeclarationAction"]["ifNotExists"], report)
        open_lookup(report, "42P01")
        oid = db.execute("SELECT 'child'::regclass::oid").fetchone()
        require(execute(db, guarded, "child") == execute(db, form, "child") == "00000" and
                oid == db.execute("SELECT 'child'::regclass::oid").fetchone(), guarded)
    with db.transaction(force_rollback=True):
        db.execute("CREATE VIEW base AS SELECT 1 AS a")
        (form,), (report,) = paired(binary, path, EMPTY, [inline])
        dependency(report, baseline)
        require(execute(db, inline, "child") == execute(db, form, "child") == "42809", inline)

    # Qualified input rows ordinarily request a full namespace. Even an
    # invisible table with the right name and fields can defeat a refusal.
    for table, error in [(dict(base, schema="other", exposeUnqualified=False), None),
                         (dict(schema("base", "b"), schema="public"), "ddl.reference_columns"),
                         (dict(key, schema="public"), "ddl.reference_table")]:
        (form,), (report,) = paired(binary, path, dict(tables=[table]), [inline])
        if baseline or error is None:
            require(report["status"] == "unsupported" and code(report) == "ddl_namespace" and
                    "refutation" not in report, report)
            # Unresolved schema-aware catalogs use the generic executable
            # fallback, which lacks the independent DDL contract.
            for text in (inline, form):
                for mode in ("contract", "checked"):
                    proc = subprocess.run([binary, "--assurance", mode, "--schema", path],
                                          input=text, text=True, capture_output=True, timeout=30)
                    value = json.loads(proc.stdout)
                    require(not proc.stderr and proc.returncode == EXIT_CODES[value["status"]], proc)
                    if mode == "contract":
                        require(value == report, value)
                    else:
                        require(value["status"] == "rejected" and code(value) == "expanded.rejected"
                                and "refutation" not in value, value)
        else:
            require(dependency(report, False, error) == [["x"], ["public", "base"], ["a"]], report)
            direct(binary, path, [(0, inline, form)], [report])
    for query, snapshot, stock in [
        ("CREATE TABLE child (x int REFERENCES base)", dict(tables=[base]), None),
        ("CREATE TABLE child (x int REFERENCES base(tableoid))", dict(tables=[base]), None),
        ("CREATE TABLE child (x int REFERENCES child(a))", EMPTY, None),
        ("CREATE TABLE child (x int REFERENCES pg_catalog.pg_class(oid))", EMPTY, ("42501", "system-reference")),
        ("CREATE TABLE child (x int REFERENCES pg_temp.base(a))", EMPTY, ("3F000", "reference-namespace")),
    ]:
        (form,), (report,) = paired(binary, path, snapshot, [query])
        if stock and not baseline:
            from check_stock_table_analysis_cli import previous
            require(execute(db, query, "child") == execute(db, form, "child") == stock[0], query)
            report = previous(report, *stock)
        open_lookup(report)
    for snapshot in [dict(tables=[], extra=True), dict(tables=[], rawModeVariables=["x"]),
                     dict(tables=[], tableStorage={})]:
        _, (report,) = paired(binary, path, snapshot, [inline])
        require("refutation" not in report and "staticContract" not in report, report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    queries = corpus()
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "catalog.json"
        controls(db, args.binary, path, args.baseline)
        forms, reports = paired(args.binary, path, dict(tables=[]), queries)
        require(digest(list(zip(queries, forms, strict=True))) == PAIRS, "changed FK DDL pairs")
        details, native = [], []
        for i, (q, form, report) in enumerate(zip(queries, forms, reports, strict=True)):
            state = execute(db, q, "child")
            require(state == execute(db, form, "child"), (q, form, state))
            native.append(state)
            if i in PRIOR:
                require(report["status"] == "invalid" and code(report) == "ddl.parent_table" and
                        report["refutation"] == "table-parent" and state == "42P01", report)
            elif i in PLACED and not args.baseline:
                from check_standalone_placement_cli import native_pair
                require(state == "00000" and i in SELF, (i, state))
                native_pair(db, report, q, form, None)
            elif i in PRESERVED:
                open_lookup(report, state)
                require(report["staticContract"]["guarded"] == (i == GUARDED), q)
            else:
                details.append(dependency(report, args.baseline))
        states = Counter(s for i, s in enumerate(native) if i not in PRESERVED)
        require(digest(native) == NATIVE and states == {"42P01": 101, "3F000": 2, "42704": 4}, states)
        require(len(details) == len(changed()) == 107 and (args.baseline or digest(details) == DETAILS),
                "changed local columns, targets or referenced columns")
        direct(args.binary, path, [(i, q, forms[i]) for i, q in enumerate(queries)], reports)
        require(paired(args.binary, path, EMPTY, queries) == (forms, reports), "changed with empty variables")
    print(f"PG16.15 CREATE TABLE foreign keys, 107 {'deferred' if args.baseline else 'refuted'}, "
          f"{0 if args.baseline else len(PLACED)} self-references registered, {dict(states)}")


if __name__ == "__main__":
    main()
