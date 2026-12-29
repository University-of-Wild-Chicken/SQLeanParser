#!/usr/bin/env python3
"""Verify partition and inheritance prerequisites in compact table catalogs."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY
from check_table_declaration_defects_cli import execute
from check_vendored_postgresql_cli import collect


REVIEWED = "629a5999e8cf42b056847392c3a5c933eabecf295cc86fc25116600c37cc9dbd"
CLOSED = {
    ("create_table", 107): ("ddl.partition_rules", "42P17"),
    ("generated", 412): ("ddl.column_rules", "0A000"),
    ("identity", 355): ("ddl.column_rules", "0A000"),
    **{("create_table", n): ("ddl.bound_shape", "42P01") for n in (384, 385, 388, 408, 508, 510)},
    **{("insert", n): ("ddl.bound_shape", "42P01") for n in (540, 541, 542)},
}
PARTITION = "CREATE TABLE child PARTITION OF public.root FOR VALUES IN (1)"
INHERIT = 'CREATE TABLE child () INHERITS (base, "More")'
LIKE = "CREATE TABLE child (LIKE base)"
OF = "CREATE TABLE child OF pair"


def corpus():
    _, _, queries, _ = collect()
    head = re.compile(r"(?i)^\s*create\s+(?:(?:global|local)\s+)?(?:(?:temp|temporary|unlogged)\s+)?table\b")
    clause = re.compile(r"(?i)\bpartition\s+of\b|\binherits\s*\(")
    # The upstream syntax-negative empty IN () is outside the typed cohort.
    rejected = ("src/test/regress/sql/create_table.sql", 321)
    rows = [(q, Path(loc[0][0]).stem, loc[0][1]) for q, loc in queries.items()
            if head.search(q) and clause.search(q) and tuple(loc[0][:2]) != rejected]
    require(len(rows) == 1128, len(rows))
    return sorted(rows)


def check(report, baseline, kind, parent=None):
    info = report["staticContract"]
    status = "unsupported" if baseline else "invalid"
    require(report["status"] == info["status"] == status and
            code(report) == ("ddl_shape" if baseline else "ddl.parent_table") and
            report.get("refutation") == (None if baseline else "table-parent") and
            info["resolution"] == ("registration" if baseline else "parent-refutation") and
            info["kind"] == "table-prerequisites" and info["stage"] == "catalog-check" and
            not info["guarded"] and "outputCatalog" not in report, report)
    if not baseline:
        require(info["parentKind"] == kind and info["missingParent"] in info["sources"] and
                (parent is None or info["missingParent"] == parent) and
                info["conditions"] == report["externalConditions"], report)


def table(name, field):
    return dict(name=name, columns=[dict(name=field, type="integer")])


def controls(db, binary, path, baseline):
    root, base, more = table("root", "i"), table("base", "j"), table("More", "k")
    # The second parent matters, even if a first viable one was supplied.
    for q, rows, kind, missing in [(PARTITION, [base], "partition", ["public", "root"]),
                                   (INHERIT, [base], "inheritance", ["More"]),
                                   (INHERIT, [more], "inheritance", ["base"])]:
        (form,), (report,) = paired(binary, path, dict(tables=rows), [q])
        check(report, baseline, kind, missing)
        direct(binary, path, [(0, q, form)], [report])
    for snapshot in (dict(tables=[], extra=True), dict(tables=[], rawModeVariables=["x"]),
                     dict(tables=[], tableStorage={})):
        _, reports = paired(binary, path, snapshot, [PARTITION, INHERIT])
        require(all("refutation" not in r and "staticContract" not in r for r in reports), reports)
    controls = [LIKE, OF, "CREATE TABLE child () INHERITS (pg_class)",
                "CREATE TABLE child () INHERITS (pg_catalog.pg_class)"]
    guarded = [q.replace("TABLE child", "TABLE IF NOT EXISTS child") for q in (PARTITION, INHERIT)]
    forms, reports = paired(binary, path, EMPTY, controls + guarded)
    if not baseline:
        from check_table_declaration_actions_cli import inspect_action
        require([inspect_action(r) for r in reports[:2]] == ["ddl.like_source", "postgresql.42704"], reports)
        require(reports[0]["tableDeclarationAction"]["missingSource"] == ["base"], reports[0])
        from check_definition_lookup_cli import refusal
        from check_stock_table_analysis_cli import previous
        for q, form, row in zip(controls[2:], forms[2:-2], reports[2:-2], strict=True):
            info = row["tableAnalysis"]["effect"]
            require(info["parent"] == "pg_class" and len(info["columns"]) == 33 and not info["keys"]
                    and all(not c["isLocal"] and c["inheritanceCount"] == 1 for c in info["columns"]), row)
            require(execute(db, q, "child") == execute(db, form, "child") == "00000", q)
        reports = [previous(r, "00000", "inherit-catalog") for r in reports[2:-2]] + [
            refusal(r, "table", "42P01") for r in reports[-2:]]
        for q, form in zip(guarded, forms[-2:], strict=True):
            require(execute(db, q, "child") == execute(db, form, "child") == "42P01", q)
    require(all(code(r) == "ddl_shape" and r["status"] == "unsupported" for r in reports), reports)
    for q, form in zip(guarded, forms[-2:], strict=True):
        for text in (q, form):
            require(execute(db, text, "child", occupied=True) == "00000", text)
    with db.transaction(force_rollback=True):
        # A view can occupy the target even with an empty table inventory.
        db.execute("CREATE VIEW child AS SELECT 1 AS marker")
        before = db.execute("SELECT 'child'::regclass::oid").fetchone()
        for q, form in zip(guarded, forms[-2:], strict=True):
            require(execute(db, q, "child") == execute(db, form, "child") == "00000", (q, form))
        require(before == db.execute("SELECT 'child'::regclass::oid").fetchone(), "guard changed the target")
    with db.transaction(force_rollback=True):
        # Views and composite types are outside the compact table inventory.
        db.execute("CREATE VIEW base AS SELECT 1 AS j")
        db.execute("CREATE TYPE pair AS (i integer)")
        for q, form in zip(controls[:2], forms[:2], strict=True):
            require(execute(db, q, "child") == execute(db, form, "child") == "00000", (q, form))
        wrong = "CREATE TABLE child () INHERITS (base)"
        (form,), (report,) = paired(binary, path, EMPTY, [wrong])
        check(report, baseline, "inheritance", ["base"])
        require(execute(db, wrong, "child") == execute(db, form, "child") == "42809", wrong)
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE root (i int) PARTITION BY LIST (i)")
        db.execute("CREATE TABLE base (j int)")
        db.execute('CREATE TABLE "More" (k int)')
        forms, reports = paired(binary, path, dict(tables=[root, base, more]), [PARTITION, INHERIT])
        for q, form, report in zip([PARTITION, INHERIT], forms, reports, strict=True):
            require(code(report) == "ddl_shape" and report["status"] == "unsupported", report)
            require(execute(db, q, "child") == execute(db, form, "child") == "00000", (q, form))
        direct(binary, path, [(0, PARTITION, forms[0]), (1, INHERIT, forms[1])], reports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    cases = corpus()
    original = [q for q, _, _ in cases]
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        path = Path(folder) / "catalog.json"
        controls(db, args.binary, path, args.baseline)
        forms, reports = paired(args.binary, path, {"tables": []}, original)
        require(digest(list(zip(original, forms, strict=True))) == REVIEWED, "changed table parent pairs")
        states, kinds, retained, sample = Counter(), Counter(), set(), {}
        for i, ((q, file, line), form, report) in enumerate(zip(cases, forms, reports, strict=True)):
            observed = execute(db, q, "child")
            require(observed == execute(db, form, "child"), (q, form, observed))
            if (file, line) in CLOSED:
                reason, state = CLOSED[file, line]
                require(report["status"] == "invalid" and code(report) == reason and
                        report["refutation"] == "table-declaration" and observed == state, (q, report))
                retained.add((file, line))
                sample.setdefault(reason, i)
            else:
                kind = "partition" if re.search(r"(?i)\bpartition\s+of\b", q) else "inheritance"
                check(report, args.baseline, kind)
                kinds[kind] += 1
                states[observed] += 1
                sample.setdefault((kind, observed), i)
        require(kinds == {"partition": 932, "inheritance": 184} and
                states == {"42P01": 1088, "3F000": 28} and retained == set(CLOSED), (kinds, states, retained))
        indices = list(sample.values())
        direct(args.binary, path, [(i, original[i], forms[i]) for i in indices], [reports[i] for i in indices])
        require(paired(args.binary, path, EMPTY, [original[i] for i in indices]) ==
                ([forms[i] for i in indices], [reports[i] for i in indices]), "empty-variable drift")
    print(f"PG16.15 table parent pairs passed, {sum(kinds.values())} "
          f"{'deferred' if args.baseline else 'refuted'}, {len(retained)} prior failures retained, {dict(states)}")


if __name__ == "__main__":
    main()
