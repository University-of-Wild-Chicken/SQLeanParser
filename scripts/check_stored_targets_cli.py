#!/usr/bin/env python3
"""Check table prerequisites for PostgreSQL 16.15 index and statistics declarations."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_vendored_postgresql_cli import collect


# Source order in the pinned 286 files. The six excluded strings are rejected
# by the raw grammar. Preserve the fifteen existing rejections and the
# earlier catalog request. The separate protection replay runs the
# pg_description control under rollback.
SOURCE = "fa6663a7f3fc81fc20c5f2163d5d1c1d6db51129e804422bfe16d533b0080368"
# The baseline printer lowered comma-separated FROM lists to CROSS JOINs.
# The current printer preserves the lists in CREATE STATISTICS at 657 and 658.
BASELINE_RENDERED = "47ab92214b80e44dc586ee4903a71279d0fbf7725e29380b7a9d86310eb2fd6e"
RENDERED = "f0c68244d42495b9deac06bc7cf64d5fc2fc784d9f12554986b7ee6ffd943c27"
PRIOR = "e3ddd8dc87b1fa2adbb7a629781a32ab58bff7db73b6275d201c1ea7b66db048"
NATIVE = "75950c2cc5e11b41f4dfe54d7208d571ebc01914c1af2833d91632316641c1c2"
PREFIX = re.compile(r"create\s+(unique\s+)?(index|statistics)\b", re.IGNORECASE)
PRESERVED = {98: "index_environment", **dict.fromkeys(range(625, 629), "stored.storage_option"),
             **dict.fromkeys((651, 652, 656), "stored.dimensions"),
             **dict.fromkeys(range(657, 665), "postgresql.0A000")}
TABLES = {"tables": []}


def corpus():
    commit, _, rows, _ = collect()
    selected = [q for q in rows if PREFIX.match(q)]
    sources = [q for i, q in enumerate(selected) if i not in {211, 650, 651, 652, 670, 671}]
    require(commit == COMMIT and len(selected) == 813 and len(sources) == 807 and
            digest(sources) == SOURCE, "changed PostgreSQL index and statistics corpus")
    return sources


def changed():
    return [q for i, q in enumerate(corpus()) if i not in PRESERVED]


def missing(row, kind="table", column=None):
    proof = row["staticContract"]
    expected = "stored.missing_" + kind
    require(row["status"] == proof["status"] == "invalid" and code(row) == proof["obstruction"] == expected
            and row["refutation"] == "closed-table-binding" and proof["resolution"] == "closed-tables"
            and proof["table"] and proof["missingColumn"] == column and proof["obligations"] == []
            and row["externalConditions"] == proof["conditions"] and row["externalConditions"]
            and not {"outputCatalog", "requestedIndex", "indexCreated", "indexAdmission"} & row.keys(), row)


def observe(db, text):
    require(db.autocommit and PREFIX.match(text) and ";" not in text.removesuffix(";"), text)
    try:
        db.execute(text, prepare=False)
    except psycopg.Error as error:
        return error.sqlstate
    return "00000"


def check_corpus(args, path, db):
    sql = corpus()
    rendered, rows = paired(args.binary, path, TABLES, sql)
    pairs = list(zip(sql, rendered, strict=True))
    expected = BASELINE_RENDERED if args.baseline else RENDERED
    require(digest(pairs) == expected, "unreviewed source or canonical DDL")
    if args.baseline:
        require(digest([code(row) for row in rows]) == PRIOR, "prior diagnostics changed")
    active, outcomes = [], []
    for i, ((source, form), row) in enumerate(zip(pairs, rows, strict=True)):
        if i == 98 and not args.baseline:
            from check_system_protection_cli import confirm
            row = confirm(row)
        if i in PRESERVED:
            require(code(row) == PRESERVED[i] and row["status"] == ("unsupported" if i == 98 else "invalid"),
                    (i, row))
            continue
        if args.baseline:
            require(row["status"] == "unsupported", (i, row))
        else:
            missing(row)
        # CONCURRENTLY requires a top-level command. These exact reviewed
        # requests all fail before any index or statistics row is installed.
        first, second = (observe(db, text) for text in (source, form))
        require(first == second and first in {"42P01", "3F000"}, (i, source, first, second))
        active.append((i, source, form))
        outcomes.append(first)
    require(digest(outcomes) == NATIVE and Counter(outcomes) == {"42P01": 762, "3F000": 29},
            ("native relation lookup changed", Counter(outcomes)))
    require(db.execute("SELECT NOT EXISTS (SELECT FROM pg_statistic_ext) AND "
                       "NOT EXISTS (SELECT FROM pg_class WHERE relnamespace='public'::regnamespace)"
                       ).fetchone() == (True,), "changed public catalog")
    if not args.baseline:
        direct(args.binary, path, active, [rows[i] for i, _, _ in active])
    return Counter(outcomes)


def guarded_index(binary, path, db, table, sql, form, row):
    from check_supplied_indexes_cli import COLUMN, COMPACT, INSPECT, simple

    def current():
        entry, expr, pred = db.execute(INSPECT.format(name="'busy'")).fetchone()
        require(not expr and not pred and entry["table"] == "src", entry)
        return entry

    # The compact certificate assumes a fresh relation name. Check that
    # premise in a transaction where public.busy has actually been removed.
    direct(binary, path, [(0, sql, form)], [row])
    before = current()
    require(row["status"] == "valid" and row["profile"] == COMPACT and row["externalConditions"]
            and row["catalogUnchanged"] is False and "outputCatalog" not in row, row)
    for text in (sql, form):
        with db.transaction(force_rollback=True):
            db.execute("DROP INDEX public.busy")
            require(observe(db, text) == "00000", text)
            fresh = current()
            require(fresh != before and row["indexDefinition"] == dict(index=fresh, guarded=True, predicate=None),
                    (fresh, row))
        require(current() == before, "busy was not restored")

    # With the actual occupied name, the valid request for b leaves busy(a) intact.
    schema = dict(tables=[table])
    existing = dict(indexes=[simple(before, schema)], otherRelations=[])
    (printed,), (skip,) = paired(binary, path, dict(schema, indexState=existing), [sql])
    require(printed == form and skip["status"] == "valid" and skip["profile"] == COLUMN
            and skip["indexCreated"] is False and skip["catalogUnchanged"] is True
            and skip["requestedIndex"] == simple(fresh, schema) and "indexDefinition" not in skip
            and skip["outputCatalog"]["indexState"] == existing, skip)
    direct(binary, path, [(0, sql, form)], [skip])
    for text in (sql, form):
        require(observe(db, text) == "00000" and current() == before, text)


def controls(binary, path, db):
    from check_stock_relation_analysis_cli import stock_controls

    outside = ["CREATE INDEX ON pg_class (oid)", "CREATE INDEX ON pg_catalog.pg_class (oid)",
               "CREATE INDEX ON pg_temp.src (a)"]
    _, rows = paired(binary, path, TABLES, outside)
    kept = stock_controls(binary, db, outside, rows, [
        ("system-catalog", "42501"), ("system-catalog", "42501"), ("missing-schema", "3F000")])
    require(all(row["status"] == "unsupported" and "refutation" not in row for row in kept), kept)

    # Here the table really exists. Verify that removing just the inventory
    # of indexes does not suppress errors in the source columns.
    db.execute("CREATE TABLE src (a int, b int)")
    db.execute("CREATE INDEX busy ON src(a)")
    db.execute("CREATE STATISTICS taken ON a,b FROM src")
    columns = [{"name": n, "type": "integer"} for n in ("a", "b")]
    t = dict(name="src", schema="public", columns=columns, exposeUnqualified=True)
    broken = [
        ("CREATE INDEX ON src (a, z)", "key"),
        ("CREATE INDEX IF NOT EXISTS busy ON public.src (z)", "key"),
        ("CREATE INDEX CONCURRENTLY ON src (z)", "key"),
        ("CREATE INDEX ON ONLY src (a) INCLUDE (b, z)", "include"),
        ("CREATE INDEX IF NOT EXISTS busy ON src (b) INCLUDE (z)", "include"),
    ]
    queries = [q for q, _ in broken]
    rendered, records = paired(binary, path, dict(tables=[t]), queries)
    direct(binary, path, [(i, q, r) for i, (q, r) in enumerate(zip(queries, rendered, strict=True))], records)
    for (q, kind), form, row in zip(broken, rendered, records, strict=True):
        missing(row, kind, "z")
        require(observe(db, q) == observe(db, form) == "42703", (q, form))
    # Restore admissible definitions. Duplicate statistics names can skip
    # bare-column validation, unlike the analogous CREATE INDEX command.
    valid = [
        "CREATE INDEX IF NOT EXISTS busy ON src (b)",
        "CREATE INDEX IF NOT EXISTS extra ON src (b) INCLUDE (a)",
        "CREATE INDEX IF NOT EXISTS expr ON src ((a + b)) WHERE a > 0",
        "CREATE STATISTICS IF NOT EXISTS taken ON z,b FROM src",
        "CREATE STATISTICS IF NOT EXISTS fresh ON a,b FROM src",
    ]
    forms, records = paired(binary, path, dict(tables=[t]), valid)
    guarded_index(binary, path, db, t, valid[0], forms[0], records[0])
    for q, form, row in zip(valid[1:], forms[1:], records[1:], strict=True):
        require(row["status"] == "unsupported" and "refutation" not in row, (q, row))
        require(observe(db, q) == observe(db, form) == "00000", q)
    forms2, records = paired(binary, path, dict(TABLES, rawModeVariables=[]), valid)
    require(forms == forms2, "raw mode changed rendering")
    for row in records:
        missing(row)
    guards = [
        ("CREATE INDEX ON src (ctid)", dict(tables=[t])),
        ("CREATE INDEX ON src (a)", dict(tables=[dict(t, exposeUnqualified=False)])),
        ("CREATE INDEX ON src (a)", dict(tables=[dict(t, name="another", primaryKey=["a"])])),
        ("CREATE INDEX ON src (a)", dict(tables=[dict(t, name="another", primaryKey=["a"],
                                                        namedKeys={"src": ["a"]})])),
        ("CREATE INDEX ON src (a)", dict(TABLES, other=True)),
        ("CREATE STATISTICS s ON a,b FROM src", dict(TABLES, other=True)),
        ("CREATE INDEX ON src ((a + b))", dict(TABLES, other=True)),
    ]
    for q, env in guards:
        _, (row,) = paired(binary, path, env, [q])
        require(row["status"] == "unsupported" and "refutation" not in row, (q, env, row))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "tables.json"
        counts = check_corpus(args, path, db)
        if not args.baseline:
            controls(args.binary, path, db)
    print(f"Checked 807 pinned statements, 791 source and rendered table lookups {dict(counts)}")


if __name__ == "__main__":
    main()
