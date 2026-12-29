#!/usr/bin/env python3
"""Compare compact ALTER TABLE lookups with PostgreSQL 16.15 in a disposable cluster."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_closed_relation_alter_cli import PAIR_IDS, lookup as other_lookup
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_vendored_postgresql_cli import collect


PREFIX = re.compile(r'alter\s+table\b', re.IGNORECASE)
SKIP = re.compile(r'alter\s+table\s+if\s+exists\b', re.IGNORECASE)
SOURCE = "0f4fbd23682d76b1569d57592d45705900d0233b6b13dcd30d61a77c855b7389"
FORMS = "a47deb40bf1590177770c6cf292bf880be83081718f3041bf2f22f7297142c5f"
EARLIER = "017d8f32d2061e641a99a6bd33ac6f57088304751100e6cbb21cbdcd5f8876ba"
# The 590 statements outside the ALTER lookup gate now include 25
# decisions from check_closed_object_targets_cli.py for RENAME.
PRESERVED = "bf983cc170c0c221396d1a920e24b13c7db0055475d01d03bbdf7268c62f169a"
# The closed schema-move check now decides 11 of these 590. Pin the
# complete reports for those moves at each checkpoint, and for all
# untouched rows, including the 579 other preservation cases.
AFTER_MOVES = "a96c12fcd789c9e1bc576dbc568ebf3c656029b86fb640881cf506b212ad983d"
OTHER_ROWS = "6c6451c3186253cbcd9bc382a781aecb8c690a1ce6f912303377c2259edb46ae"
OPEN_MOVES = "54abac084694f37193876d7f128b4e72a36164b6bcb6678864d8e7cbfcb4c16d"
CLOSED_MOVES = "18abc2a1c6531adc31c3badcd6aa6fe99d3c36d6e4ca26fa253d082b4c6fd5d4"
MOVES = {
    74: "42P01", 75: "42P01", 76: "42P01", 511: "3F000", 512: "3F000", 513: "3F000",
    531: "00000", 548: "42P01", 549: "42P01", 800: "42P01", 802: "3F000",
}
BEFORE = "f1b1cd9852c55aeb2241c080b400cf4aa1d6a4d63a9458e8744f311bd2d1c617"
REVIEWED = "1ff68e1775c3b0185f5f0e92b3fabf74341a677310102cc29b56c17dc7f75452"
NATIVE = "232a60bb05fcbfa5a00189fa1cf5336be8c1a98f70d2562e6e4051ccde9ef654"
EMPTY = {"tables": []}


def corpus():
    commit, _, sources, _ = collect()
    commands = [q for q in sources if PREFIX.match(q)]
    # Six statements rejected by the upstream raw parser, before target lookup.
    rows = [q for i, q in enumerate(commands) if i not in {215, 386, 834, 968, 969, 970}]
    require(commit == COMMIT and len(commands) == 1670 and len(rows) == 1664 and digest(rows) == SOURCE,
            "changed ALTER TABLE corpus")
    return rows


def lookup(row, guarded):
    proof = row["staticContract"]
    require(proof["resolution"] == "closed-tables" and proof["stage"] == "catalog-check" and
            proof["conditions"] == row["externalConditions"] and proof["conditions"] and
            proof["obligations"] == [] and proof["actions"] and proof["status"] == row["status"] and
            not {"outputRelationSettings", "outputRelationAlterState", "outputCatalog"} & row.keys(), row)
    if proof["kind"] == "relation-alter-prerequisites":
        require(proof["relationKind"] == "table" and proof["target"][-1] == proof["missingTable"] and
                proof["guarded"] == guarded, row)
    else:
        require(proof["kind"] == "relation-setting-prerequisites" and
                proof["name"] == proof["missingTable"] and proof["ifExists"] == guarded, row)
    if guarded:
        require(row["status"] == "valid" and row["skipped"] and row["catalogUnchanged"] and
                code(row) is None and "refutation" not in row, row)
    else:
        require(row["status"] == "invalid" and code(row) == "alter.missing_table" and
                row["refutation"] == "closed-alter-target" and "skipped" not in row, row)


WITNESS = {"tables": [{"name": "witness_1", "columns": [{"name": "witness_1", "type": "int"}]}]}


def absent_tablespace(row):
    from check_maintenance_lookup_cli import previous
    require(row["status"] == "invalid" and code(row) == "postgresql.42704" and
            row["maintenanceLookup"]["kind"] == "tablespace", row)
    return previous(row)


def generated(binary, path, pairs, present, count, skips):
    """Check the same actions after removing the sole candidate table."""
    forms, absent = paired(binary, path, EMPTY, [q for _, q, _ in pairs])
    direct_cases, models = [], []
    for (i, q, printed), base, canonical, row in zip(pairs, present, forms, absent, strict=True):
        require(canonical == printed, i)
        before = base["static"]
        if (before["status"] == "unsupported" and q.startswith("ALTER TABLE ")
                and not q.startswith("ALTER TABLE ALL IN TABLESPACE ")):
            guarded = bool(SKIP.match(q))
            require(guarded == (i in skips), (i, q))
            lookup(row, guarded)
            require(row["staticContract"]["missingTable"] == "witness_1" and
                    row["staticContract"]["actions"] == before["staticContract"]["actions"], (i, q))
            direct_cases.append((i, q, canonical))
            models.append(row)
        elif i in PAIR_IDS:
            require(before["status"] == "unsupported" and before["diagnostic"]["code"] == "relation_settings.catalog", (i, before))
            other_lookup(row, i not in {235, 708}, "witness_1")
            require(row["staticContract"]["actions"] == before["staticContract"]["actions"], (i, q))
        elif " ALL IN TABLESPACE " in q:
            require(absent_tablespace(row) == before, (i, q, row, before))
        else:
            require(row == before, (i, q, row, before))
    require(len(models) == count and sum(bool(m.get("skipped")) for m in models) == len(skips), count)
    direct(binary, path, direct_cases, models)
    with_vars = typed(binary, path, [q for _, q, _ in pairs], dict(EMPTY, rawModeVariables=[]))
    require([item["static"] for item in with_vars] == absent, "explicit variable list changed lookup")


def observe(db, sql):
    import psycopg
    require(db.autocommit and PREFIX.match(sql) and ";" not in sql.removesuffix(";"), sql)
    try:
        db.execute(sql, prepare=False)
    except psycopg.Error as e:
        return e.sqlstate
    return "00000"


def check_moves(args, path, db, queries, forms, source):
    from check_schema_relation_targets_cli import ALTER, decision

    moves = [(i, source[i]["static"]) for i in MOVES]
    stable = [(i, item["static"]) for i, item in enumerate(source) if i not in MOVES]
    require(len(stable) == 1653 and digest(stable) == OTHER_ROWS, "changed non-move ALTER reports")
    require(digest(moves) == (OPEN_MOVES if args.before_moves else CLOSED_MOVES),
            "changed schema-move reports")
    for i, row in moves:
        q, f, state = queries[i], forms[i], MOVES[i]
        guarded = bool(SKIP.match(q))
        require(guarded == (state == "00000") and row["staticContract"]["operation"] == "setSchema", q)
        if args.before_moves:
            require(row["status"] == "unsupported" and code(row) == "alter_object.state", (q, row))
        else:
            decision(row, None if guarded else ALTER)
        for sql in (q, f):
            with db.transaction(force_rollback=True):
                require(observe(db, sql) == state, (i, sql, state))
    direct(args.binary, path, [(i, queries[i], forms[i]) for i in MOVES], [row for _, row in moves])


def check_corpus(args, path, db):
    queries = corpus()
    source = typed(args.binary, path, queries, EMPTY)
    forms = [item["canonical"] for item in source]
    require(digest(list(zip(queries, forms, strict=True))) == FORMS, "ALTER rendering changed")
    printed = typed(args.binary, path, forms, EMPTY)
    edits, unchanged, previous, models = [], [], [], []
    for i, (a, b) in enumerate(zip(source, printed, strict=True)):
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] and
                a["static"] == b["static"], ("reparse", i))
        row = a["static"]
        if i in {203, 205, 206, 344, 345} and not (args.baseline or args.before_moves):
            from check_system_protection_cli import confirm
            row = confirm(row)
            source[i] = dict(a, static=row)
        if i == 1557 and not (args.baseline or args.before_moves):
            row = absent_tablespace(row)
            source[i] = dict(a, static=row)
        if i == 208 and not (args.baseline or args.before_moves):
            from check_move_transitions_cli import protected
            row = protected(queries[i], row)
            source[i] = dict(a, static=row)
        # The two stock targets, two self-references, impossible compression
        # and tablespace-wide move retain their original judgments.
        if (i in {203, 206, 323, 627, 723, 1557} or
                not ({"relationSettings", "relationAlteration"} & a["ast"].keys())):
            unchanged.append((i, row["status"], code(row)))
            continue
        edits.append((i, queries[i], forms[i]))
        models.append(row)
        old = "relation_settings.catalog" if "relationSettings" in a["ast"] else "relation_alter.catalog"
        previous.append((i, old))
        if args.baseline:
            require(row["status"] == "unsupported" and code(row) == old, (i, row))
        else:
            lookup(row, bool(SKIP.match(queries[i])))
    expected = EARLIER if args.baseline else PRESERVED if args.before_moves else AFTER_MOVES
    require(len(unchanged) == 590 and digest(unchanged) == expected, "changed prior ALTER decision")
    if not args.baseline:
        require(MOVES.keys() <= {i for i, _, _ in unchanged}, "schema moves overlap the lookup cohort")
        check_moves(args, path, db, queries, forms, source)
    require(len(edits) == 1074 and digest(edits) == REVIEWED and digest(previous) == BEFORE,
            "unreviewed ALTER comparison")
    # The reviewed commands have no target. Top-level execution also covers
    # DETACH PARTITION CONCURRENTLY, which cannot run in a transaction block.
    observations = []
    for i, q, form in edits:
        state = observe(db, q)
        require(state == observe(db, form) and bool(SKIP.match(q)) == (state == "00000"), (i, q, state))
        observations.append(state)
    require(digest(observations) == NATIVE and Counter(observations) ==
            {"42P01": 1000, "3F000": 69, "00000": 5}, Counter(observations))
    if not args.baseline:
        direct(args.binary, path, edits, models)
    return Counter(observations)


def controls(binary, path, db):
    from check_stock_relation_analysis_cli import stock_controls

    concurrent = "ALTER TABLE IF EXISTS t DETACH PARTITION p CONCURRENTLY"
    (form,), (row,) = paired(binary, path, EMPTY, [concurrent])
    lookup(row, True)
    require(any("top level in autocommit mode" in c for c in row["externalConditions"]), row)
    for text in (concurrent, form):
        require(observe(db, text) == "00000", text)
        with db.transaction(force_rollback=True):
            require(observe(db, text) == "25001", text)

    table = dict(name="t", schema="public", exposeUnqualified=True, columns=[dict(name="a", type="int")])
    statements = ["ALTER TABLE t ENABLE ROW LEVEL SECURITY", "ALTER TABLE t SET (fillfactor=80)",
                  "ALTER TABLE IF EXISTS t ENABLE ROW LEVEL SECURITY",
                  "ALTER TABLE IF EXISTS t SET (fillfactor=80)"]
    forms, rows = paired(binary, path, EMPTY, statements)
    direct(binary, path, [(i, q, f) for i, (q, f) in enumerate(zip(statements, forms, strict=True))], rows)
    for q, f, row in zip(statements, forms, rows, strict=True):
        guarded = bool(SKIP.match(q))
        lookup(row, guarded)
        require(observe(db, q) == observe(db, f) == ("00000" if guarded else "42P01"), q)

    # Once t exists, even IF EXISTS edits it. A compact table descriptor
    # cannot establish permissions or supply storage and security flags.
    forms, rows = paired(binary, path, {"tables": [table]}, statements)
    for q, f, row in zip(statements, forms, rows, strict=True):
        require(row["status"] == "unsupported" and "skipped" not in row and
                row["staticContract"]["obligations"], (q, row))
        for text in (q, f):
            with db.transaction(force_rollback=True):
                db.execute("CREATE TABLE t(a int)")
                db.execute(text)
                observed = db.execute("SELECT relrowsecurity, reloptions FROM pg_class "
                                      "WHERE oid='t'::regclass").fetchone()
                require(observed == ((True, None) if "SECURITY" in q else (False, ["fillfactor=80"])),
                        (text, observed))
    # A present schema without USAGE may prevent an IF EXISTS skip.
    for q in ("ALTER TABLE private.t SET (fillfactor=80)",
              "ALTER TABLE ONLY private.t ENABLE ROW LEVEL SECURITY"):
        guarded = q.replace("TABLE ", "TABLE IF EXISTS ", 1)
        printed, (negative, pending) = paired(binary, path, EMPTY, [q, guarded])
        lookup(negative, False)
        pending, = stock_controls(binary, db, [guarded], [pending], [("missing-schema", "00000")])
        require(pending["status"] == "unsupported", guarded)
        db.execute("CREATE SCHEMA private")
        db.execute("CREATE ROLE limited")
        db.execute("SET ROLE limited")
        try:
            for text in [q, guarded, *printed]:
                require(observe(db, text) == "42501", text)
        finally:
            db.execute("RESET ROLE")
            db.execute("DROP ROLE limited")
            db.execute("DROP SCHEMA private")

    for descriptor in ({"tables": [dict(table, exposeUnqualified=False)]},
                       {"tables": [dict(table, name="other", primaryKey=["a"])]},
                       {"tables": [dict(table, name="other", primaryKey=["a"], namedKeys={"t": ["a"]})]},
                       dict(EMPTY, unregistered=True)):
        _, rows = paired(binary, path, descriptor, statements)
        require(all(r["status"] == "unsupported" and "skipped" not in r for r in rows), descriptor)
    outside = ["ALTER TABLE pg_class ENABLE ROW LEVEL SECURITY", "ALTER TABLE pg_temp.t SET (fillfactor=80)",
               "ALTER TABLE pg_catalog.pg_class ENABLE ROW LEVEL SECURITY",
               "ALTER VIEW pg_class RESET (security_barrier)", "ALTER INDEX pg_type_oid_index SET (fillfactor=80)"]
    _, rows = paired(binary, path, EMPTY, outside)
    rows = stock_controls(binary, db, outside, rows, [
        ("protected-heap", "42501"), ("missing-schema", "3F000"), ("protected-heap", "42501"),
        ("protected-heap", "42501"), ("protected-index", "42501")])
    require(all(r["status"] == "unsupported" for r in rows), outside)
    for q in ("ALTER TABLE t ALTER COLUMN 0 SET STATISTICS 3",
              "ALTER TABLE IF EXISTS t ALTER COLUMN 0 SET STATISTICS 3"):
        (f,), (row,) = paired(binary, path, EMPTY, [q])
        require(code(row) == "postgresql.22023" and observe(db, q) == observe(db, f) == "22023", (q, row))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    versions = p.add_mutually_exclusive_group()
    versions.add_argument("--baseline", action="store_true", help="before the 1,074 closed ALTER lookups")
    versions.add_argument("--before-moves", action="store_true", help="before the 11 SET SCHEMA decisions")
    p.add_argument("--local-bin", type=Path, required=True)
    args = p.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        results = check_corpus(args, path, db)
        if not args.baseline:
            controls(args.binary, path, db)
    print("PostgreSQL 16.15 ALTER TABLE, 1664 pinned inputs, 1074 paired lookups", dict(results))
    if not args.baseline:
        print("11 paired SET SCHEMA moves", "prior" if args.before_moves else "current", dict(Counter(MOVES.values())))


if __name__ == "__main__":
    main()
