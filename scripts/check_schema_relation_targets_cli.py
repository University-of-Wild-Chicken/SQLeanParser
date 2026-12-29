#!/usr/bin/env python3
"""Check schema creation, relation moves and foreign table dependencies on PG16.15."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg
from psycopg.sql import Identifier, SQL

from check_alter_object_production_pairs_cli import IDS as ALTER_IDS
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_foreign_table_pairs_cli import IDS as FOREIGN_IDS
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_production_pairs_cli import probes
from check_schema_prerequisites_cli import IDS as SCHEMA_IDS
import check_schema_creation_effects_cli as effects
from check_vendored_postgresql_cli import collect

EMPTY = {"tables": []}
ALTER = "alter_object.missing_relation"
PARENT = "foreign_table.missing_parent"
FORBIDDEN = "foreign_table.definition"
HEADER = "schema.identity"
CHILD = "schema.child_namespace"
TARGET = "schema.child_target"
COHORT = re.compile(
    r"^\s*(?:CREATE\s+(?:FOREIGN\s+TABLE|SCHEMA)\b|"
    r"ALTER\s+(?:TABLE|FOREIGN\s+TABLE|VIEW|MATERIALIZED\s+VIEW|SEQUENCE|TRIGGER|INDEX)\b"
    r".*?\b(?:SET\s+SCHEMA|DEPENDS\s+ON\s+EXTENSION)\b)", re.I | re.S)
# Other existing decisions in the sorted source cohort. All remaining
# 301 cases have one of the three open contracts in the prior parser.
OTHER = {20, 21, 22, 36, 58, 83, 84, 85, 89, 126, 159, 161, 163, 213, 215}
UPSTREAM = {
    None: (0, 8),
    ALTER: (*range(1, 8), 9, 10, *range(12, 19), 267, 268, 269),
    PARENT: (*range(21, 32), 35, 37, 43, 44, 45, 46, 57, 58, 64, 67, 70, 74, 75, 77, 84, 118, 119,
             270, 271, 272, 284),
    FORBIDDEN: (49, 50, 51),
    TARGET: (128, 132, 254),
    CHILD: (134, 135, 137, 138, 139, 214, 215, 217, 218, 219),
    HEADER: (148, 149, 199, 200, 202),
}
GENERATED = {
    None: (185, 192, 194, 196, 198, 4329, 4342),
    ALTER: (171, 172, 173, 184, 191, 193, 195, 197, 4309, 4311, 4313, 4328, 4341),
    PARENT: (296, 297, 2266, 2270, 2274, 2278, 2281, 2283, 2284, 2285),
    FORBIDDEN: (2269,),
}
# Digests of original spellings, canonical spellings, full prior reports,
# retained reports and the relation paths in changed reports.
PINS = [
    ("1b2fbdfd87699320912e3b73e91ddcc51f3fe16bbb2b9b6888f782ffbf1e3271",
     "42d2cdcab532b017b322f2d1a16f75e41c09d9e723cea24e4511b4e5f26bba7f",
     "03c5fb05aed45131382858f82c195d77310a48d03d17fa72b26de9f13ae2d742",
     "2e2196491ff7b3e1172fb25d4fc110a883f20f6327cd3bbd78a2396d4809085a",
     "64d3a51e68b8a68dfba292963f5b3a86e166845bf636166e1afb40a2bd3133d4"),
    ("9bce90c99b8d1721fa23f7c3f793840abe19b743021553e67e6e9eaea4013070",
     "85bada0b651a35d87661b23825f7d82f640ae304de052063d06d7defed6311f0",
     "a8d75a2551bc94a63c7f4bc50f2cdf3b0a34ec8d59a404e20b9f3b50b59c3153",
     "21c7ea9ff615e0d27757bbe2e617b34293d54f2de3e9b828919de7591ceecda8",
     "158739828b0d111d7700709a4803f0335f7731f032d73552a48272fd4cdee928"),
]
OUTCOMES = ["77f1f251089f6b67583c48e96528b7c6f189f53c6c48cef87e5627d5ca7e879b",
            "ba2aff66f07c6224dd439d74a1094e772ba35c764bfb9a1b59887edb3c3a4103"]


def corpus():
    commit, _, queries, _ = collect()
    candidates = sorted(q for q in queries if COHORT.match(q))
    require(commit == COMMIT and len(candidates) == 316 and digest(candidates) ==
            "919dde74500b5bbb7a11fad9ecb4805e0943f95ba575136da06f1575f88c4462", "unreviewed source cohort")
    return [q for i, q in enumerate(candidates) if i not in OTHER]


def changed():
    texts = corpus()
    rows = {texts[i]: ("invalid" if why else "valid", why) for why, ids in UPSTREAM.items() for i in ids}
    require(len(rows) == 74, "duplicate upstream decision")
    return rows


def decision(r, why):
    p = r["staticContract"]
    require(p["conditions"] == r["externalConditions"] and p["conditions"] and p["obligations"] == []
            and r["status"] == p["status"] and code(r) == p["obstruction"] == why, r)
    path = p.get("missingRelation")
    if why is None:
        require(r["status"] == "valid" and r["skipped"] and r["catalogUnchanged"] and
                r["outputColumns"] == r["outputCollations"] == [] and "outputAlterObjectState" not in r and
                p["skipIfAbsent"] and p["ifExists"] and p["operation"] == "setSchema" and path == [p["name"]], r)
    else:
        require(r["status"] == "invalid" and r["evidence"] == "none"
                and not any(k.startswith("output") for k in r), r)
        if why == ALTER:
            require(r["refutation"] == "closed-alter-relation" and not p["skipIfAbsent"] and
                    path[-1] == p.get("relation", p["name"]), r)
        elif why in (PARENT, FORBIDDEN):
            require(r["refutation"] == "foreign-declaration" and p["action"] == "create" and
                    (path in p["parents"] if why == PARENT else path is None), r)
        else:
            require(r["refutation"] == "schema-creation" and p["resolution"] == "schema-refutation" and
                    p["kind"] == "schema-prerequisites" and path is None, r)
    if path:
        require(p["resolution"] == "closed-relations", r)
    return path


def replay(args, path, generated):
    if generated:
        all_probes = probes() + probes(True)
        ids = ALTER_IDS + FOREIGN_IDS + SCHEMA_IDS
        texts = [all_probes[i]["sql"] for i in ids]
    else:
        texts = corpus()
        ids = list(range(len(texts)))
    pin = PINS[generated]
    require(digest(texts) == pin[0], "unreviewed source spellings")
    forms, rows = paired(args.binary, path, EMPTY, texts)
    require(digest(forms) == pin[1] and (not args.baseline or digest(rows) == pin[2]), "prior or canonical drift")
    require(paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), texts) == (forms, rows),
            "empty raw variables changed the compact lookup")
    if not args.baseline:
        from check_schema_materialization_cli import restore_subset
        rows = restore_subset(zip(ids, texts, strict=True), rows, generated, 12 if generated else 28)
    selected = {i: k for k, group in (GENERATED if generated else UPSTREAM).items() for i in group}
    # The later symbolic-header pass replaced 112 + 16 reports in the
    # original retained set. Preserve the old baseline digest and pin
    # the untouched reports separately in the current parser.
    conditional = set() if args.baseline else (effects.GENERATED if generated else effects.changed())
    import check_foreign_table_creation_cli as creation
    import check_foreign_server_lookup_cli as lookup
    import check_move_transitions_cli as moves
    table_plans = {} if args.baseline or generated else creation.changed()
    probes_with_plans = set() if args.baseline or not generated else creation.GENERATED
    lookups = set() if args.baseline else (lookup.GENERATED if generated else lookup.changed())
    restored = 0
    retained, pairs, paths, answers = [], [], [], []
    headers = []
    for i, q, form, row in zip(ids, texts, forms, rows, strict=True):
        if i not in selected:
            if (i if generated else q) in conditional:
                headers.append((i, row))
                continue
            # Verify each new result before comparing the historical report.
            if generated and not args.baseline and i in moves.GENERATED:
                row = moves.generated(i, row)
            if not generated and not args.baseline and i == 11:
                row = moves.protected(q, row)
            if (i if generated else q) in lookups:
                row = lookup.restore(row, q.startswith("IMPORT"))
            if i in probes_with_plans or q in table_plans:
                expected = table_plans.get(q, ("valid", None))
                require((row["status"], code(row)) == expected, (i, q, row))
                if expected[0] == "valid":
                    effect = creation.inspect(row)
                    if generated:
                        require(effect == creation.generated_effect(i), (i, effect))
                else:
                    require(row["refutation"] == "foreign-option-key", row)
                row = creation.previous(row)
                restored += 1
            retained.append((i, row))
            continue
        if args.baseline:
            require(row["status"] == "unsupported" and code(row) in
                    {"foreign_table.catalog", "alter_object.state", "schema.environment"}, (i, row))
        else:
            paths.append((i, decision(row, selected[i])))
        pairs.append((i, q, form))
        answers.append(row)
    require(restored == len(table_plans) + len(probes_with_plans), ("foreign table coverage", restored))
    preserved = pin[3] if args.baseline else (
        "d2118929b75d39e693f6feac296ee5c13e85c8e89c089a8175ed869a7c5f7711" if generated else
        "b981467d8c5b2750086f89ee45bf80848495887f3d8097bca1501b2025ba8176")
    require(len(pairs) == (31 if generated else 74) and digest(retained) == preserved, "unexpected decision change")
    require(len(headers) == len(conditional) and digest(headers) == (
        digest([]) if args.baseline else (
            "a67bba9f32f3a98c37579dde932b982254b89c5f4df1075a37311ff51fd38f66" if generated else
            "f44c4e63650be411c6c07524656f902625a6850558bb20215038f238104d5c09")), "conditional schema drift")
    require(args.baseline or digest(paths) == pin[4], ("unexpected lookup paths", paths))
    direct(args.binary, path, pairs, answers)
    return [(generated, i, q, f, selected[i]) for i, q, f in pairs]


def relation_addresses(db):
    return db.execute("SELECT oid, relnamespace, relname, relkind, relowner FROM pg_class ORDER BY oid").fetchall()


def observe(db, text):
    require(re.fullmatch(r"(?:CREATE\s+(?:FOREIGN\s+TABLE|SCHEMA)|ALTER\s+"
                         r"(?:TABLE|FOREIGN\s+TABLE|VIEW|MATERIALIZED\s+VIEW|SEQUENCE|TRIGGER|INDEX))"
                         r"\s+[^;]+;?", text, re.I | re.S), "unreviewed command class")
    with db.transaction(force_rollback=True):
        # Successful ALTERs in this cohort and all guarded foreign table
        # successes in the controls must preserve the relation inventory.
        guarded = re.match(r"ALTER\s|CREATE\s+FOREIGN\s+TABLE\s+IF\s+NOT\s+EXISTS\s", text, re.I)
        before = relation_addresses(db) if guarded else None
        try:
            db.execute(text, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate
        if guarded:
            require(relation_addresses(db) == before, ("unexpected relation edit", text))
        return "00000"


def native(db, pairs):
    for populated, pin in enumerate(OUTCOMES):
        if populated:
            db.execute("CREATE ROLE regress_create_schema_role")
            db.execute("CREATE SCHEMA schema_not_existing")
            db.execute("CREATE TABLE schema_not_existing.tab(id int)")
            db.execute("CREATE FOREIGN DATA WRAPPER bare NO HANDLER NO VALIDATOR")
            for n in ("loopback", "loopback2", "s0", "witness_1"):
                db.execute(SQL("CREATE SERVER {} FOREIGN DATA WRAPPER bare").format(Identifier(n)))
        results = []
        for gen, i, source, form, why in pairs:
            actual = observe(db, source)
            require(actual == observe(db, form) and (actual == "00000") == (why is None), (gen, i, actual))
            results.append((gen, i, actual))
        require(digest(results) == pin, ("PostgreSQL lookup order", results))
        for g in (False, True):
            print("populated" if populated else "empty", "generated" if g else "upstream",
                  dict(Counter(c for gen, _, c in results if gen == g)))


# Each successful spelling is rolled back. Schema and ALTER controls
# retain the same statement while the inventory or owner changes.
SCHEMAS = [
    ("CREATE SCHEMA IF NOT EXISTS pg_catalog", HEADER, "42939"),
    ("CREATE SCHEMA IF NOT EXISTS public AUTHORIZATION PUBLIC", HEADER, "42704"),
    ("CREATE SCHEMA AUTHORIZATION pg_signal_backend", HEADER, "42939"),
    ("CREATE SCHEMA s CREATE TABLE other.t(i int)", CHILD, "42P15"),
    ("CREATE SCHEMA s CREATE INDEX ON s.tab(id)", TARGET, "42P01"),
    ("CREATE SCHEMA AUTHORIZATION CURRENT_USER CREATE INDEX ON sqlean_test.tab(id)", TARGET, "42P01"),
    ("CREATE SCHEMA s CREATE TEMP VIEW v AS SELECT 1", TARGET, "42P16"),
    ('CREATE SCHEMA "PG_name"', "schema.environment", "00000"),
    ('CREATE SCHEMA s AUTHORIZATION "Public"', "schema.environment", "00000"),
    ("CREATE SCHEMA s CREATE TABLE t(id int) CREATE INDEX ON t(id)", "schema.environment", "00000"),
    ("CREATE SCHEMA AUTHORIZATION CURRENT_ROLE CREATE VIEW sqlean_test.v AS SELECT 1", "schema.environment", "00000"),
]
FOREIGN = [
    "CREATE FOREIGN TABLE f () INHERITS (present, public.gone) SERVER s0",
    "CREATE FOREIGN TABLE IF NOT EXISTS f () INHERITS (gone) SERVER s0",
    "CREATE FOREIGN TABLE IF NOT EXISTS f PARTITION OF gone DEFAULT SERVER s0",
    "CREATE FOREIGN TABLE IF NOT EXISTS f (LIKE gone) SERVER s0",
]
MOVES = [
    "ALTER TABLE IF EXISTS f SET SCHEMA absent",
    "ALTER TABLE f SET SCHEMA absent",
    "ALTER TRIGGER tr ON f DEPENDS ON EXTENSION plpgsql",
]


CHILD_TABLE = "CREATE FOREIGN TABLE child () INHERITS (present, public.gone) SERVER s0"
CONTROL_PIN = "abf2261b9bc14301d99476eab8a3cd69c34976e16b8011fa301a4ccb54c03111"


def controls(args, path, db):
    statements = [q for q, _, _ in SCHEMAS] + FOREIGN + MOVES + [CHILD_TABLE]
    renderings, _ = paired(args.binary, path, EMPTY, statements)
    reviewed = dict(zip(statements, renderings, strict=True))
    require(digest(list(reviewed.items())) == CONTROL_PIN, "unreviewed control spellings")

    def table(n):
        return dict(name=n, schema="public", exposeUnqualified=True, columns=[dict(name="i", type="int")])

    def test(env, cases):
        queries = [q for q, _, _ in cases]
        forms, rows = paired(args.binary, path, env, queries)
        require(forms == [reviewed[q] for q in queries], "catalog-dependent rendering")
        direct(args.binary, path, list(zip(range(len(queries)), queries, forms, strict=True)), rows)
        for (q, why, state), form, row in zip(cases, forms, rows, strict=True):
            if not args.baseline and q == 'CREATE SCHEMA "PG_name"':
                effects.effect(row, "PG_name", "IMPLICIT_CURRENT_USER", False)
            elif not args.baseline and q == 'CREATE SCHEMA s AUTHORIZATION "Public"':
                effects.effect(row, "s", {"name": "Public"}, False)
            elif not args.baseline and why == "schema.environment" and env == EMPTY:
                from check_schema_materialization_cli import check_decision
                check_decision(row, state)
            elif args.baseline or why in ("schema.environment", "foreign_table.catalog", "alter_object.state"):
                require(row["status"] == "unsupported" and code(row) == ("schema.environment" if "CREATE SCHEMA" in q
                        else "foreign_table.catalog" if "CREATE FOREIGN" in q else "alter_object.state"), (q, row))
            else:
                decision(row, why)
            actual = observe(db, q)
            require(actual == observe(db, form) == state, (q, state, actual))

    db.execute('CREATE ROLE "Public"')
    test(EMPTY, SCHEMAS)
    db.execute("CREATE TABLE present(i int)")
    env = {"tables": [table("present")]}
    test(env, [(q, PARENT, "42P01") for q in FOREIGN[:3]] + [(FOREIGN[3], FORBIDDEN, "0A000")])
    test(env, [(MOVES[0], None, "00000"), (MOVES[1], ALTER, "42P01"), (MOVES[2], ALTER, "42P01")])
    db.execute("CREATE TABLE f(i int)")
    env["tables"].append(table("f"))
    test(env, [(q, "foreign_table.catalog", "00000") for q in FOREIGN[1:]])
    test(env, [(q, "alter_object.state", "3F000") for q in MOVES[:2]])
    db.execute("CREATE TABLE gone(i int)")
    env["tables"].append(table("gone"))
    test(env, [(CHILD_TABLE, "foreign_table.catalog", "00000")])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as root:
        path = Path(root) / "schema.json"
        pairs = replay(args, path, False) + replay(args, path, True)
        with local_cluster(args.local_bin) as db:
            native(db, pairs)
            controls(args, path, db)
    print("PostgreSQL 16.15 schema and relation checks", "prior" if args.baseline else "current",
          "74 upstream decisions, 31 generated decisions, 24 controls and",
          "294 unchanged reports" if args.baseline else "166 historical reports plus 128 conditional schema headers")


if __name__ == "__main__":
    main()
