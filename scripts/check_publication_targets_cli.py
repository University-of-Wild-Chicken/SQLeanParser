#!/usr/bin/env python3
"""Compare explicit publication table lookups with local PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg
from psycopg.sql import Identifier, SQL

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct, paired
from check_domain_production_pairs_cli import digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_production_pairs_cli import probes
import check_replication_transitions_cli as transitions
from check_vendored_postgresql_cli import collect

EMPTY = {"tables": []}
MISSING = "replication.missing_relation"
PUBLICATION = re.compile(r"^\s*(CREATE|ALTER)\s+PUBLICATION\s+[^;]+;?", re.I)
# Of the 214 sorted CREATE/ALTER PUBLICATION sources, 36 already have
# independent decisions or use other contracts (e.g. rename or ownership).
OTHER = {2, 3, 18, 19, 20, 21, 22, 25, 40, 41, 83, 84, 85, 89, 105, 123, 127,
         161, 162, 163, 169, 170, 171, 172, 173, 181, 183, 184, 197, 198, 203, 204, 206, 208, 209, 210}
FORMS = "4095bf34b1dba58a10b007d99982227b7a44534780f9427202f725b85334042d"
PRIOR = "7437e391ac0666a1c0b5f1bf87668bdd9f3d9321ce5f8f1df7793c2c511069da"
RETAINED = "e051aa37728112795cd78069533c29c01929644d831dfa0f5a27b61fa34e04b3"
PATHS = "c8c1a29226c0d20aa077d3174f0ff334cdedb261008d440b524052749100374f"
GENERATED = (4542, 4543, 4544)
SCHEMAS = ("sch1", "sch2", "pub_test", "testpub_rf_schema2", "pubme", "pubme2", "addr_nsp",
           "CURRENT_SCHEMA", "alter1", "alter2", "pub_test2", "pub_test1", "testpub_rf_schema1")
STATES = {
    "empty": "a13aed4a2c9c8ec4c67f2115021e2c1541c7787bf9ea9c2c4513357881e53298",
    "existing": "fc8252fa17cc4d988b81d667960e8801925d488a4ca969351c7ef2fbb5e7d200",
    "occupied": "c740058c39c5371a9f26bb34a4c5de03766141df801dbb5dea64c4694ade8127",
    "schemas": "623661b66047999bff2dec555edfd26418bfc5640675b554642bffb1ac5ad715",
}


def corpus():
    commit, _, queries, _ = collect()
    texts = sorted(q for q in queries if re.match(r"^\s*(CREATE|ALTER)\s+PUBLICATION\b", q, re.I))
    require(commit == COMMIT and len(texts) == 214 and
            digest(texts) == "beb949ae91cd14985dcc72f62469a5b722fb4b1c1bbf37454ad8263863dfeb66",
            "unreviewed publication statements")
    return [q for i, q in enumerate(texts) if i not in OTHER]


def targets(texts):
    return {q: ("invalid", MISSING) for q in texts
            if re.search(r"\bTABLE\b", q, re.I) and "pg_publication" not in q}


def changed():
    return targets(corpus())


def missing(row):
    proof = row["staticContract"]
    require(row["status"] == proof["status"] == "invalid" and row["evidence"] == "none"
            and code(row) == proof["obstruction"] == MISSING and proof["kind"] == "replication-prerequisites"
            and row["refutation"] == "closed-publication-table" and proof["resolution"] == "closed-tables"
            and proof["conditions"] == row["externalConditions"] and proof["conditions"]
            and not proof["obligations"] and not any(k.startswith("output") for k in row), row)
    path = proof["missingRelation"]
    require(any(o["kind"] == "table" and o["name"] == path[-1] and o["schema"] ==
                (path[-2] if len(path) > 1 else None) for o in proof["objects"]), row)
    return path


def pending(row):
    proof = row["staticContract"]
    require(row["status"] == "unsupported" and code(row) == "replication.catalog"
            and "replicationState" in proof["obligations"] and proof["obstruction"] is None
            and "missingRelation" not in proof and "refutation" not in row, row)


def observe(db, text, name, mode):
    match = PUBLICATION.fullmatch(text)
    require(match is not None, "only single publication commands are executed")
    with db.transaction(force_rollback=True):
        if mode == "occupied":
            db.execute(SQL("CREATE PUBLICATION {} FOR ALL TABLES").format(Identifier(name)))
        elif mode != "empty" and match[1].lower() == "alter":
            db.execute(SQL("CREATE PUBLICATION {}").format(Identifier(name)))
        try:
            db.execute(text, prepare=True)
        except psycopg.Error as exc:
            return exc.sqlstate
        return "00000"


def replay(args, path, db):
    texts = corpus()
    chosen = targets(texts)
    require(len(texts) == 178 and len(chosen) == 114, "publication cohort changed")
    forms, rows = paired(args.binary, path, EMPTY, texts)
    require(digest(forms) == FORMS and (not args.baseline or digest(rows) == PRIOR), "publication drift")
    require((forms, rows) == paired(args.binary, path, dict(EMPTY, rawModeVariables=[]), texts),
            "empty raw mode variables changed a publication decision")
    pairs = list(zip(range(len(texts)), texts, forms, strict=True))
    retained, paths, tests = [], [], []
    decided = transitions.changed() if not args.baseline else {}
    for (i, text, form), row in zip(pairs, rows, strict=True):
        if text not in chosen:
            if not args.baseline:
                require((row["status"], code(row)) == decided[text], (i, row))
                transitions.check_decision(row, (code(row) or "00000").removeprefix("postgresql."))
                row = transitions.previous(row)
            retained.append((i, row))
            continue
        if args.baseline:
            pending(row)
        else:
            paths.append((i, missing(row)))
        tests.append((i, text, form, row["staticContract"]["name"]))
    require(len(retained) == 64 and digest(retained) == RETAINED, "other publication reports changed")
    require(args.baseline or digest(paths) == PATHS, ("unexpected publication member", paths))
    direct(args.binary, path, pairs, rows)
    for mode, pin in STATES.items():
        if mode == "schemas":
            for name in SCHEMAS:
                db.execute(SQL("CREATE SCHEMA {}").format(Identifier(name)))
        results = []
        for i, source, rendered, name in tests:
            actual = observe(db, source, name, mode)
            require(actual == observe(db, rendered, name, mode) and actual != "00000", (mode, i, actual))
            results.append((i, actual))
        require(digest(results) == pin, ("PostgreSQL publication lookup order", mode, results))
        print("Publication", mode, dict(Counter(c for _, c in results)))


def generated(args, path, db):
    catalog = probes() + probes(True)
    texts = [catalog[i]["sql"] for i in GENERATED]
    forms, rows = paired(args.binary, path, EMPTY, texts)
    require(digest(list(zip(texts, forms, strict=True))) ==
            "02c46bb81f3968291f0b963bf2a6be6572f213511a41b3fc648a9b85f1a8b732"
            and (not args.baseline or digest(rows) == "dac6e2d705c8d7b55244b8a285c00b26b302f5659cfdc01def70be4d4096291d"),
            "publication production drift")
    pairs = list(zip(GENERATED, texts, forms, strict=True))
    direct(args.binary, path, pairs, rows)
    for (_, source, form), row in zip(pairs, rows, strict=True):
        if args.baseline:
            pending(row)
        else:
            require(missing(row) == ["witness_1"], row)
        for text in (source, form):
            require(observe(db, text, "witness_1", "existing") == "42P01", text)


MEMBERS = [
    "CREATE PUBLICATION p FOR TABLE t, u",
    "CREATE PUBLICATION p FOR TABLE ONLY public.u",
    "CREATE PUBLICATION p FOR TABLE u *",
    "CREATE PUBLICATION p FOR TABLE postgres.public.u",
    "CREATE PUBLICATION p FOR TABLE u (i) WHERE (i > 0)",
    "CREATE PUBLICATION p FOR TABLES IN SCHEMA public, TABLE u",
    "ALTER PUBLICATION p ADD TABLE t, u (i)",
    "ALTER PUBLICATION p SET TABLES IN SCHEMA public, TABLE u WHERE (i > 0)",
    "ALTER PUBLICATION p DROP TABLE u",
]


def controls(args, path, db):
    def table(name):
        return dict(name=name, schema="public", exposeUnqualified=True, columns=[dict(name="i", type="int")])

    def check(env, texts, pin=None):
        forms, rows = paired(args.binary, path, env, texts)
        if pin:
            require(digest(list(zip(texts, forms, strict=True))) == pin, "unreviewed publication controls")
        pairs = list(zip(range(len(texts)), texts, forms, strict=True))
        direct(args.binary, path, pairs, rows)
        return pairs, rows

    db.execute("CREATE TABLE t(i int)")
    env = {"tables": [table("t")]}
    for present in (False, True):
        if present:
            db.execute("CREATE TABLE u(i int)")
            env["tables"].append(table("u"))
        pairs, rows = check(env, MEMBERS, "89c16d8b3c3f367ae1e9058e55e8b3ac1e3bc94503c45cbbd5c3b6ed5822d917")
        for (_, text, form), row in zip(pairs, rows, strict=True):
            if present or args.baseline:
                pending(row)
            else:
                names = ["postgres", "public", "u"] if "postgres." in text else (
                    ["public", "u"] if "public.u" in text else ["u"])
                require(missing(row) == names, (text, row))
            expected = ("42704" if "DROP" in text else "00000") if present else "42P01"
            require(observe(db, text, "p", "existing") == observe(db, form, "p", "existing") == expected,
                    (text, expected))

    pairs, rows = check(env, ['CREATE PUBLICATION p FOR TABLE "Odd Schema"."Other"',
                              "ALTER PUBLICATION p SET TABLE otherdb.public.absent"],
                        "9c182773bb58610a0ede5de987e12e7810c9b5492a429e691edaf84f365e0dc0")
    for (_, text, form), row, names, expected in zip(pairs, rows, [["Odd Schema", "Other"],
            ["otherdb", "public", "absent"]], ["3F000", "0A000"], strict=True):
        if args.baseline:
            pending(row)
        else:
            require(missing(row) == names, row)
        require(observe(db, text, "p", "existing") == observe(db, form, "p", "existing") == expected, text)

    _, rows = check(env, ["CREATE PUBLICATION p FOR TABLES IN SCHEMA public, absent",
                          "ALTER PUBLICATION p ADD TABLE pg_temp.absent",
                          "CREATE PUBLICATION p FOR TABLE pg_catalog.pg_publication",
                          "CREATE PUBLICATION p FOR TABLE information_schema.absent"])
    for row in rows:
        pending(row)
    # No positive or negative assumption about visibility, index names,
    # or unrelated metadata in larger snapshots.
    for other in [dict(table("absent"), schema="elsewhere", exposeUnqualified=False),
                  dict(table("t"), primaryKey=["i"]),
                  dict(table("t"), primaryKey=["i"], namedKeys={"absent": ["i"]})]:
        _, (row,) = check({"tables": [other]}, ["ALTER PUBLICATION p SET TABLE absent"])
        pending(row)
    _, (row,) = check(dict(env, extra=True), ["CREATE PUBLICATION p FOR TABLE absent"])
    require(row["status"] == "unsupported" and "staticContract" not in row, row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        path = Path(root) / "schema.json"
        replay(args, path, db)
        generated(args, path, db)
        controls(args, path, db)
        require(db.execute("SELECT NOT EXISTS(TABLE pg_publication) AND NOT EXISTS(TABLE pg_subscription) "
                           "AND NOT EXISTS(TABLE pg_replication_slots)").fetchone() == (True,), "replication leak")
    print("PostgreSQL 16.15 publication targets", "prior" if args.baseline else "current",
          "114 upstream, 64 retained, 3 generated, 28 controls")


if __name__ == "__main__":
    main()
