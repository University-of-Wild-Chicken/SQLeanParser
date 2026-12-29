#!/usr/bin/env python3
"""Resolve role DDL with existing complete role names and the current superuser bit."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from psycopg import sql

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_owner_actions_cli import apply, observe, snapshot
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import PENDING, ownership_pairs, paired
from check_vendored_postgresql_cli import collect

KINDS = ("foreignState", "ownershipState", "relationAlterState")
# These pairs are settings and credential clauses. SET, RESET and PASSWORD
# also occur in the unrelated identifier positions of the keyword cohort.
EXCLUDED = {40, 249, 250, 251, 493, *range(526, 540)}


def upstream():
    grammar = re.compile(
        r"(?:CREATE (?:ROLE|USER|GROUP) (?:regress_|test_)[a-z_0-9]+"
        r"|DROP (?:ROLE|USER|GROUP) (?:IF EXISTS )?(?:regress_|test_)[a-z_0-9]+"
        r"|ALTER (?:ROLE|USER) (?:regress_|test_)[a-z_0-9]+"
        r"(?: (?:NO)?(?:LOGIN|CREATEDB|CREATEROLE|SUPERUSER|INHERIT|BYPASSRLS|REPLICATION))+"
        r"|(?:GRANT|REVOKE) (?:regress_|test_)[a-z_0-9]+ (?:TO|FROM) (?:regress_|test_)[a-z_0-9]+);",
        re.I)
    rows = sorted((q, refs[0][:2]) for q, refs in collect()[2].items() if grammar.fullmatch(q))
    require(len(rows) == 441 and digest(rows) ==
            "c17668bbe98388963ed61ace0c3fea07f5841ec04fbd2d100cc33c0bad3d1788", "unreviewed role SQL")
    return [(where, q, None) for q, where in rows]


def images(db):
    actor, session, database, high = db.execute("""
        SELECT current_user, session_user, current_database(), rolsuper
        FROM pg_roles WHERE rolname=current_user""").fetchone()
    names, inherited, pinned = db.execute("""
        SELECT array_agg(rolname ORDER BY rolname),
               array_agg(rolname ORDER BY rolname) FILTER (WHERE pg_has_role(oid, 'USAGE')),
               array_agg(rolname ORDER BY rolname) FILTER (WHERE oid < 16384)
        FROM pg_roles""").fetchone()
    foreign = dict(actor=actor, sessionUser=session, roles=names, superuser=high,
                   wrappers=[], servers=[], mappings=[])
    owner = dict(database=database, currentUser=actor, sessionUser=session, roles=names,
                 superuser=high, inherited=inherited, pinned=pinned, clearRoles=[], objects=[], acl=[])
    env = dict(actor=actor, sessionRole=session, roles=names, independentHeaps=[],
               stockScalars=True, closedCollations=[], collations=[])
    links = dict(tables=[], indexes=[], types=[], closedTypes=[], environment=env)
    alter = dict(database=database, schemas=[], usableSchemas=[], searchPath=[], closedNames=[],
                 relations=[], tablespaces=["pg_default"], writableSpaces=[], defaultSpace="pg_default",
                 methods=["heap"], superuser=high, relationships=links)
    return [dict(tables=[], **{k: v}) for k, v in zip(KINDS, (foreign, owner, alter), strict=True)]


def compare(args, db, path, image, rows, label, records):
    before = snapshot(db)
    forms, reports = paired(args.binary, path, image, [q for _, q, _ in rows])
    for (origin, q, expected), form, doc in zip(rows, forms, reports, strict=True):
        require(expected is None or form == expected, (origin, q, form))
        state, after = observe(db, q)
        require((state, after) == observe(db, form), (origin, q, form, state))
        for text in (q, form):
            checked_report(args.binary, path, text, doc)
        changed = after != before if after is not None else None
        records.append((label, next(k for k in KINDS if k in image), origin, q, form, state, changed))
        if args.baseline:
            require(doc == PENDING, ("expected prior deferral", label, origin, q, doc))
            continue
        require(doc.get("externalConditions") and doc["profile"] == PENDING["profile"]
                and doc["assurance"] == "declarative", (origin, q, doc))
        if state == "00000":
            require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                    and doc["outputColumns"] == [] and doc["outputCollations"] == [], (q, doc))
            action = doc["roleAction"]
            require(apply(before, action) == after, ("wrong successor", origin, q, action))
            if action["kind"] == "unchanged":
                require(doc["catalogUnchanged"] and doc["outputCatalog"] == image, (q, doc))
            else:
                require("outputCatalog" not in doc and "catalogUnchanged" not in doc, (q, doc))
        else:
            require(doc["status"] == "invalid" and doc["evidence"] == "none"
                    and doc["diagnostic"]["code"] == "postgresql." + state and doc["refutation"] == "role-action"
                    and all(k not in doc for k in ("roleAction", "outputCatalog", "catalogUnchanged")),
                    (label, origin, q, state, doc))
    require(snapshot(db) == before, ("transaction rollback", label))


def replay(args, db, path):
    generated = [(i, q, form) for i, q, form, _ in ownership_pairs(args.binary, path) if i not in EXCLUDED]
    installed = [row for row in generated if row[0] >= 16913]
    require((len(generated), len(installed)) == (430, 389), "role cohort changed")
    records = []
    # Split each cohort between registrations. Count a source only once
    # at a given stage, regardless of which inventory carries its facts.
    for label, items in [("generated", generated), ("upstream", upstream())]:
        for i, image in enumerate(images(db)):
            compare(args, db, path, image, items[i::3], label, records)
    for start in range(0, len(installed), 24):
        with db.transaction(force_rollback=True):
            group = installed[start:start+24]
            for i, (_, _, form) in enumerate(group, start):
                name = form.removeprefix('ALTER ROLE "').removesuffix('";')
                require(form == f'ALTER ROLE "{name}";', form)
                create = "CREATE ROLE {} SUPERUSER" if i % 2 else "CREATE ROLE {} NOSUPERUSER"
                db.execute(sql.SQL(create).format(sql.Identifier(name)))
            compare(args, db, path, images(db)[start // 24 % 3], group, "installed", records)
    return records


def controls(args, db, path):
    records = []
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE deputy SUPERUSER")
        db.execute("CREATE ROLE ordinary")
        db.execute("CREATE ROLE peer")
        db.execute("SET LOCAL ROLE deputy")
        cases = ["GRANT peer TO missing", "REVOKE peer FROM missing",
                 "GRANT peer TO ordinary GRANTED BY missing", "GRANT peer,ordinary TO missing",
                 "REVOKE peer,ordinary FROM CURRENT_USER GRANTED BY missing",
                 "ALTER ROLE SESSION_USER", "ALTER ROLE peer LOGIN", "ALTER USER peer CONNECTION LIMIT 7",
                 "CREATE USER peer", "DROP ROLE IF EXISTS unknown"]
        for image in images(db):
            compare(args, db, path, image, [(i, q, None) for i, q in enumerate(cases)], "deputy", records)
        db.execute("SET LOCAL ROLE ordinary")
        for image in images(db):
            cases = ["ALTER ROLE ordinary", "ALTER USER unknown", "ALTER ROLE CURRENT_ROLE INHERIT"]
            compare(args, db, path, image, [(i, q, None) for i, q in enumerate(cases)], "ordinary", records)
    return len(records), dict(Counter(r[-2] for r in records)), digest(records)


def guards(args, db, path):
    cases = []
    foreign, owner, alter = images(db)
    for image in (foreign, owner, alter):
        cases.extend([dict(image, rawModeVariables=["x"]), dict(image, other=[]),
                      dict(image, roleCatalog={}), dict(image, tables=[{"name": "t", "columns": []}])])
    cases.append({**foreign, **owner})
    missing = deepcopy(foreign)
    missing["foreignState"]["sessionUser"] = "no_user"
    cases.append(missing)
    malformed = deepcopy(foreign)
    malformed["foreignState"]["unexpected"] = True
    cases.append(malformed)
    duplicate = deepcopy(owner)
    duplicate["ownershipState"]["roles"].append("sqlean_test")
    cases.append(duplicate)
    wrong = deepcopy(owner)
    wrong["ownershipState"]["inherited"] = []
    cases.append(wrong)
    for key in ("environment", "types"):
        bad = deepcopy(alter)
        del bad["relationAlterState"]["relationships"][key]
        cases.append(bad)
    for image in cases:
        qs = ["ALTER ROLE absent", "CREATE ROLE missing"]
        forms, reports = paired(args.binary, path, image, qs)
        for q, form, doc in zip(qs, forms, reports, strict=True):
            if "roleCatalog" in image:
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "role.catalog"
                        and all(k not in doc for k in ("roleAction", "outputCatalog", "refutation")), doc)
            else:
                require(doc == PENDING, doc)
            for text in (q, form):
                checked_report(args.binary, path, text, doc)
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE ordinary")
        db.execute("CREATE ROLE peer")
        db.execute("SET LOCAL ROLE ordinary")
        for image in images(db):
            # Either flag is possible for a non-current target. The first
            # two commands actually have different native outcomes.
            qs = ["ALTER ROLE peer", "ALTER ROLE SESSION_USER", "CREATE ROLE fresh",
                  "DROP ROLE absent", "ALTER ROLE CURRENT_USER SET NAMES", "GRANT peer TO ordinary"]
            forms, rows = paired(args.binary, path, image, qs)
            for q, form, doc in zip(qs, forms, rows, strict=True):
                require(doc == PENDING, doc)
                for text in (q, form):
                    checked_report(args.binary, path, text, doc)
            require([observe(db, q)[0] for q in qs[:2]] == ["00000", "42501"], "ordinary controls")
    return 2 * len(cases) + 3 * len(qs)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "identities.json"
        extra = controls(args, db, path)
        require(extra == (39, {"42704": 18, "00000": 15, "42710": 3, "42501": 3},
                          "be79b595253b84f09f17d295bdc98967a621135d0bb4821dee0abd91ad90e2b8"), extra)
        records = replay(args, db, path)
        n = guards(args, db, path)
        counts = Counter(r[-2] for r in records)
        result = (len(records), dict(counts), sum(r[-1] is True for r in records), n, digest(records))
        print("Role catalog identities", result, extra)
        require(result == (1260, {"42704": 686, "00000": 573, "0LP01": 1}, 150, 56,
                           "f485a79b3a523c4a9661ffdfdd9c38253dadc69cca70cd15f5f463091eea309c"), result)


if __name__ == "__main__":
    main()
