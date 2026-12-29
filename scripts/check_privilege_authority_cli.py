#!/usr/bin/env python3
"""Compare PostgreSQL 16.15 non-owner authority and restricted grant masks."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import check_address_production_pairs_cli as objects
import check_owner_acl_transitions_cli as acl
import check_partial_privileges_cli as partial
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired


TABLE = [
    "GRANT ALL ON witness_1 TO PUBLIC",
    "GRANT ALL PRIVILEGES ON TABLE witness_1 TO CURRENT_ROLE",
    "GRANT SELECT ON public.witness_1 TO witness_1",
    "GRANT SELECT ON witness_1 TO local_recipient GRANTED BY CURRENT_USER",
    "GRANT UPDATE ON witness_1 TO PUBLIC",
    "GRANT SELECT, UPDATE ON witness_1 TO CURRENT_ROLE, witness_1",
    "GRANT SELECT, SELECT ON witness_1, public.witness_1 TO PUBLIC",
    "GRANT SELECT ON witness_1 TO PUBLIC WITH GRANT OPTION",
    "GRANT ALL ON witness_1 TO witness_1, PUBLIC WITH GRANT OPTION",
    "REVOKE SELECT ON witness_1 FROM CURRENT_ROLE",
    "REVOKE ALL ON witness_1 FROM witness_1 CASCADE",
    "REVOKE GRANT OPTION FOR ALL ON witness_1 FROM witness_1 RESTRICT",
]
SEQUENCE = TABLE + [
    "GRANT SELECT ON SEQUENCE witness_1 TO PUBLIC",
    "GRANT UPDATE, USAGE ON SEQUENCE witness_1 TO witness_1",
    "REVOKE USAGE ON SEQUENCE witness_1 FROM witness_1",
    "GRANT ALL ON SEQUENCE witness_1 TO PUBLIC WITH GRANT OPTION",
]
SUMMARY = [
    "GRANT ALL ON {} TO witness_1",
    "GRANT USAGE ON {} TO PUBLIC WITH GRANT OPTION",
    "REVOKE USAGE ON {} FROM CURRENT_USER",
    "REVOKE GRANT OPTION FOR ALL ON {} FROM witness_1",
]

BASE = "CREATE ROLE witness_1; CREATE ROLE local_recipient;"
MEMBER = "GRANT witness_1 TO local_recipient WITH INHERIT TRUE;"
DELEGATE = "GRANT SELECT ON witness_1 TO witness_1 WITH GRANT OPTION;"
REVIEWED = "a0a2670c9389b88141127768c2ca247958cd241fa0a70bcab6ce10ebb0bc8548"
EXPECTED = {"00000": 501, "42501": 204, "0LP01": 111}
WRITES = {"table-direct-option": 18, "table-inherited-option": 18,
          "sequence-direct-option": 21, "sequence-inherited-option": 21}


def groups():
    for name, create, calls in (
        ("table", "CREATE TABLE witness_1 (n int);", TABLE),
        ("sequence", "CREATE SEQUENCE witness_1;", SEQUENCE),
    ):
        seed = "GRANT SELECT ON witness_1 TO witness_1;"
        for label, setup in [
            ("default", ""),
            ("denied", seed),
            ("read-all", seed + "GRANT pg_read_all_data TO local_recipient"),
            ("write-all", seed + "GRANT pg_write_all_data TO local_recipient"),
            ("public", "GRANT SELECT ON witness_1 TO PUBLIC"),
            ("held", "GRANT UPDATE ON witness_1 TO local_recipient"),
            ("inherited", seed + MEMBER),
            ("direct-option", "GRANT SELECT ON witness_1 TO local_recipient WITH GRANT OPTION"),
            ("inherited-option", DELEGATE + MEMBER),
        ]:
            yield name + "-" + label, BASE + create + setup, calls, True
    for label, create, target in (
        ("schema", "CREATE SCHEMA witness_1;", "SCHEMA witness_1"),
        ("wrapper", "CREATE FOREIGN DATA WRAPPER witness_1;", "FOREIGN DATA WRAPPER witness_1"),
        ("domain", "CREATE DOMAIN witness_1 AS int; REVOKE ALL ON DOMAIN witness_1 FROM PUBLIC;",
         "DOMAIN witness_1"),
    ):
        calls = [q.format(target) for q in SUMMARY]
        yield label + "-denied", BASE + create, calls, False
        if label != "wrapper":
            yield label + "-held", BASE + create + "GRANT USAGE ON " + target + " TO local_recipient", calls, False


def inventory(db):
    data = partial.acl_inventory(db)
    data["roles"] += objects.read(db, objects.ROLES.replace("ACTOR", "current_user") +
                                 " WHERE rolname IN ('pg_read_all_data','pg_write_all_data')")
    return data


def replay(args, db, path, label, calls, columns, counts, changes, records):
    data = inventory(db)
    before = acl.snapshot(db)
    forms, _ = paired(args.binary, path, {"tables": []}, calls)
    observations = [acl.native(db, q) for q in calls]
    require(observations == [acl.native(db, form) for form in forms], label)
    native = [state for state, _ in observations]
    records.append([label, list(zip(calls, forms, native, strict=True))])
    for key, ctx in partial.images(data, direct=True):
        if columns:
            ctx["relationAclColumns"] = db.execute(acl.COLUMNS).fetchone()[0]
        canonical, docs = paired(args.binary, path, ctx, calls)
        require(canonical == forms, (key, label))
        checked = set()
        for q, form, doc, (state, after) in zip(calls, forms, docs, observations, strict=True):
            result = partial.issue(doc)
            counts[state] += 1
            if after and after != before:
                changes[label] += 1
            if args.baseline:
                require(result == "deferred", (label, key, q, result))
                continue
            require(result == state, (label, key, q, result, state, doc.get("diagnostic")))
            if after is None:
                require(doc["refutation"] == "privilege-authority", (label, key, q))
            else:
                seen = partial.normalized(doc["outputObjectOwners"])
                attrs = acl.column_rows(doc["outputRelationAclColumns"]) if columns else before[1]
                require((seen, attrs) == after, (label, key, q, "successor"))
                require(doc.get("catalogUnchanged", False) == (after == before), (label, key, q))
                edits = doc["permittedEdits"]
                issuer = doc["effectiveGrantor"]
                require(all(e["grantor"] == issuer for e in edits), (label, key, q, edits))
                if "option" not in label:
                    require(not edits and after == before, (label, key, q, edits))
                elif edits:
                    expected = "witness_1" if label.endswith("inherited-option") else "local_recipient"
                    require(issuer == expected and {e["privilege"] for e in edits} == {"select"},
                            (label, key, q, edits))
            bucket = (state, after == before)
            if bucket not in checked:
                for text in (q, form):
                    objects.checked_report(args.binary, path, text, doc)
                checked.add(bucket)


def guards(args, db, path):
    base = BASE + "CREATE TABLE witness_1(n integer);"
    cmd = "GRANT ALL ON witness_1 TO witness_1"
    with db.transaction(force_rollback=True):
        db.execute(base + "SET LOCAL ROLE local_recipient")
        inv = inventory(db)
        env = dict(tables=[], objectOwners=inv)
        _, docs = paired(args.binary, path, env, [cmd])
        require(partial.issue(docs[0]) == "deferred", "omitted ACL cannot establish physical NULL")
        env["relationAclColumns"] = db.execute(acl.COLUMNS).fetchone()[0]
        for missing in ["pg_read_all_data", "pg_write_all_data"]:
            partial_roles = deepcopy(env)
            roles = partial_roles["objectOwners"]["roles"]
            roles[:] = [r for r in roles if r["name"] != missing]
            _, docs = paired(args.binary, path, partial_roles, [cmd])
            require(partial.issue(docs[0]) == "deferred", missing)
        damaged = deepcopy(env)
        damaged["relationAclColumns"][0]["defaultAcl"] = False
        _, docs = paired(args.binary, path, damaged, [cmd])
        require(partial.issue(docs[0]) == "deferred", "inconsistent default ACL")
        precedence = {
            "GRANT ALL ON witness_1 TO missing": "42704",
            "GRANT ALL ON witness_1,missing TO missing": "42P01",
            "GRANT CONNECT ON witness_1 TO CURRENT_USER": "0LP01",
            "GRANT ALL ON witness_1 TO PUBLIC GRANTED BY SESSION_USER": "0A000",
        }
        forms, docs = paired(args.binary, path, env, list(precedence))
        for (q, state), form, doc in zip(precedence.items(), forms, docs, strict=True):
            require(partial.issue(doc) == state == acl.native(db, q)[0] == acl.native(db, form)[0],
                    (q, state, doc))
    with db.transaction(force_rollback=True):
        db.execute(base + DELEGATE + MEMBER + """
            GRANT UPDATE ON witness_1 TO local_recipient WITH GRANT OPTION;
            GRANT SELECT (n) ON witness_1 TO local_recipient WITH GRANT OPTION;
            SET LOCAL ROLE local_recipient""")
        env = dict(tables=[], objectOwners=inventory(db))
        uncertain = [cmd, "GRANT SELECT (n) ON witness_1 TO PUBLIC",
                     "GRANT SELECT ON witness_1 TO CURRENT_ROLE WITH GRANT OPTION",
                     "REVOKE SELECT ON witness_1 FROM PUBLIC", "GRANT ALL ON unregistered TO missing"]
        for complete in (False, True):
            if complete:
                env["relationAclColumns"] = db.execute(acl.COLUMNS).fetchone()[0]
            forms, docs = paired(args.binary, path, env, uncertain)
            if complete and not args.baseline:
                # An actor's own attribute option wins the tie with
                # an inherited option on the entire table.
                column = docs[1]
                state, after = acl.native(db, uncertain[1])
                require((state, after) == acl.native(db, forms[1]) and
                        partial.issue(column) == state == "00000" and
                        column["columnGrantors"] == [["n", "local_recipient"]] and
                        (partial.normalized(column["outputObjectOwners"]),
                         acl.column_rows(column["outputRelationAclColumns"])) == after,
                        "attribute option tie with a table grant")
                docs = docs[:1] + docs[2:]
            require(all(partial.issue(d) == "deferred" for d in docs),
                    ("ambiguous grantors or unmodeled columns", complete))

    # A table-level grant can change relacl while pre-existing
    # attribute grants must survive on the same relation.
    with db.transaction(force_rollback=True):
        db.execute(base + """
            GRANT SELECT ON witness_1 TO local_recipient WITH GRANT OPTION;
            GRANT UPDATE (n) ON witness_1 TO witness_1;
            SET LOCAL ROLE local_recipient""")
        details = db.execute(acl.COLUMNS).fetchone()[0]
        ctx = dict(tables=[], objectOwners=inventory(db), relationAclColumns=details)
        sql = "GRANT SELECT ON witness_1 TO PUBLIC"
        forms, docs = paired(args.binary, path, ctx, [sql])
        doc, = docs
        code, expected = acl.native(db, sql)
        require((code, expected) == acl.native(db, forms[0]) and code == "00000"
                and expected[0] != acl.snapshot(db)[0] and expected[1] == acl.column_rows(details),
                "PostgreSQL column-preservation control")
        if args.baseline:
            require(partial.issue(doc) == "deferred", "prior column-preservation result")
        else:
            require(partial.issue(doc) == code and doc["outputRelationAclColumns"] == details
                    and partial.normalized(doc["outputObjectOwners"]) == expected[0],
                    "non-owner grant must preserve attribute grants")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    records, counts, changes = [], Counter(), Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.info.server_version == 160015, "expected PG16.15")
        path = Path(tmp) / "inventory.json"
        for label, setup, calls, columns in groups():
            with db.transaction(force_rollback=True):
                db.execute(setup + ";SET LOCAL ROLE local_recipient")
                replay(args, db, path, label, calls, columns, counts, changes, records)
        guards(args, db, path)
    require(objects.digest(records) == REVIEWED, "unreviewed PostgreSQL authority cases")
    require(counts == EXPECTED and changes == WRITES, (counts, changes))
    print("Privilege authority", sum(counts.values()), dict(sorted(counts.items())), sum(changes.values()))


if __name__ == "__main__":
    main()
