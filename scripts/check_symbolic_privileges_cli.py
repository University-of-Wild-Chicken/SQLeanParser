#!/usr/bin/env python3
"""Compare partial PostgreSQL 16.15 privilege edits with actual expanded ACLs."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import check_address_production_pairs_cli as objects
import check_object_privilege_pairs_cli as grants
import check_owner_acl_transitions_cli as columns
import check_partial_privileges_cli as partial
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired


REVIEWED = "d5e1cb861bfed403d45482f4875175523ec1bb3591e459c410ce7251be490edd"
EXPECTED = {"42501": 630, "00000": 363, "0LP01": 45}
WRITES = {"defaults": 105, "hidden": 72, "domain": 30, "enum": 15, "seeded": 12}
RELATION = [107, 125, 436, 3181, 3182, 3185, 3204, 3205, 3206, 3207, 3208,
            3211, 3231, 3232, 3233, 3234, 3235, 3236, 3239, 3259, 3260, 3261,
            3262, 3263, 3291, 3292, *range(3310, 3319)]
BASE = "CREATE ROLE witness_1; CREATE ROLE local_recipient;"
TARGETS = ["DATABASE postgres", "TABLESPACE pg_default", "SCHEMA witness_1",
           "FOREIGN DATA WRAPPER witness_1", "FOREIGN SERVER witness_1", "TYPE public.witness_1"]


def cases(targets):
    return [template.format(target) for target in targets for template in [
        "GRANT ALL ON {} TO witness_1",
        "GRANT ALL PRIVILEGES ON {} TO CURRENT_USER WITH GRANT OPTION",
        "GRANT ALL ON {} TO local_recipient, witness_1 WITH GRANT OPTION GRANTED BY CURRENT_ROLE",
        "GRANT ALL ON {} TO PUBLIC, SESSION_USER",
        "GRANT ALL ON {} TO PUBLIC WITH GRANT OPTION",
        "REVOKE ALL ON {} FROM CURRENT_ROLE",
        "REVOKE ALL PRIVILEGES ON {} FROM PUBLIC, CURRENT_USER RESTRICT",
        "REVOKE GRANT OPTION FOR ALL ON {} FROM SESSION_USER CASCADE",
    ]]


def groups():
    probes = grants.probes() + grants.probes(True)
    seed = grants.SETUP["main"] + ";" + grants.SEED
    yield "seeded", seed, [probes[i]["sql"] for i in sorted(partial.SYMBOLIC_OWNERS)]
    setup = grants.SETUP["main"] + ";CREATE ROLE local_recipient;"
    yield "defaults", setup, cases(TARGETS)
    granted = ";".join(f"GRANT ALL ON {t} TO CURRENT_USER, witness_1 WITH GRANT OPTION;"
                       f"GRANT ALL ON {t} TO PUBLIC" for t in TARGETS)
    yield "hidden", setup + granted, cases(TARGETS)
    yield "domain", BASE + grants.SETUP["domain"], cases(["TYPE witness_1", "DOMAIN public.witness_1"])
    yield "enum", BASE + grants.SETUP["typeName"], cases(["TYPE witness_1"])
    calls = [probes[i]["sql"] for i in RELATION]
    for name, create in [("table", "CREATE TABLE witness_1(n int);"),
                         ("sequence", "CREATE SEQUENCE witness_1;")]:
        for label, prior in [("default", ""), ("explicit", "GRANT SELECT ON witness_1 TO witness_1;"),
                             ("no-inherit", "GRANT pg_write_all_data TO local_recipient WITH INHERIT FALSE;")]:
            yield name + "-" + label, (BASE + "CREATE SCHEMA witness_1;" + create + prior +
                                       "SET LOCAL ROLE local_recipient"), calls


def inventory(db, label):
    inv = partial.acl_inventory(db)
    if label in ("defaults", "hidden"):
        for catalog, col, owner, name in [
                ("pg_database", "datname", "datdba", "postgres"),
                ("pg_tablespace", "spcname", "spcowner", "pg_default")]:
            row = objects.catalog_row(catalog, col, owner, f"{col}='{name}'")
            inv["objects"] += objects.read(db, "SELECT json_agg(obj) FROM (" + row + ") q")
            inv["closedNames"].append([catalog, name])
        # Deliberately drop physical ACLs, including nonempty ACLs.
        for row in inv["objects"]:
            row["acl"] = None
    return inv


def replay(args, db, path, label, calls, counts, changes, records):
    owner = inventory(db, label)
    relation = label.startswith(("table-", "sequence-"))
    before = partial.expanded_acl(db)
    forms, _ = paired(args.binary, path, {"tables": []}, calls)
    observations = [partial.observe_action(db, text) for text in calls]
    require(observations == [partial.observe_action(db, text) for text in forms], (label, "native roundtrip"))
    records.append([label, list(zip(calls, forms, [s for s, _ in observations], strict=True))])
    for key, ctx in partial.images(owner, direct=True):
        if relation and not label.endswith("-explicit"):
            ctx["relationAclColumns"] = db.execute(columns.COLUMNS).fetchone()[0]
        canonical, docs = paired(args.binary, path, ctx, calls)
        require(canonical == forms, (label, key, "rendering"))
        checked = set()
        for q, form, doc, (state, after) in zip(calls, forms, docs, observations, strict=True):
            result = partial.issue(doc)
            counts[state] += 1
            if after is not None and after != before:
                changes[label] += 1
            if args.baseline:
                require(result == "deferred", (label, key, q, result))
                continue
            require(result == state, (label, key, q, result, state, doc.get("diagnostic")))
            if state == "00000":
                require(partial.apply_action(before, doc) == after, (label, key, q, doc["objectAclAction"]))
                require(all(r["grantor"] == owner["actor"] for r in doc["objectAclAction"]["requests"]),
                        (label, key, "owner"))
            else:
                expected = ("42501", "privilege-authority") if relation else ("0LP01", "privilege-public")
                require((state, doc["refutation"]) == expected, (label, key, q, state))
            bucket = (state, after == before)
            if bucket not in checked:
                for text in (q, form):
                    objects.checked_report(args.binary, path, text, doc)
                checked.add(bucket)


def controls(args, db, path):
    with db.transaction(force_rollback=True):
        db.execute(grants.SETUP["main"])
        owner = partial.acl_inventory(db)
        for _, ctx in partial.images(owner, direct=True):
            uncertain = ["REVOKE ALL ON SCHEMA witness_1 FROM witness_1",
                         "REVOKE GRANT OPTION FOR ALL ON TYPE witness_1 FROM witness_1 CASCADE",
                         "GRANT ALL ON TYPE witness_1 TO unregistered",
                         "GRANT ALL ON SCHEMA unregistered, witness_1 TO PUBLIC",
                         "GRANT ALL ON LANGUAGE witness_1 TO CURRENT_ROLE",
                         "GRANT ALL ON witness_1 TO CURRENT_USER"]
            _, docs = paired(args.binary, path, ctx, uncertain)
            require(all(partial.issue(d) == "deferred" for d in docs), "unresolved grant dependencies")
        precedence = {"GRANT ALL ON SCHEMA witness_1 TO missing, PUBLIC WITH GRANT OPTION": "42704",
                      "GRANT ALL ON SCHEMA missing TO PUBLIC WITH GRANT OPTION": "3F000",
                      "GRANT ALL ON DOMAIN witness_1 TO PUBLIC WITH GRANT OPTION": "42809"}
        forms, docs = paired(args.binary, path, ctx, list(precedence))
        for (q, state), form, doc in zip(precedence.items(), forms, docs, strict=True):
            require(state == partial.issue(doc) == partial.observe(db, q)[0] == partial.observe(db, form)[0],
                    (q, state, doc))
    for extra in ("", "GRANT pg_read_all_data TO local_recipient;",
                  "GRANT pg_write_all_data TO local_recipient;", "GRANT USAGE ON SCHEMA witness_1 TO PUBLIC;"):
        with db.transaction(force_rollback=True):
            db.execute(BASE + "CREATE SCHEMA witness_1; CREATE TABLE witness_1(n int);" + extra +
                       "SET LOCAL ROLE local_recipient")
            owner = partial.acl_inventory(db)
            require(("witness_1" in owner["usableSchemas"]) == bool(extra), extra)
            q = "GRANT ALL ON witness_1 TO PUBLIC"
            ctx = dict(tables=[], objectOwners=owner)
            if extra:
                ctx["relationAclColumns"] = db.execute(columns.COLUMNS).fetchone()[0]
            forms, docs = paired(args.binary, path, ctx, [q])
            require(partial.issue(docs[0]) == "deferred", (extra, "unknown ACL or memberships"))
            state = "00000" if "all_data" in extra else "42501"
            require(state == partial.observe(db, q)[0] == partial.observe(db, forms[0])[0], (extra, state))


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
        for label, setup, calls in groups():
            with db.transaction(force_rollback=True):
                db.execute(setup)
                replay(args, db, path, label, calls, counts, changes, records)
        controls(args, db, path)
    require(objects.digest(records) == REVIEWED, "unreviewed symbolic ACL pairs")
    require(counts == EXPECTED and changes == WRITES, (counts, changes))
    print("Partial privilege actions", sum(counts.values()), dict(sorted(counts.items())), sum(changes.values()))


if __name__ == "__main__":
    main()
