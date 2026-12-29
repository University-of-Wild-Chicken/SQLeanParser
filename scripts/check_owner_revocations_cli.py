#!/usr/bin/env python3
"""Verify PostgreSQL 16.15 ACL edits with unreported attribute grants."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import check_address_production_pairs_cli as objects
import check_owner_acl_transitions_cli as acl
import check_partial_privileges_cli as owner
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired


COMMON = [
    "REVOKE ALL ON TABLE witness_1,public.fresh FROM PUBLIC",
    "REVOKE GRANT OPTION FOR ALL ON witness_1 FROM CURRENT_USER RESTRICT",
    "REVOKE GRANT OPTION FOR ALL ON TABLE fresh,witness_1 FROM CURRENT_ROLE CASCADE",
    "REVOKE SELECT ON TABLE fresh FROM PUBLIC,CURRENT_USER",
    "REVOKE ALL ON witness_1,fresh,witness_1 FROM CURRENT_ROLE, PUBLIC CASCADE",
    "REVOKE SELECT ON witness_1 FROM CURRENT_ROLE GRANTED BY SESSION_USER",
    "REVOKE ALL PRIVILEGES ON public.fresh FROM SESSION_USER GRANTED BY CURRENT_USER",
    "REVOKE SELECT ON TABLE witness_1 FROM CURRENT_ROLE,CURRENT_ROLE RESTRICT",
    "REVOKE GRANT OPTION FOR SELECT ON fresh FROM PUBLIC",
    "REVOKE SELECT ON TABLE witness_1,public.fresh FROM sqlean_test",
]
SYSTEM = [
    "REVOKE ALL (xmax) ON witness_1 FROM CURRENT_USER",
    "REVOKE SELECT (xmax,ctid) ON TABLE witness_1, fresh FROM PUBLIC",
    "REVOKE GRANT OPTION FOR SELECT (xmax,ctid) ON witness_1,fresh FROM CURRENT_USER",
    "REVOKE SELECT, SELECT (tableoid) ON witness_1 FROM CURRENT_USER, PUBLIC",
    "GRANT SELECT (ctid) ON TABLE witness_1 TO PUBLIC WITH GRANT OPTION",
    "GRANT SELECT (xmax), DELETE (ctid) ON witness_1 TO CURRENT_USER",
    "REVOKE SELECT (ctid), nonsense (missing) ON witness_1 FROM PUBLIC",
]
BAD_RIGHTS = [
    "GRANT TRIGGER (absent) ON witness_1 TO PUBLIC",
    "GRANT nonsense (absent) ON TABLE witness_1 TO CURRENT_ROLE",
    "GRANT USAGE (missing), SELECT (missing) ON TABLE witness_1 TO PUBLIC",
    "REVOKE DELETE (ctid) ON witness_1, fresh FROM CURRENT_ROLE",
    "REVOKE GRANT OPTION FOR CONNECT (absent) ON fresh FROM PUBLIC",
    "GRANT TEMP (missing) ON witness_1 TO PUBLIC WITH GRANT OPTION",
    "GRANT EXECUTE (missing) ON TABLE witness_1 TO CURRENT_USER",
]
TABLE = [
    "REVOKE GRANT OPTION FOR UPDATE (xmax), REFERENCES (ctid) ON fresh FROM SESSION_USER",
    "REVOKE INSERT, REFERENCES, UPDATE ON TABLE witness_1,fresh FROM PUBLIC",
    "REVOKE ALL PRIVILEGES (xmax,ctid) ON witness_1 FROM PUBLIC,CURRENT_USER",
    "REVOKE SELECT (ctid), UPDATE ON witness_1,fresh FROM CURRENT_USER GRANTED BY CURRENT_ROLE",
    "GRANT USAGE ON TABLE witness_1 TO CURRENT_ROLE",
    "REVOKE SELECT (absent), USAGE ON TABLE witness_1 FROM CURRENT_USER",
    "GRANT nonsense (missing), USAGE ON TABLE fresh TO PUBLIC WITH GRANT OPTION",
]
SEQUENCES = [
    "REVOKE SELECT ON SEQUENCE witness_1,fresh FROM CURRENT_USER GRANTED BY CURRENT_ROLE",
    "REVOKE GRANT OPTION FOR ALL PRIVILEGES ON SEQUENCE witness_1 FROM SESSION_USER",
    "REVOKE SELECT (is_called,last_value), USAGE ON TABLE witness_1 FROM PUBLIC",
    "REVOKE SELECT (last_value,xmax) ON witness_1 FROM CURRENT_ROLE",
    "REVOKE ALL (log_cnt,is_called) ON fresh FROM CURRENT_ROLE, PUBLIC CASCADE",
    "REVOKE GRANT OPTION FOR ALL (last_value,log_cnt,is_called) ON witness_1 FROM CURRENT_ROLE",
    "GRANT SELECT (last_value) ON witness_1 TO PUBLIC WITH GRANT OPTION",
    "REVOKE INSERT (missing) ON TABLE witness_1 FROM PUBLIC",
    "GRANT UPDATE (missing), TRIGGER (last_value) ON TABLE witness_1 TO CURRENT_ROLE",
    "GRANT SELECT (missing), nonsense (last_value) ON TABLE witness_1 TO PUBLIC",
]
SEED = """
GRANT ALL ON witness_1 TO CURRENT_ROLE WITH GRANT OPTION;
GRANT SELECT ON witness_1 TO witness_1 WITH GRANT OPTION;
GRANT SELECT ON fresh TO local_recipient;
GRANT SELECT ON fresh TO PUBLIC;
"""
ATTRIBUTE_GRANTS = """
GRANT SELECT (xmax,ctid) ON witness_1, fresh TO CURRENT_ROLE WITH GRANT OPTION;
GRANT SELECT (ctid) ON witness_1, fresh TO PUBLIC;
GRANT SELECT (tableoid,xmax) ON witness_1, fresh TO witness_1 WITH GRANT OPTION;
GRANT SELECT (xmin) ON fresh TO local_recipient;
"""
TABLE_GRANTS = """
GRANT ALL (extra,witness_1,xmax) ON witness_1 TO CURRENT_ROLE WITH GRANT OPTION;
GRANT UPDATE (extra), INSERT (witness_1) ON witness_1 TO PUBLIC;
"""
SECOND_TABLE_GRANTS = """
GRANT REFERENCES (ctid), UPDATE (xmax) ON fresh TO CURRENT_ROLE WITH GRANT OPTION;
"""
SEQUENCE_GRANTS = """
GRANT SELECT (last_value,xmax,is_called) ON witness_1 TO CURRENT_ROLE WITH GRANT OPTION;
GRANT SELECT (is_called,log_cnt) ON witness_1,fresh TO PUBLIC;
GRANT SELECT (log_cnt) ON fresh TO CURRENT_ROLE WITH GRANT OPTION;
"""
VIEW_GRANTS = """
GRANT SELECT (witness_1,extra) ON witness_1,fresh TO CURRENT_ROLE WITH GRANT OPTION;
GRANT SELECT (extra) ON witness_1,fresh TO PUBLIC;
"""
GROUPS = {
    "tables": (acl.TABLES + SEED, ATTRIBUTE_GRANTS + TABLE_GRANTS + SECOND_TABLE_GRANTS,
               COMMON + SYSTEM + BAD_RIGHTS + TABLE),
    "sequences": (acl.SEQUENCES + SEED, ATTRIBUTE_GRANTS + SEQUENCE_GRANTS,
                  COMMON + SYSTEM + BAD_RIGHTS + SEQUENCES),
    "mixed": (acl.MIXED + SEED, ATTRIBUTE_GRANTS + TABLE_GRANTS,
              COMMON + SYSTEM + BAD_RIGHTS),
    "views": (acl.VIEWS + SEED, VIEW_GRANTS, COMMON + BAD_RIGHTS),
}
# Each digest binds the source, canonical form and expected SQLSTATE
# before and after adding hidden column grants.
REVIEWED = {
    "tables": "f711fda37088e78727365ddfc4ef34cbd54a1d49658588ad751f112a87dfa5f4",
    "sequences": "9f1adc2fac483a72f009323467b273f68c689ee80b45bde3244b812c534f49ae",
    "mixed": "26b6eb5acc278b6f004ec45de0c88577112b2e6d2e592c962eab7d0465add56b",
    "views": "0b60199d4672cb145cfab37a62f3fa6bdb6d8e31615a27dd84e8323a91eb8816",
}


def update(before, effect):
    relations, columns = deepcopy(before)
    ids = {(o["schema"], o["name"]): o for o in relations if o["catalog"] == "pg_class"}
    require(effect["requests"], "no ACL action")
    for r in effect["requests"]:
        obj = r["object"]
        row = ids[obj["schema"], obj["name"]]
        require(obj["kind"] == ("sequence" if row["kind"] == "S" else "table")
                and r["grantor"] == row["owner"] and r["grantee"] in (None, row["owner"])
                and not r["grantable"], r)
        rel = next(o for o in columns if o["oid"] == row["oid"])
        for attr in rel["columns"]:
            if r["column"] not in (None, attr["name"]):
                continue
            for grant in attr["acl"][:]:
                if (grant["grantor"], grant["grantee"], grant["privilege"]) == (
                        r["grantor"], r["grantee"], r["privilege"].upper()):
                    if effect["optionOnly"]:
                        grant["grantable"] = False
                    else:
                        attr["acl"].remove(grant)
    return columns


def check(args, path, db, label, grants, src):
    inventory = owner.acl_inventory(db)
    require(inventory["actor"] == "sqlean_test" and len(src) == len(set(src)), label)
    forms, _ = paired(args.binary, path, {"tables": []}, src)
    known = []
    for setup in ("", grants):
        with db.transaction(force_rollback=True):
            if setup:
                db.execute(setup)
            require(owner.acl_inventory(db) == inventory, (label, "changed visible input"))
            before = acl.snapshot(db)
            expected = [acl.native(db, q) for q in src]
            require(expected == [acl.native(db, q) for q in forms], (label, "native roundtrip"))
            known.append((before, expected))
    codes = [code for code, _ in known[0][1]]
    require(codes == [code for code, _ in known[1][1]], label)
    require(any(old != new for old, new in zip(known[0][1], known[1][1], strict=True)), label)
    digest = objects.digest(list(zip(src, forms, codes, strict=True)))
    require(digest == REVIEWED[label], (label, "review ACL outcomes", digest))
    for key, env in owner.images(inventory, direct=True):
        canonical, docs = paired(args.binary, path, env, src)
        require(canonical == forms, (label, key, "rendering"))
        seen = set()
        for index, (q, c, doc, code) in enumerate(zip(src, forms, docs, codes, strict=True)):
            result = owner.issue(doc)
            if args.baseline:
                require(result == "deferred", (label, key, q, result))
                continue
            require(result == code, (label, key, q, code, result, doc.get("diagnostic")))
            if code == "00000":
                require("catalogUnchanged" not in doc and "outputRelationAclColumns" not in doc, (q, doc))
                action = doc["columnRevocation"]
                require(action["optionOnly"] == q.startswith("REVOKE GRANT OPTION FOR ")
                        and action["cascade"] == q.endswith(" CASCADE"), q)
                rows = owner.normalized(doc["outputObjectOwners"])
                for before, observations in known:
                    _, (objects_after, columns_after) = observations[index]
                    require((rows, update(before, action)) == (objects_after, columns_after),
                            (label, key, q, "ACL post-state", action))
                    require(doc["objectOwnersUnchanged"] == (rows == before[0]), q)
            else:
                require(doc["refutation"] in ("privilege-column", "privilege-table", "privilege-public",
                                               "privilege-column-name", "privilege-column-mask"), (q, doc))
            tier = code, doc.get("objectOwnersUnchanged"), doc.get("refutation")
            if tier not in seen:
                for text in (q, c):
                    objects.checked_report(args.binary, path, text, doc)
                seen.add(tier)
    return Counter(codes * 3)


def controls(args, path, db):
    # An omitted column list cannot justify revocation from a nonowner.
    # An unknown attribute before a later bad right also blocks its error.
    queries = [
        "REVOKE ALL ON witness_1 FROM witness_1",
        "REVOKE GRANT OPTION FOR SELECT ON witness_1 FROM local_recipient CASCADE",
        "REVOKE ALL ON witness_1 FROM PUBLIC, witness_1",
        "REVOKE SELECT (extra) ON witness_1 FROM CURRENT_ROLE",
        "REVOKE SELECT ON witness_1,unregistered FROM CURRENT_ROLE",
        "REVOKE SELECT ON witness_1 FROM CURRENT_USER GRANTED BY unregistered",
        "GRANT SELECT(unknown), EXECUTE(ctid) ON witness_1 TO CURRENT_USER",
        "GRANT SELECT(unknown), nonsense(ctid) ON witness_1 TO CURRENT_USER",
        "GRANT SELECT(unknown) ON witness_1 TO PUBLIC WITH GRANT OPTION",
    ]
    with db.transaction(force_rollback=True):
        db.execute(acl.TABLES + SEED)
        env = dict(tables=[], objectOwners=owner.acl_inventory(db))
        _, docs = paired(args.binary, path, env, queries)
        require(all(owner.issue(d) == "deferred" for d in docs), "nonterminal recipient or unknown lookup")
        cmd = "REVOKE ALL ON witness_1 FROM CURRENT_ROLE"
        hidden = deepcopy(env)
        row = next(r for r in hidden["objectOwners"]["objects"]
                   if r["name"] == "witness_1" and r["catalog"] == "pg_class")
        row["acl"] = None
        for context in (hidden, dict(env, relationAclColumns=[]), dict(env, rawModeVariables=["x"])):
            _, docs = paired(args.binary, path, context, [cmd])
            require(owner.issue(docs[0]) == "deferred", ("incomplete object facts", cmd))
    with db.transaction(force_rollback=True):
        db.execute(acl.VIEWS + SEED)
        env = dict(tables=[], objectOwners=owner.acl_inventory(db))
        _, docs = paired(args.binary, path, env,
                         ["REVOKE SELECT (xmax) ON witness_1 FROM CURRENT_USER",
                          "GRANT SELECT (ctid), nonsense (missing) ON witness_1 TO PUBLIC"])
        require(all(owner.issue(d) == "deferred" for d in docs), "unknown view attributes")
    return len(queries) + 3 + len(docs)


def public_option_order(args, path, db):
    # The ACL write for an effective relation right precedes column
    # expansion. An ignored right never triggers that write.
    for kind in ("tables", "sequences"):
        setup, grants, _ = GROUPS[kind]
        sequence = kind == "sequences"
        expected = {
            "nonsense (xyz), SELECT": "0LP01",
            "UPDATE, nonsense (xyz)": "0LP01",
            "RULE (xyz), USAGE": "0LP01",
            "SELECT (missing), UPDATE": "0LP01",
            "nonsense (xyz), INSERT": "42601" if sequence else "0LP01",
            "SELECT (missing), INSERT": "42703" if sequence else "0LP01",
            "nonsense (xyz), RULE": "42601",
            "SELECT (xmax), nonsense (xyz)": "42601",
        }
        cases = {f"GRANT {k} ON witness_1 TO PUBLIC WITH GRANT OPTION": code for k, code in expected.items()}
        cases.update({
            "GRANT SELECT, nonsense (xyz) ON witness_1 TO PUBLIC": "42601",
            "GRANT SELECT, nonsense (xyz) ON witness_1 TO PUBLIC, missing WITH GRANT OPTION": "42704",
            "GRANT SELECT, nonsense (xyz) ON witness_1,missing TO PUBLIC WITH GRANT OPTION": "42P01",
            "GRANT SELECT, nonsense (xyz) ON witness_1 TO CURRENT_USER, PUBLIC WITH GRANT OPTION": "0LP01",
        })
        with db.transaction(force_rollback=True):
            db.execute(setup + grants)
            env = dict(tables=[], objectOwners=owner.acl_inventory(db))
            details, = db.execute(acl.COLUMNS).fetchone()
            for image in (env, dict(env, relationAclColumns=details)):
                forms, reports = paired(args.binary, path, image, list(cases))
                for (q, code), form, doc in zip(cases.items(), forms, reports, strict=True):
                    require(owner.issue(doc) == code == acl.native(db, q)[0] == acl.native(db, form)[0],
                            ("PUBLIC grant order", kind, q, code, doc))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    total = Counter()
    with TemporaryDirectory() as folder, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        db.prepare_threshold = None
        path = Path(folder) / "inventory.json"
        require(controls(args, path, db) == 14, "control count")
        if not args.baseline:
            public_option_order(args, path, db)
        for label, (setup, grants, src) in GROUPS.items():
            with db.transaction(force_rollback=True):
                db.execute(setup)
                total.update(check(args, path, db, label, grants, src))
    require(total == {"00000": 186, "0LP01": 102, "42601": 21, "42703": 9}, total)
    print("Owner revocations", sum(total.values()), dict(sorted(total.items())))


if __name__ == "__main__":
    main()
