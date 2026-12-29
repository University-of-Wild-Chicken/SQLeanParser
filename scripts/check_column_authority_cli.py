#!/usr/bin/env python3
"""PostgreSQL 16.15 attribute grantors, scoped privileges and physical ACL successors."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import check_address_production_pairs_cli as objects
import check_owner_acl_transitions_cli as acl
import check_partial_privileges_cli as partial
import check_privilege_authority_cli as authority
import check_privilege_scope_cli as scope
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired


COMMANDS = [
    "GRANT SELECT (witness_1) ON witness_1 TO witness_1",
    "GRANT UPDATE (extra) ON TABLE public.witness_1 TO witness_1",
    "GRANT SELECT (witness_1,extra) ON witness_1 TO PUBLIC",
    "GRANT UPDATE (witness_1), SELECT (extra) ON witness_1 TO PUBLIC",
    "GRANT UPDATE (witness_1), SELECT (witness_1) ON witness_1 TO witness_1",
    "GRANT ALL PRIVILEGES (witness_1,extra) ON witness_1 TO witness_1, PUBLIC",
    "GRANT ALL (witness_1, witness_1) ON witness_1 TO PUBLIC",
    "GRANT REFERENCES (witness_1) ON witness_1 TO CURRENT_ROLE",
    "GRANT INSERT (witness_1) ON witness_1 TO witness_1 GRANTED BY CURRENT_ROLE",
    "GRANT SELECT (witness_1) ON witness_1 TO PUBLIC WITH GRANT OPTION",
    "GRANT SELECT (witness_1) ON witness_1 TO witness_1 WITH GRANT OPTION",
    "GRANT SELECT (witness_1) ON witness_1 TO CURRENT_ROLE WITH GRANT OPTION",
    "GRANT SELECT (missing) ON witness_1 TO PUBLIC WITH GRANT OPTION",
    "GRANT DELETE (extra) ON witness_1 TO CURRENT_ROLE",
    "REVOKE ALL (extra,witness_1) ON witness_1 FROM witness_1",
    "REVOKE SELECT (witness_1) ON witness_1 FROM PUBLIC CASCADE",
    "REVOKE SELECT (witness_1) ON witness_1 FROM witness_1 RESTRICT",
    "REVOKE GRANT OPTION FOR SELECT (witness_1) ON witness_1 FROM witness_1",
    "REVOKE GRANT OPTION FOR UPDATE (extra) ON witness_1 FROM CURRENT_ROLE",
]
SYSTEM = [
    "GRANT SELECT (xmin,ctid) ON witness_1 TO PUBLIC",
    "GRANT SELECT (xmin) ON witness_1 TO witness_1 WITH GRANT OPTION",
    "REVOKE SELECT (xmin) ON witness_1 FROM PUBLIC",
    "GRANT UPDATE (dropped) ON witness_1 TO CURRENT_ROLE",
]
SELECT = "GRANT SELECT (witness_1) ON witness_1 TO local_recipient WITH GRANT OPTION;"
OTHER = "GRANT UPDATE (extra) ON witness_1 TO witness_1 WITH GRANT OPTION;"
AS_READER = "SET LOCAL ROLE local_recipient;"
AS_MEMBER = "GRANT witness_1 TO local_recipient WITH INHERIT TRUE;"
INHERIT = AS_MEMBER + OTHER
SYSTEM_GRANT = "GRANT SELECT (xmin,ctid) ON witness_1 TO local_recipient WITH GRANT OPTION;"
TABLE_GRANT = "GRANT SELECT ON witness_1 TO local_recipient WITH GRANT OPTION;"
PUBLISH = """
GRANT SELECT (witness_1) ON witness_1 TO PUBLIC;
GRANT SELECT (witness_1) ON witness_1 TO witness_1 WITH GRANT OPTION;
"""
TIE = AS_MEMBER + """
GRANT SELECT ON witness_1 TO witness_1 WITH GRANT OPTION;
GRANT UPDATE (witness_1) ON witness_1 TO local_recipient WITH GRANT OPTION;
"""
BIGGER = TIE + "GRANT INSERT, UPDATE ON witness_1 TO witness_1 WITH GRANT OPTION;"
REVIEWED = "9cd60390050e8166c60cc38e5d11adb844c82a0f5779abae6a064ef07fa32e4c"
EXPECTED = {"00000": 450, "42501": 252, "42703": 69, "0LP01": 108}
WRITES = {"column": 18, "relation": 21, "split": 21, "actor-tie": 21, "larger-mask": 27,
          "delegated": 9, "sequence": 6, "view": 12, "scoped": 12}


def groups():
    # The same eight reader controls now work without privilegeScope.
    _, setup, calls, _ = next(g for g in scope.groups() if g[0] == "reader-attributes")
    yield "original", setup, calls
    for name, seed in [
        ("none", ""),
        ("column", SELECT + SYSTEM_GRANT),
        ("public", "GRANT UPDATE (witness_1) ON witness_1 TO PUBLIC;"),
        ("relation", TABLE_GRANT),
        ("delete-only", "GRANT DELETE ON witness_1 TO local_recipient WITH GRANT OPTION;"),
        ("read-all", "GRANT pg_read_all_data TO local_recipient;"),
        ("write-all", "GRANT pg_write_all_data TO local_recipient;"),
        ("split", SELECT + INHERIT),
        ("actor-tie", TIE),
        ("larger-mask", BIGGER),
        ("delegated", SELECT + AS_READER + PUBLISH + "RESET ROLE;"),
    ]:
        yield name, acl.TABLES + seed + AS_READER, COMMANDS + SYSTEM
    yield "sequence", acl.SEQUENCES + """
        GRANT SELECT (last_value) ON witness_1 TO local_recipient WITH GRANT OPTION;
        GRANT USAGE ON witness_1 TO local_recipient;
    """ + AS_READER, [
        "GRANT SELECT (last_value) ON witness_1 TO PUBLIC",
        "GRANT ALL (last_value) ON witness_1 TO witness_1 WITH GRANT OPTION",
        "GRANT ALL (last_value,is_called) ON witness_1 TO witness_1",
        "GRANT SELECT (is_called) ON witness_1 TO PUBLIC WITH GRANT OPTION",
        "REVOKE SELECT (last_value) ON witness_1 FROM CURRENT_ROLE",
        "REVOKE SELECT (is_called) ON witness_1 FROM witness_1",
    ]
    yield "view", acl.VIEWS + SELECT + AS_READER, COMMANDS
    yield "scoped", acl.TABLES + SELECT + INHERIT + AS_READER, [
        COMMANDS[0], COMMANDS[1], COMMANDS[5], COMMANDS[7], COMMANDS[10], COMMANDS[11], COMMANDS[14]]


def image(doc):
    return (partial.normalized(doc["outputObjectOwners"]), acl.column_rows(doc["outputRelationAclColumns"]))


def replay(args, db, path, label, calls, records, counts, changes):
    if label == "original":
        before = scope.snapshot(db, True)
        owners = scope.inventory(db, before)
        before = before[0], before[2]
    else:
        owners = authority.inventory(db)
        before = acl.snapshot(db)
    forms, _ = paired(args.binary, path, {"tables": []}, calls)
    expected = [acl.native(db, q) for q in calls]
    require(expected == [acl.native(db, q) for q in forms], ("canonical", label))
    records.append([label, list(zip(calls, forms, [code for code, _ in expected], strict=True))])
    for key, ctx in partial.images(owners, direct=True):
        ctx["relationAclColumns"] = before[1]
        if label == "scoped":
            ctx["privilegeScope"] = dict(defaults=[], languages=[], relationSchemas=[])
        canonical, docs = paired(args.binary, path, ctx, calls)
        require(canonical == forms, label)
        checked = set()
        for q, form, doc, (code, after) in zip(calls, forms, docs, expected, strict=True):
            state = partial.issue(doc)
            counts[code] += 1
            if after and after != before:
                changes[label] += 1
            if args.baseline:
                require(state == "deferred", (label, key, q, state, doc.get("refutation")))
                continue
            require(state == code, (label, key, q, state, code, doc.get("diagnostic")))
            if after is None:
                require(doc["refutation"] == "column-authority", (label, key, q))
            else:
                require(image(doc) == after and before[0] == after[0], (label, key, q, "ACL successor"))
                require(doc.get("outputPrivilegeScope") == ctx.get("privilegeScope"), label)
                require(doc.get("catalogUnchanged", False) == (after == before), (label, key, q))
                issuers = dict(doc["columnGrantors"])
                require(len(issuers) == len(doc["columnGrantors"]) and issuers, q)
                require(all(issuers[e["column"]] == e["grantor"] for e in doc["permittedEdits"]), q)
                if q == COMMANDS[5] and label in ("split", "scoped"):
                    require(issuers == {"witness_1": "local_recipient", "extra": "witness_1"}, issuers)
                if q == COMMANDS[4] and label in ("actor-tie", "larger-mask"):
                    winner = "local_recipient" if label == "actor-tie" else "witness_1"
                    require(issuers == {"witness_1": winner}, issuers)
            mark = (state, after == before)
            if mark not in checked:
                for sql in (q, form):
                    objects.checked_report(args.binary, path, sql, doc)
                checked.add(mark)


def controls(args, db, path):
    def deferred(ctx, queries):
        _, replies = paired(args.binary, path, ctx, queries)
        require(all(partial.issue(d) == "deferred" for d in replies), ("unsupported", queries))

    with db.transaction(force_rollback=True):
        db.execute(acl.TABLES + AS_READER)
        ctx = dict(tables=[], objectOwners=authority.inventory(db))
        deferred(ctx, COMMANDS[:3])
        cols = acl.snapshot(db)[1]
        ctx["relationAclColumns"] = cols
        for broken in [dict(ctx, relationAclColumns=[]), dict(ctx, relationAclColumns=cols + cols),
                       dict(ctx, rawModeVariables=["x"]), dict(ctx, privilegeScope={}),
                       dict(ctx, renameState={}), dict(ctx, extra=1)]:
            deferred(broken, [COMMANDS[0]])
        for key in ("default", "duplicate", "unknown", "grantor", "missing-role"):
            broken = deepcopy(ctx)
            row = broken["relationAclColumns"][0]
            if key == "default":
                row["defaultAcl"] = False
            elif key == "duplicate":
                row["columns"].append(row["columns"][0])
            elif key == "unknown":
                row["columns"][0]["unexpected"] = 1
            elif key == "grantor":
                row["columns"][0]["acl"] = [
                    dict(grantor="unknown", grantee=None, privilege="SELECT", grantable=True)]
            else:
                roles = broken["objectOwners"]["roles"]
                roles[:] = [r for r in roles if r["name"] != "pg_read_all_data"]
            deferred(broken, [COMMANDS[0]])
        deferred(ctx, [
            "GRANT SELECT (extra) ON witness_1 TO unregistered",
            "GRANT SELECT (extra) ON witness_1, fresh TO PUBLIC",
            "GRANT SELECT (extra) ON witness_1 TO PUBLIC GRANTED BY unregistered",
        ])
    if not args.baseline:
        # A known ordinary right is sufficient even if memberships in
        # the data roles are not supplied. An unrelated attribute is open.
        with db.transaction(force_rollback=True):
            db.execute(acl.TABLES + SELECT + AS_READER)
            ctx = dict(tables=[], objectOwners=partial.acl_inventory(db),
                       relationAclColumns=acl.snapshot(db)[1])
            forms, (yes, unknown) = paired(args.binary, path, ctx, COMMANDS[:2])
            require(partial.issue(yes) == "00000" and acl.native(db, forms[0]) == ("00000", image(yes)),
                    "observed column option")
            require(partial.issue(unknown) == "deferred", "unreported data-role membership")
    with db.transaction(force_rollback=True):
        # Two non-actor issuers hold one option each. Their order is not recorded.
        db.execute(acl.TABLES + AS_MEMBER + """
            CREATE ROLE another;
            GRANT another TO local_recipient;
            GRANT SELECT (extra) ON witness_1 TO another WITH GRANT OPTION;
            GRANT UPDATE (extra) ON witness_1 TO witness_1 WITH GRANT OPTION;
        """ + AS_READER)
        owner = authority.inventory(db)
        owner["roles"] += objects.read(db, objects.ROLES.replace("ACTOR", "current_user") +
                                       " WHERE rolname='another'")
        ctx = dict(tables=[], objectOwners=owner, relationAclColumns=acl.snapshot(db)[1])
        deferred(ctx, ["GRANT SELECT (extra), UPDATE (extra) ON witness_1 TO PUBLIC",
                       "GRANT SELECT (witness_1, extra) ON witness_1 TO PUBLIC WITH GRANT OPTION"])
        if not args.baseline:
            # Unambiguous partial mask on the very same input.
            forms, (doc,) = paired(args.binary, path, ctx, [COMMANDS[1]])
            require(partial.issue(doc) == "00000" and doc["columnGrantors"] == [["extra", "witness_1"]]
                    and acl.native(db, forms[0]) == ("00000", image(doc)), "one winning grantor")
    with db.transaction(force_rollback=True):
        db.execute(acl.TABLES + SELECT + AS_READER + PUBLISH + """
            RESET ROLE;
            SET LOCAL ROLE witness_1;
            GRANT SELECT (witness_1) ON public.witness_1 TO PUBLIC;
            RESET ROLE;
        """ + AS_READER)
        ctx = dict(tables=[], objectOwners=authority.inventory(db), relationAclColumns=acl.snapshot(db)[1])
        cmds = ["REVOKE SELECT (witness_1) ON witness_1 FROM witness_1 " + mode
                for mode in ("RESTRICT", "CASCADE")]
        require([acl.native(db, cmd)[0] for cmd in cmds] == ["2BP01", "00000"], "dependent grant")
        deferred(ctx, cmds)


def chain(args, db, path):
    with db.transaction(force_rollback=True):
        db.execute(acl.TABLES + SELECT + INHERIT + AS_READER)
        ctx = dict(tables=[], objectOwners=authority.inventory(db), relationAclColumns=acl.snapshot(db)[1])
        for q in [
            "GRANT SELECT (witness_1), UPDATE (extra) ON witness_1 TO PUBLIC",
            "GRANT SELECT (witness_1) ON witness_1 TO witness_1",
            "GRANT SELECT (witness_1) ON witness_1 TO witness_1 WITH GRANT OPTION",
            "REVOKE GRANT OPTION FOR SELECT (witness_1) ON witness_1 FROM witness_1",
            "REVOKE SELECT (witness_1) ON witness_1 FROM witness_1",
            "REVOKE SELECT (witness_1), UPDATE (extra) ON witness_1 FROM PUBLIC",
        ]:
            forms, (doc,) = paired(args.binary, path, ctx, [q])
            require(partial.issue(doc) == "00000", q)
            require(acl.native(db, forms[0]) == ("00000", image(doc)), ("canonical", q))
            db.execute(q)
            require(image(doc) == acl.snapshot(db), ("next inventory", q))
            ctx["objectOwners"]["objects"] = doc["outputObjectOwners"]
            ctx["relationAclColumns"] = doc["outputRelationAclColumns"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    records, counts, changes = [], Counter(), Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        path = Path(tmp) / "inventory.json"
        for label, setup, calls in groups():
            with db.transaction(force_rollback=True):
                db.execute(setup)
                replay(args, db, path, label, calls, records, counts, changes)
        controls(args, db, path)
        if not args.baseline:
            chain(args, db, path)
    require(objects.digest(records) == REVIEWED, (objects.digest(records), dict(counts), dict(changes)))
    require(counts == EXPECTED and changes == WRITES, (counts, changes))
    print("Column authority", sum(counts.values()), dict(sorted(counts.items())), sum(changes.values()))


if __name__ == "__main__":
    main()
