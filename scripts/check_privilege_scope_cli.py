#!/usr/bin/env python3
"""Compare PostgreSQL 16.15 schema expansions, ACL defaults and language trust."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

import check_address_production_pairs_cli as objects
import check_object_privilege_pairs_cli as grants
import check_owner_acl_transitions_cli as acl
import check_partial_privileges_cli as partial
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import catalog_row
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired


# Close individual names separately from the contents of the two schemas.
NAMES = " IN ('witness_1','fresh','missing')"
RELATIONS = "(relname" + NAMES + " OR relnamespace IN (SELECT oid FROM pg_namespace WHERE nspname IN ('witness_1','fresh')))"
ROWS = [
    catalog_row("pg_class", "relname", "relowner", RELATIONS, ns="relnamespace", acl="relacl", kind="relkind"),
    catalog_row("pg_type", "typname", "typowner", "typname" + NAMES, ns="typnamespace", **objects.FIELDS["pg_type"]),
    catalog_row("pg_language", "lanname", "lanowner", "lanname" + NAMES, acl="lanacl"),
    catalog_row("pg_foreign_server", "srvname", "srvowner", "srvname" + NAMES, acl="srvacl"),
    catalog_row("pg_namespace", "nspname", "nspowner", "nspname" + NAMES, acl="nspacl"),
]
REGISTRY = "SELECT json_agg(obj ORDER BY obj->>'catalog',(obj->>'oid')::bigint) FROM (" + " UNION ALL ".join(ROWS) + ") r"
COLUMNS = acl.COLUMNS.replace("c.relname IN ('witness_1','fresh')", RELATIONS)
LANGUAGES = "SELECT coalesce(json_agg(json_build_array(oid::bigint,lanpltrusted) ORDER BY oid),'[]') FROM pg_language WHERE lanname" + NAMES
SCHEMAS = """
SELECT coalesce(json_agg(json_build_array(nspname,ARRAY(SELECT oid::bigint FROM pg_class
    WHERE relnamespace=n.oid ORDER BY oid)) ORDER BY nspname),'[]')
FROM pg_namespace n WHERE nspname IN ('witness_1','fresh')"""

# Original IDs in the partial-ownership inventory. Owner column edits
# already work with relationAclColumns alone and are excluded here.
OWNER = [3194, 3199, 3200, 3220, 3226, 3227, 3248, 3254, 3255, 3301, 3305, 3306]
COLUMNS_ONLY = [3183, 3184, 3209, 3210, 3237, 3238, 3264, 3265]
READER = [107, 125, 436, 3181, 3182, 3185, 3188, 3194, 3198, 3204, 3205, 3206, 3207, 3208,
          3211, 3214, 3220, 3225, 3231, 3232, 3233, 3234, 3235, 3236, 3239, 3242, 3248, 3253,
          3259, 3260, 3261, 3262, 3263, 3291, 3292, 3295, 3301, 3304, *range(3310, 3319)]
BASE = grants.SETUP["main"] + ";"
EXTRA = BASE + """
CREATE SCHEMA fresh;
CREATE TABLE witness_1.p(x int) PARTITION BY RANGE (x);
CREATE TABLE witness_1.p1 PARTITION OF witness_1.p DEFAULT;
CREATE INDEX idx ON witness_1.t(x);
CREATE VIEW witness_1.v AS SELECT x FROM witness_1.t;
CREATE MATERIALIZED VIEW witness_1.mv AS SELECT x FROM witness_1.t;
CREATE FOREIGN TABLE witness_1.ft (x int) SERVER witness_1;
CREATE TABLE fresh.t (x int);
CREATE SEQUENCE fresh.seq;
CREATE TYPE fresh.composite AS (x int);
"""
SEED = """
GRANT SELECT ON ALL TABLES IN SCHEMA witness_1 TO witness_1 WITH GRANT OPTION;
GRANT USAGE ON ALL SEQUENCES IN SCHEMA witness_1 TO witness_1 WITH GRANT OPTION;
GRANT ALL (x) ON witness_1.t,witness_1.v,fresh.t TO witness_1;
GRANT SELECT (xmin) ON witness_1.p TO PUBLIC;
GRANT SELECT (last_value) ON witness_1.seq TO witness_1;
GRANT UPDATE ON ALL TABLES IN SCHEMA fresh TO PUBLIC;
"""
LANG = BASE + "CREATE LANGUAGE fresh HANDLER plpgsql_call_handler;"
LANG_SEED = """
REVOKE USAGE ON LANGUAGE witness_1 FROM PUBLIC;
REVOKE USAGE ON TYPE witness_1 FROM PUBLIC;
GRANT USAGE ON FOREIGN SERVER witness_1 TO pg_monitor;
"""
REVIEWED = "a6ef311c9168d7bf9831d7bf067a0e5ea9af26e36d0be72028442d7d6999b92d"
EXPECTED = {"00000": 438, "42501": 222, "0LP01": 72, "42809": 54, "42703": 21}
WRITES = {"multi": 126, "seeded": 123, "language-owner": 45, "owner": 36, "language-reader": 30, "reader": 24}


def groups():
    probes = grants.probes() + grants.probes(True)
    for label, setup, ids, columns in [("owner", BASE + grants.SEED, OWNER, True),
                                      ("reader", BASE + "SET LOCAL ROLE pg_monitor", READER, False),
                                      ("reader-attributes", BASE + "SET LOCAL ROLE pg_monitor", COLUMNS_ONLY, True)]:
        yield label, setup, [probes[i]["sql"] for i in ids], columns
    for label, setup in [("multi", EXTRA), ("seeded", EXTRA + SEED)]:
        edits = []
        for kind in ("TABLES", "SEQUENCES"):
            for ns in ("witness_1", "fresh, witness_1", "witness_1, witness_1"):
                target = "ALL " + kind + " IN SCHEMA " + ns
                edits += [
                    f"GRANT SELECT ON {target} TO witness_1, PUBLIC",
                    f"GRANT ALL ON {target} TO witness_1 WITH GRANT OPTION",
                    f"GRANT ALL ON {target} TO PUBLIC WITH GRANT OPTION",
                    f"REVOKE GRANT OPTION FOR SELECT ON {target} FROM witness_1 RESTRICT",
                    f"REVOKE SELECT ON {target} FROM witness_1 CASCADE",
                    f"REVOKE ALL ON {target} FROM PUBLIC",
                    f"REVOKE ALL ON {target} FROM CURRENT_USER",
                ]
                if kind == "TABLES":
                    edits += [
                        f"GRANT ALL (x) ON {target} TO PUBLIC",
                        f"GRANT INSERT, SELECT (x) ON {target} TO witness_1",
                        f"REVOKE SELECT (x) ON {target} FROM witness_1",
                        f"GRANT SELECT (absent) ON {target} TO PUBLIC",
                        f"GRANT DELETE (x) ON {target} TO PUBLIC",
                    ]
        yield label, setup, edits, True
    yield "no-access", EXTRA + "GRANT USAGE ON SCHEMA witness_1 TO pg_monitor; SET LOCAL ROLE pg_monitor", [
        f"{action} ON ALL {kind} IN SCHEMA witness_1 {recipient}"
        for kind in ("TABLES", "SEQUENCES")
        for action, recipient in [("GRANT ALL", "TO PUBLIC WITH GRANT OPTION"),
                                  ("GRANT SELECT", "TO witness_1"),
                                  ("REVOKE SELECT", "FROM CURRENT_ROLE"),
                                  ("REVOKE GRANT OPTION FOR ALL", "FROM witness_1")]
    ] + ["GRANT SELECT (absent) ON ALL TABLES IN SCHEMA witness_1 TO PUBLIC",
         "GRANT UPDATE (x) ON ALL TABLES IN SCHEMA witness_1 TO witness_1"], True
    yield "empty", BASE + "CREATE SCHEMA fresh", [
        f"{action} ON ALL {kind} IN SCHEMA fresh {recipient}"
        for kind in ("SEQUENCES", "TABLES")
        for action, recipient in [("GRANT ALL", "TO PUBLIC WITH GRANT OPTION"),
                                  ("REVOKE ALL", "FROM CURRENT_USER"),
                                  ("GRANT SELECT", "TO witness_1")]], False
    commands = [
        f"{action} ON {target} {recipient}"
        for target in ("LANGUAGE witness_1", "LANGUAGE fresh", "TYPE public.witness_1", "FOREIGN SERVER witness_1")
        for action, recipient in [("GRANT USAGE", "TO witness_1 WITH GRANT OPTION"),
                                  ("GRANT USAGE", "TO PUBLIC WITH GRANT OPTION"),
                                  ("GRANT ALL", "TO PUBLIC"), ("REVOKE USAGE", "FROM PUBLIC"),
                                  ("REVOKE ALL", "FROM witness_1 CASCADE"),
                                  ("REVOKE GRANT OPTION FOR USAGE", "FROM CURRENT_USER")]
    ]
    yield "language-owner", LANG, commands, False
    yield "language-reader", LANG + "SET LOCAL ROLE pg_monitor", commands, False
    yield "restricted", LANG + LANG_SEED + "SET LOCAL ROLE pg_monitor", commands, False


def snapshot(db, columns):
    rows = partial.normalized(objects.read(db, REGISTRY))
    scope = dict(relationSchemas=objects.read(db, SCHEMAS), languages=objects.read(db, LANGUAGES),
                 defaults=[[r["catalog"], r["oid"]] for r in rows if r["acl"] is None and
                           r["catalog"] != "pg_namespace" and (r["catalog"] != "pg_class" or
                           (not columns and r["kind"] in ("r", "v", "m", "p", "f", "S")))])
    attrs = acl.column_rows(objects.read(db, COLUMNS)) if columns else None
    return rows, scope, attrs


def inventory(db, before):
    owners = partial.acl_inventory(db)
    owners["objects"] = before[0]
    owners["closedNames"] = [k for k in owners["closedNames"] if k[0] in
                            {"pg_authid", "pg_namespace", "pg_language", "pg_class", "pg_type", "pg_foreign_server"}
                            and k[1] in {"witness_1", "fresh", "missing"}]
    return owners


def native(db, command, columns):
    try:
        with db.transaction(force_rollback=True):
            db.execute(command, prepare=True)
            return "00000", snapshot(db, columns)
    except psycopg.Error as err:
        return err.sqlstate, None


def actual(doc):
    attrs = doc.get("outputRelationAclColumns")
    return (partial.normalized(doc["outputObjectOwners"]), doc["outputPrivilegeScope"],
            acl.column_rows(attrs) if attrs is not None else None)


def replay(args, db, path, label, calls, columns, counts, changes, records):
    before = snapshot(db, columns)
    owner = inventory(db, before)
    forms, _ = paired(args.binary, path, {"tables": []}, calls)
    observations = [native(db, q, columns) for q in calls]
    require(observations == [native(db, form, columns) for form in forms], label)
    records.append([label, list(zip(calls, forms, [code for code, _ in observations], strict=True))])
    for key, ctx in partial.images(owner, direct=True):
        if columns:
            ctx["relationAclColumns"] = before[2]
        if label in ("owner", "reader", "reader-attributes"):
            _, bare = paired(args.binary, path, ctx, calls)
            if label == "reader-attributes" and not args.baseline:
                require([partial.issue(d) for d in bare] == [state for state, _ in observations] ==
                        ["42501"] * len(calls), (key, "column grants without scope"))
                require(all(d["refutation"] == "column-authority" for d in bare), key)
            else:
                require(all(partial.issue(d) == "deferred" for d in bare), (label, key, "scope facts needed"))
        ctx["privilegeScope"] = before[1]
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
                require(doc["refutation"] == "privilege-scope", (label, key, q))
            else:
                require(actual(doc) == after, (label, key, q, "successor"))
                require(doc.get("catalogUnchanged", False) == (after == before), (label, key, q, "unchanged"))
            bucket = (state, after == before)
            if bucket not in checked:
                for text in (q, form):
                    objects.checked_report(args.binary, path, text, doc)
                checked.add(bucket)


def controls(args, db, path):
    def deferred(ctx, cmds):
        _, reports = paired(args.binary, path, ctx, cmds)
        require(all(partial.issue(r) == "deferred" for r in reports), ("incomplete or mixed facts", cmds))

    tables = "GRANT ALL ON ALL TABLES IN SCHEMA witness_1 TO witness_1"
    language = "GRANT USAGE ON LANGUAGE witness_1 TO CURRENT_ROLE"
    with db.transaction(force_rollback=True):
        db.execute(LANG)
        before = snapshot(db, True)
        ctx = dict(tables=[], objectOwners=inventory(db, before), privilegeScope=before[1],
                   relationAclColumns=before[2])
        for field, cmd in [("languages", language), ("defaults", language), ("relationSchemas", tables)]:
            damaged = deepcopy(ctx)
            damaged["privilegeScope"][field] = []
            deferred(damaged, [cmd])
            doubled = deepcopy(ctx)
            doubled["privilegeScope"][field] *= 2
            deferred(doubled, [cmd])
        mismatch = deepcopy(ctx)
        mismatch["privilegeScope"]["relationSchemas"][0][1].pop()
        deferred(mismatch, [tables])
        unknown = deepcopy(ctx)
        unknown["privilegeScope"]["languages"].append([1, True])
        deferred(unknown, [language])
        conflicting = deepcopy(ctx)
        conflicting["privilegeScope"]["defaults"].append(["pg_type", 1])
        deferred(conflicting, [language])
        deferred(dict(ctx, extra=[]), [tables, language])
        deferred(dict(ctx, rawModeVariables=["x"]), [tables, language])
        deferred(dict(ctx, renameState={}), [tables, language])
        deferred(dict(ctx, relationAclColumns=[]), [
            "REVOKE SELECT ON ALL TABLES IN SCHEMA witness_1 FROM PUBLIC",
            "GRANT SELECT (x) ON ALL TABLES IN SCHEMA witness_1 TO PUBLIC"])
        deferred(ctx, ["GRANT USAGE ON LANGUAGE witness_1, fresh TO witness_1",
                       "GRANT ALL ON ALL TABLES IN SCHEMA unobserved TO witness_1"])
        db.execute("GRANT USAGE ON LANGUAGE witness_1 TO witness_1")
        explicit = snapshot(db, True)
        deferred(dict(ctx, objectOwners=inventory(db, explicit)), [language])
        if not args.baseline:
            precedence = ["GRANT ALL ON LANGUAGE fresh TO missing",
                          "GRANT ALL ON LANGUAGE fresh, missing TO CURRENT_ROLE",
                          "GRANT SELECT ON LANGUAGE fresh TO PUBLIC",
                          "GRANT ALL ON LANGUAGE fresh TO PUBLIC WITH GRANT OPTION",
                          "GRANT ALL ON ALL TABLES IN SCHEMA witness_1, missing TO missing",
                          "GRANT SELECT (missing) ON ALL TABLES IN SCHEMA witness_1 TO missing"]
            ctx["privilegeScope"] = explicit[1]
            ctx["objectOwners"] = inventory(db, explicit)
            forms, docs = paired(args.binary, path, ctx, precedence)
            for q, form, doc in zip(precedence, forms, docs, strict=True):
                require(partial.issue(doc) == native(db, q, True)[0] == native(db, form, True)[0],
                        ("lookup priority", q, doc))
    with db.transaction(force_rollback=True):
        db.execute(EXTRA + "GRANT USAGE ON SCHEMA witness_1 TO pg_monitor;"
                   "GRANT SELECT ON witness_1.t TO pg_monitor; SET LOCAL ROLE pg_monitor")
        before = snapshot(db, True)
        ctx = dict(tables=[], objectOwners=inventory(db, before), privilegeScope=before[1],
                   relationAclColumns=before[2])
        # Scan order is unknown and one of the relations grants ordinary access.
        deferred(ctx, [tables])
    with db.transaction(force_rollback=True):
        db.execute(EXTRA + "ALTER TABLE witness_1.t RENAME COLUMN x TO other")
        before = snapshot(db, True)
        ctx = dict(tables=[], objectOwners=inventory(db, before), privilegeScope=before[1],
                   relationAclColumns=before[2])
        deferred(ctx, ["GRANT SELECT (x) ON ALL TABLES IN SCHEMA witness_1 TO PUBLIC WITH GRANT OPTION"])


def chain(args, db, path):
    """Feed each physical successor to the next command without refreshing it from the server."""
    with db.transaction(force_rollback=True):
        db.execute(BASE)
        before = snapshot(db, True)
        ctx = dict(tables=[], objectOwners=inventory(db, before), privilegeScope=before[1],
                   relationAclColumns=before[2])
        for q in [
            "GRANT SELECT (x) ON ALL TABLES IN SCHEMA witness_1 TO witness_1 WITH GRANT OPTION",
            "GRANT ALL ON ALL SEQUENCES IN SCHEMA witness_1 TO witness_1",
            "GRANT SELECT ON ALL TABLES IN SCHEMA witness_1 TO witness_1",
            "REVOKE SELECT ON ALL TABLES IN SCHEMA witness_1 FROM witness_1",
            "GRANT USAGE ON FOREIGN SERVER witness_1 TO witness_1",
            "REVOKE USAGE ON FOREIGN SERVER witness_1 FROM witness_1",
            "REVOKE USAGE ON LANGUAGE witness_1 FROM PUBLIC",
            "GRANT USAGE ON LANGUAGE witness_1 TO witness_1",
            "GRANT ALL ON TYPE witness_1 TO witness_1",
            "REVOKE ALL ON TYPE witness_1 FROM PUBLIC",
        ]:
            forms, (doc,) = paired(args.binary, path, ctx, [q])
            require(partial.issue(doc) == "00000", ("transition", q))
            require(native(db, forms[0], True) == ("00000", actual(doc)), ("canonical successor", q))
            db.execute(q)
            require(actual(doc) == snapshot(db, True), ("chained ACL", q))
            ctx["objectOwners"]["objects"] = doc["outputObjectOwners"]
            ctx["privilegeScope"] = doc["outputPrivilegeScope"]
            ctx["relationAclColumns"] = doc["outputRelationAclColumns"]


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
                db.execute(setup)
                replay(args, db, path, label, calls, columns, counts, changes, records)
        controls(args, db, path)
        if not args.baseline:
            chain(args, db, path)
    require(objects.digest(records) == REVIEWED, "unreviewed scope command or outcome")
    require(counts == EXPECTED and changes == WRITES, (counts, changes))
    print("Privilege scope", sum(counts.values()), dict(sorted(counts.items())), sum(changes.values()))


if __name__ == "__main__":
    main()
