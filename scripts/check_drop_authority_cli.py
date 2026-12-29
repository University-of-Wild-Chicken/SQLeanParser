#!/usr/bin/env python3
"""PostgreSQL 16.15 DROP lookup with explicit inheritance and schema ownership."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest, registered
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_drop_lookup_cli import reviewed
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import ROLES
from check_postgresql_grammar_cli import require
from check_removal_production_pairs_cli import FAMILY, SETUPS, observe, read_graph, scalar


# Digest (production ID, static status, native SQLSTATE), including deferred cases.
RESULTS = {
    ('absent', 'creator', 'catalogObjects'): "d47b0ef6770a96322fcc8f51dfadd320e1188cc3a9c8efc5969b8b95f180e2c7",
    ('absent', 'guest', 'catalogObjects'): "6e3a2eff5eac181aceb90207662e9bd49070273ec576a068c4d59589ea6d7c7b",
    ('absent', 'guest', 'renameState'): "6e3a2eff5eac181aceb90207662e9bd49070273ec576a068c4d59589ea6d7c7b",
    ('absent', 'guest', 'objectOwners'): "6e3a2eff5eac181aceb90207662e9bd49070273ec576a068c4d59589ea6d7c7b",
    ('present', 'creator', 'catalogObjects'): "778fd234e04ef3b83e4d35441ec66158db8c10a06dfaf55f8c7f9c0a2f03c4ab",
    ('present', 'guest', 'catalogObjects'): "060d00ecc2946f7687a5dbaeaa7ac1ac7680c73788b7228b0b48b53bc40bf782",
    ('present', 'guest', 'renameState'): "060d00ecc2946f7687a5dbaeaa7ac1ac7680c73788b7228b0b48b53bc40bf782",
    ('present', 'guest', 'objectOwners'): "11973526b645770559b14ae1388b1c3f9e90082a17b68b402722e41a956d4b0b",
    ('overloaded', 'creator', 'catalogObjects'): "2a97b123587fc207ccad74e3b494dbf32db64af04c2b92e74e46ec19454c22f1",
    ('overloaded', 'guest', 'catalogObjects'): "b10bdd989879a25122314bde1fce1d2a2fb3c8165ed5b6249000d7bf2437ff44",
    ('overloaded', 'guest', 'renameState'): "b10bdd989879a25122314bde1fce1d2a2fb3c8165ed5b6249000d7bf2437ff44",
    ('overloaded', 'guest', 'objectOwners'): "22893c11ae3620828ac3a5f9c6122eaf2170d7026f0899d8e2d816570cae5e21",
}


def authority(db, names):
    """Refresh role-sensitive fields after SET ROLE. Never infer schema owner from USAGE."""
    updated = deepcopy(names)
    owners = updated["owners"]
    query = ROLES.replace("ACTOR", "current_user")
    roles = scalar(db, query + " WHERE rolname IN (current_user,session_user,'pg_database_owner','drop_owner')")
    actor, login, schemas, visible = db.execute("""
        SELECT current_user,session_user,current_schemas(true),
               ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE'))
    """).fetchone()
    require(actor == "drop_guest" and login == "sqlean_test" and schemas == ["pg_catalog", "public"], actor)
    owners.update(actor=actor, sessionUser=login, roles=roles, searchPath=schemas, usableSchemas=visible)
    return updated


def addresses(db, names):
    owners = names["owners"]
    descriptions, membership = registered(owners["objects"], names["members"])
    return dict(inventory=names, closedNames=owners["closedNames"], casts=[], transforms=[],
                loCompatPrivileges=scalar(db, "SELECT current_setting('lo_compat_privileges')::boolean"),
                descriptions=scalar(db, descriptions), membership=scalar(db, membership))


def replay(args, path, label, env, pairs, actual, initial):
    left = typed(args.binary, path, [s for _, s, _ in pairs], env)
    right = typed(args.binary, path, [c for _, _, c in pairs], env)
    outcomes = []
    for (i, sql, canonical), a, b in zip(pairs, left, right, strict=True):
        m = a["static"]
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == canonical and m == b["static"],
                ("rendering", label, i, a, b))
        require("outputObjectDropState" not in m and "outputRoutineDropState" not in m,
                ("unexpected graph", label, i, m))
        if args.baseline:
            require(m["status"] == "unsupported", (label, i, m))
            continue
        code, after = actual[i]
        status = m["status"]
        if status == "invalid":
            kind = "routine" if FAMILY[i] == "routineDropState" else "object"
            require(code != "00000" and m["diagnostic"]["code"] == "postgresql." + code
                    and m["refutation"] == kind + "-drop-lookup" and m["externalConditions"],
                    ("refusal", label, i, sql, code, m))
        elif status == "valid":
            field = "resolvedRoutineOids" if FAMILY[i] == "routineDropState" else "resolvedObjectAddresses"
            require(code == "00000" and after == initial and m["catalogUnchanged"] and m["externalConditions"]
                    and m[field] and all(v is None for v in m[field]) and m["removedAddresses"] == [],
                    ("guarded miss", label, i, sql, code, m))
        else:
            require(status == "unsupported", (label, i, sql, m))
        outcomes.append((i, status, code))
        # Exercise both assurance levels for each result family. The
        # declarative replay above checks every row in both spellings.
        if i in {344, 347, 348, 353, 2888, 2897, 2956, 2977, 122, 3537, 3559}:
            for form in (sql, canonical):
                checked_report(args.binary, path, form, m)
    if args.baseline:
        return Counter(unsupported=len(pairs))
    require(digest(outcomes) == RESULTS[label], (label, digest(outcomes)))
    return Counter(s for _, s, _ in outcomes)


def explicit_pairs(args, path):
    from check_call_production_pairs_cli import IDS, authorize
    from check_postgresql_production_pairs_cli import probes

    probes_by_id = probes() + probes(True)
    texts = [probes_by_id[i]["sql"] for i in IDS]
    records = typed(args.binary, path, texts, {"tables": []})
    pairs = list(zip(IDS, texts, [r["canonical"] for r in records], strict=True))
    authorize(pairs)
    drops = [p for p in pairs if p[1].startswith("DROP FUNCTION ")]
    require(len(drops) == 4, drops)
    return drops


def explicit(args, path, env, pairs, actual):
    # These four explicit signatures parse as DropRoutine. They must
    # consult the very same name ledger as a list of DROP targets.
    source = typed(args.binary, path, [q for _, q, _ in pairs], env)
    rendered = typed(args.binary, path, [c for _, _, c in pairs], env)
    counts = Counter()
    for (i, sql, canonical), a, b in zip(pairs, source, rendered, strict=True):
        doc = a["static"]
        require(doc == b["static"] and a["ast"] == b["ast"] and a["canonical"] == canonical, (sql, a, b))
        if args.baseline or actual[i][0] == "00000":
            require(doc["status"] == "unsupported", (sql, doc))
            counts["deferred"] += 1
        else:
            code = actual[i][0]
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code and
                    doc["refutation"] == "routine-drop-lookup", (sql, code, doc))
            counts[code] += 1
        if not args.baseline:
            for form in (sql, canonical):
                checked_report(args.binary, path, form, doc)
    return counts


def privileges(args, path, db):
    """Permission on a table is different from permission on its namespace."""
    commands = [
        "DROP TABLE public.witness_1",
        "DROP TABLE public.witness_1, missing",
        "DROP VIEW IF EXISTS public.witness_1",
        "DROP TRIGGER witness_1 ON witness_1",
        "DROP POLICY witness_1 ON witness_1",
        "DROP RULE witness_1 ON witness_1",
        "DROP FUNCTION witness_1(int)",
        "DROP FUNCTION witness_1(int), missing",
        "DROP STATISTICS witness_1",
    ]
    refused = "42501"
    success = "00000"
    setups = [
        ("", [refused, refused, "42809", refused, refused, refused, refused, refused, refused]),
        ("ALTER SCHEMA public OWNER TO drop_owner",
         [success, "42P01", "42809", refused, refused, refused, success, "42883", success]),
        ("ALTER TABLE public.witness_1 OWNER TO drop_owner",
         [success, "42P01", "42809", success, success, success, refused, refused, refused]),
        ("ALTER FUNCTION public.witness_1(int) OWNER TO drop_owner",
         [refused, refused, "42809", refused, refused, refused, success, "42883", refused]),
    ]
    db.execute("GRANT drop_owner TO drop_guest")
    for change, expected in setups:
        with db.transaction(force_rollback=True):
            db.execute(SETUPS["present"])
            if change:
                db.execute(change)
            state, query, _ = read_graph(db)
            db.execute("SET LOCAL ROLE drop_guest")
            names = authority(db, state["graph"]["names"])
            inherited, = [r for r in names["owners"]["roles"] if r["name"] == "drop_owner"]
            require(inherited["inherited"] and not inherited["superuser"], inherited)
            env = dict(tables=[], rawModeVariables=[], catalogObjects=addresses(db, names))
            rows = typed(args.binary, path, commands, env)
            canonical = typed(args.binary, path, [r["canonical"] for r in rows], env)
            for sql, code, row, b in zip(commands, expected, rows, canonical, strict=True):
                doc = row["static"]
                require(doc == b["static"] and row["ast"] == b["ast"], row)
                # An authorized deletion needs a dependency graph, even when
                # the observed graph in the native fixture permits deletion.
                if code == "00000":
                    require(doc["status"] == "unsupported", (change, sql, doc))
                else:
                    require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code,
                            (change, sql, code, doc))
                for form in (sql, row["canonical"]):
                    require(observe(db, query, form)[0] == code, (change, form, code))
                    checked_report(args.binary, path, form, doc)
            if not change:
                guards(args, path, env)


def guards(args, path, env):
    owner = env["catalogObjects"]["inventory"]["owners"]
    missing = deepcopy(env)
    missing["catalogObjects"]["inventory"]["owners"]["objects"] = [
        o for o in owner["objects"] if o["catalog"] != "pg_namespace" or o["name"] != "public"
    ]
    incomplete = deepcopy(env)
    incomplete["catalogObjects"]["closedNames"] = [k for k in owner["closedNames"] if k != ["pg_proc", "missing"]]
    unrelated = deepcopy(env)
    unrelated["catalogObjects"]["descriptions"] *= 2
    blocked = deepcopy(env)
    blocked["catalogObjects"]["inventory"]["owners"]["searchPath"].insert(0, "pg_temp")
    for variant in (missing, incomplete, unrelated, blocked, dict(env, objectOwners=owner)):
        rows = typed(args.binary, path, ["DROP TABLE public.witness_1", "DROP FUNCTION witness_1(int)"], variant)
        require(all(r["static"]["status"] == "unsupported" for r in rows), rows)


def transactions(args, path, db):
    from check_postgresql_production_pairs_cli import probes
    from check_removal_production_pairs_cli import CONCURRENT_CONFLICT
    from check_session_role_resolution_cli import native, observe as login_state, settings

    corpus = probes() + probes(True)
    cases = [(i, corpus[i]["sql"]) for i, kind in FAMILY.items()
             if i < len(corpus) and kind == "objectDropState" and "CONCURRENTLY" in corpus[i]["sql"]]
    require(len(cases) == 8, cases)  # The enclosing production set is pinned by reviewed().
    login = login_state(db)
    for mode, code in (("READ WRITE", "25001"), ("READ ONLY", "25006")):
        with db.transaction(force_rollback=True):
            db.execute("SET TRANSACTION " + mode)
            image = settings(db, login)
            env = dict(tables=[], sessionSettings=image)
            results = typed(args.binary, path, [sql for _, sql in cases], env)
            rendered = typed(args.binary, path, [row["canonical"] for row in results], env)
            for (i, sql), row, b in zip(cases, results, rendered, strict=True):
                doc = row["static"]
                require(row["ast"] == b["ast"] and doc == b["static"], (sql, row, b))
                if args.baseline and code == "25001":
                    expected = "object_drop.impossible" if i in CONCURRENT_CONFLICT else "object_drop.catalog"
                    require(doc["diagnostic"]["code"] == expected, (sql, doc))
                    continue
                rule = "concurrent-index-transaction" if code == "25001" else "transaction-read-only"
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code
                        and doc["refutation"] == rule, (sql, doc))
                for form in (sql, row["canonical"]):
                    require(native(db, form) == code, (mode, form))
                    checked_report(args.binary, path, form, doc)
            if code == "25001":
                incomplete = deepcopy(image)
                incomplete["entries"] = [e for e in image["entries"] if e["name"] != "transaction_read_only"]
                for variant in (incomplete, dict(image, phase="failed"), dict(image, recovery=True),
                                dict(image, authenticated="absent")):
                    row, = typed(args.binary, path, ["DROP INDEX CONCURRENTLY witness_1"],
                                 dict(tables=[], sessionSettings=variant))
                    require(row["static"]["status"] == "unsupported", row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    totals, signatures = Counter(), Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        pairs = reviewed(args.binary, path)
        legacy = explicit_pairs(args, path)
        db.execute("CREATE ROLE drop_guest; CREATE ROLE drop_owner")
        for label, setup in SETUPS.items():
            with db.transaction(force_rollback=True):
                if setup:
                    db.execute(setup)
                state, query, initial = read_graph(db)
                names = state["graph"]["names"]
                for who in ("creator", "guest"):
                    if who == "guest":
                        db.execute("SET LOCAL ROLE drop_guest")
                        names = authority(db, names)
                    actual = {}
                    if not args.baseline:
                        for i, s, c in pairs + legacy:
                            actual[i] = observe(db, query, s)
                            require(actual[i] == observe(db, query, c), ("native rendering", label, i, s))
                    for key, value in [("catalogObjects", addresses(db, names)), ("renameState", names),
                                       ("objectOwners", names["owners"])]:
                        env = {"tables": [], key: value}
                        signatures.update(explicit(args, path, env, legacy, actual))
                        if key != "catalogObjects" and who == "creator":
                            continue
                        totals.update(replay(args, path, (label, who, key), env, pairs, actual, initial))
        if args.baseline:
            require(totals == {"unsupported": 1800}, totals)
            require(signatures == {"deferred": 72}, signatures)
        else:
            require(totals == {"invalid": 1323, "valid": 333, "unsupported": 144}, totals)
            require(signatures == {"deferred": 6, "42501": 6, "42809": 18, "42883": 42}, signatures)
            privileges(args, path, db)
        transactions(args, path, db)
    print("DROP authority across 150 pairs and 12 contexts", totals, "four explicit signatures", signatures)


if __name__ == "__main__":
    main()
