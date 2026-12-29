#!/usr/bin/env python3
"""Check conditional role creation and exclusions in an isolated PostgreSQL 16.15 cluster."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_roles_cli import check_initial, eligible, fingerprint, inventory
from check_postgresql_grammar_cli import require
from check_role_ddl_cli import FLAG_SQL
from check_role_prerequisites_cli import direct, paired, status
from check_select_dependencies_cli import corpus

# Sorted upstream slices, as pinned by corpus(). No literal options, member lists or scripts.
CREATES = (
    3734, 3735, 3737, *range(4515, 4519), 4520, 4521, *range(4523, 4526), 4530, 4531, 4533, 4534,
    *range(4536, 4543), *range(4544, 4559), *range(4561, 4569), *range(4570, 4574), *range(4575, 4584),
    *range(4585, 4588), 4590, 4591, 4594, 4595, *range(4597, 4600), *range(4614, 4623), *range(4627, 4663),
    4664, 4665, *range(4667, 4671), *range(4672, 4699), *range(4700, 4707), 7941, 7942,
    *range(7944, 7999), *range(27085, 27094), *range(28913, 28917))
DROPS = (
    *range(8984, 8989), *range(9193, 9202), *range(9204, 9217), *range(9218, 9245), *range(9246, 9295),
    *range(9296, 9301), *range(9302, 9318), *range(9319, 9343), *range(9344, 9369), *range(9370, 9375),
    *range(10324, 10330), *range(10368, 10428), *range(29491, 29501), *range(29930, 29934))
REVIEWED = {
    CREATES: "e84a7b50c9069bf853232b2cfe45ae7e79772693b3a1ee93e12c609f3d3d3af5",
    DROPS: "7659f7e17309a782f0d24d628bb41d98cc537d1f28d845ad68e00c20b2192d9d"}
PRIOR = {
    CREATES: "816d4ec8107071859278fdd4fa3e8f0fc8dad5c332a197ef3c11f7248ac97ff0",
    DROPS: "15802ccbda572e7a82bf8f76b5c864788a05f04ec1a70676594155ec84279215"}
ACTORS = {
    "sqlean_test": ["SUPERUSER"],
    "plain_probe": [],
    "limited_probe": ["CREATEROLE"],
    "grant_probe": ["CREATEROLE", "CREATEDB", "REPLICATION", "BYPASSRLS"]}


def changed():
    texts = corpus()
    reserved = {'CREATE ROLE "pg_abc";', 'CREATE ROLE "pg_abcdef";',
                'CREATE ROLE pg_abc;', 'CREATE ROLE pg_abcdef;'}
    require(reserved <= {texts[i] for i in CREATES}, "reserved role coverage")
    return {texts[i]: ("invalid", "role.no_transition") if texts[i] in reserved else ("valid", None)
            for i in CREATES}


def effect(name, flags):
    creator = (["SUPERUSER"] if "SUPERUSER" in flags else
               ["CREATEROLE"] + [f for f in ("CREATEDB", "REPLICATION", "BYPASSRLS") if f in flags])
    return {"kind": "create", "name": name, "flags": flags, "passwordFree": True,
            "connectionLimit": -1, "validUntil": None, "requiresAbsent": True,
            "creatorFlagsOrSuperuser": creator}


def creation(db, sql, actor):
    import psycopg
    with db.transaction(force_rollback=True):
        if actor == "grant_probe":
            db.execute("SET LOCAL createrole_self_grant = 'inherit,set'")
        before = {row[0] for row in db.execute("SELECT rolname FROM pg_roles")}
        db.execute("SET LOCAL ROLE " + actor)
        try:
            db.execute(sql, prepare=True)
        except psycopg.Error as err:
            return err.sqlstate, None
        db.execute("RESET ROLE")
        name, = {row[0] for row in db.execute("SELECT rolname FROM pg_roles")} - before
        flags, free, limit, expiry = db.execute(
            f"SELECT {FLAG_SQL},rolpassword IS NULL,rolconnlimit,rolvaliduntil FROM pg_authid WHERE rolname=%s",
            (name,)).fetchone()
        require((free, limit, expiry) == (True, -1, None), ("initial attributes", sql))
        grants = db.execute("""
            SELECT pg_get_userbyid(member),pg_get_userbyid(grantor),admin_option,inherit_option,set_option
            FROM pg_auth_members WHERE roleid=(SELECT oid FROM pg_roles WHERE rolname=%s)
            ORDER BY admin_option DESC""", (name,)).fetchall()
        expected = [] if actor == "sqlean_test" else [(actor, "sqlean_test", True, False, False)]
        if actor == "grant_probe":
            expected.append((actor, actor, False, True, True))
        require(grants == expected, ("automatic memberships", sql, actor, grants))
        try:
            db.execute(sql, prepare=True)
        except psycopg.errors.DuplicateObject:
            return "00000", effect(name, flags)
        raise AssertionError(("duplicate creation", sql))


def drop(db, sql, actor):
    import psycopg
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL ROLE " + actor)
        try:
            db.execute(sql, prepare=True)
        except psycopg.Error as err:
            return err.sqlstate
        return "00000"


def check_creates(db, pairs, reports, baseline):
    expected = changed()
    for (i, sql, form), row in zip(pairs, reports, strict=True):
        first, projection = creation(db, sql, "sqlean_test")
        reserved = expected[sql][0] == "invalid"
        require(first == ("42939" if reserved else "00000"), ("bootstrap role", i, first))
        require((first, projection) == creation(db, form, "sqlean_test"), ("canonical role", i))
        if not baseline:
            require(not {"outputCatalog", "catalogUnchanged", "roleAction"}.intersection(row), ("invented state", i))
            if reserved:
                require(status(row) == "excluded" and row.get("roleExclusion") == "reserved", ("reserved", i))
            else:
                require(status(row) == "00000" and row.get("roleEffect") == projection and
                        row["rolePrerequisites"]["kind"] == "role-resolution" and row["externalConditions"],
                        ("conditional effect", i, row.get("roleEffect"), projection))
        for actor, flags in list(ACTORS.items())[1:]:
            allowed = "CREATEROLE" in flags if reserved else set(projection["creatorFlagsOrSuperuser"]) <= set(flags)
            result = (first, projection) if allowed else ("42501", None)
            require(creation(db, sql, actor) == creation(db, form, actor) == result, ("creator", i, actor, result))


def cohort(db, args, path):
    texts = corpus()
    check_initial(db)
    names = {"tables": [], "schemaState": inventory(db)["schemaState"]}
    with db.transaction(force_rollback=True):
        for actor, flags in list(ACTORS.items())[1:]:
            db.execute("CREATE ROLE " + actor + " " + " ".join(flags))
        for ids in (CREATES, DROPS):
            sources = [texts[i] for i in ids]
            forms, rows = paired(args.binary, path, {"tables": []}, sources)
            pairs = list(zip(ids, sources, forms, strict=True))
            require(fingerprint(pairs) == REVIEWED[ids] and all(eligible(t) for _, q, f in pairs for t in (q, f)),
                    "unreviewed role commands")
            if args.baseline or (ids == DROPS and args.before_removal):
                require(fingerprint(rows) == PRIOR[ids] and all(status(r) == "pending" for r in rows),
                        "unexpected compact role decisions")
            if ids == CREATES:
                check_creates(db, pairs, rows, args.baseline)
                continue
            if not args.baseline and not args.before_removal:
                for form, row in zip(forms, rows, strict=True):
                    require(status(row) == "00000" and row["roleEffect"]["kind"] == "drop"
                            and row["roleEffect"]["ifExists"] == (" IF EXISTS " in form)
                            and "outputCatalog" not in row and "catalogUnchanged" not in row,
                            ("conditional DROP", form))
            rendered, named = paired(args.binary, path, names, sources)
            require(rendered == forms, "role rendering changed with schemaState")
            counts = Counter()
            for (i, q, form), row in zip(pairs, named, strict=True):
                state = drop(db, q, "sqlean_test")
                counts[state] += 1
                require(drop(db, form, "sqlean_test") == state and
                        drop(db, q, "plain_probe") == drop(db, form, "plain_probe") == "42501", ("drop", i))
                if args.baseline or state == "00000":
                    require(status(row) == "pending", ("guarded or prior drop", i))
                else:
                    require(status(row) == "excluded" and row.get("roleExclusion") == "missing", ("drop", i))
            require(counts == {"42704": 230, "00000": 28}, ("drop states", counts))
    check_initial(db)


def controls(db, binary, path, before_removal):
    cases = ["CREATE USER reader NOINHERIT", "CREATE ROLE pg_reserved", "CREATE ROLE sqlean_test",
             "DROP GROUP reader", "DROP ROLE IF EXISTS reader", "CREATE ROLE reader LOGIN NOLOGIN"]
    names = {"tables": [], "schemaState": inventory(db)["schemaState"]}
    removal = "pending" if before_removal else "00000"
    for env, expected in [
            ({"tables": []}, ["00000", "excluded", "00000", removal, removal, "42601"]),
            (names, ["pending", "excluded", "excluded", "excluded", "pending", "42601"])]:
        forms, rows = paired(binary, path, env, cases)
        require([status(r) for r in rows] == expected, ("role controls", [status(r) for r in rows]))
        if env == names:
            require(rows[2].get("roleExclusion") == "duplicate", "known duplicate")
        else:
            require(rows[0]["roleEffect"] == effect("reader", ["LOGIN"]), "CREATE USER defaults")
        for q, f, row in zip(cases, forms, rows, strict=True):
            for text in (q, f):
                direct(binary, path, text, row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--before-removal", action="store_true", help="Check the preceding creation-only parser")
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "roles.json"
        cohort(db, args, path)
        if not args.baseline:
            controls(db, args.binary, path, args.before_removal)
    print("PASS 224 role creations under four actors, 230 unguarded and 28 guarded drops under two actors, "
          "source and canonical forms, PostgreSQL 16.15 rollback", "baseline" if args.baseline else "candidate")


if __name__ == "__main__":
    main()
