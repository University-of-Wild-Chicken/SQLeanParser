#!/usr/bin/env python3
"""Exercise both branches of conditional role removal in isolated PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_roles_cli import check_initial, comparable, eligible, fingerprint, inventory
from check_postgresql_grammar_cli import require
from check_role_creation_effects_cli import DROPS, PRIOR, REVIEWED, drop
from check_role_prerequisites_cli import direct, paired, status
from check_select_dependencies_cli import corpus


def changed():
    rows = corpus()
    return {rows[i]: ("valid", None) for i in DROPS}


def parsed(form):
    # Read the independently pinned SQL spelling, including escaped quotes.
    shape = re.fullmatch(r'DROP (ROLE|GROUP|USER) (IF EXISTS )?"((?:[^"]|"")+)";', form)
    require(shape, ("unexpected DROP spelling", form))
    return shape[3].replace('""', '"'), bool(shape[2])


def inspect(row, name, guarded):
    effect = {"kind": "drop", "name": name, "ifExists": guarded,
              "requiresAny": ["SUPERUSER", "CREATEROLE"],
              "whenAbsent": "unchanged" if guarded else "excluded",
              "whenPresent": {
                  "requires": ["inactive", "notBootstrap", "superuserOrAdminOfNonSuperuser",
                               "ownsNoSchema", "ownsNoDatabase", "noOtherDependencies",
                               "noRemainingGrantsAsGrantor"],
                  "remove": ["role", "membershipAsRoleOrMember", "roleSettings"],
                  "recompute": ["admin", "settableRoles", "databaseCreate", "dropClear"]}}
    require(status(row) == "00000" and row.get("roleEffect") == effect and row["externalConditions"]
            and row["rolePrerequisites"]["kind"] == "role-resolution" and
            not {"outputCatalog", "catalogUnchanged", "roleAction"}.intersection(row), ("effect", name))


def exclusive(db, role, setup, sql, expected):
    """Apply one pinned DROP with its own isolated setup. Check saved role identities on rollback."""
    import psycopg
    with db.transaction(force_rollback=True):
        for command in setup:
            db.execute(command)
        db.execute("SET LOCAL ROLE " + role)
        try:
            db.execute(sql, prepare=True)
        except psycopg.Error as err:
            require(err.sqlstate == expected, (role, sql, expected, err.sqlstate))
            return
        require(expected == "00000", ("unexpected success", role, sql))
        db.execute("RESET ROLE")
        require(not db.execute("SELECT 1 FROM pg_roles WHERE rolname='victim'").fetchone(), "role survived")


def present(db, binary, path, items):
    """Check exact projected successors, including grants and database-specific settings."""
    from psycopg import sql
    for first in range(0, len(items), 12):
        chunk = items[first:first+12]
        with db.transaction(force_rollback=True):
            for name in sorted({parsed(f)[0] for _, _, f in chunk}):
                ident = sql.Identifier(name)
                for command in ("CREATE ROLE {}", "GRANT {} TO drop_reader",
                                "GRANT drop_group TO {}", "ALTER ROLE {} SET enable_seqscan = off",
                                "ALTER ROLE {} IN DATABASE postgres SET enable_hashjoin = off"):
                    db.execute(sql.SQL(command).format(ident))
            snapshot = inventory(db)
            rendered, reports = paired(binary, path, snapshot, [text for _, text, _ in chunk])
            require(rendered == [f for _, _, f in chunk], "rendering changed under full role snapshot")
            for (i, q, form), answer in zip(chunk, reports, strict=True):
                name, _ = parsed(form)
                require(status(answer) == "00000" and answer["catalogUnchanged"] is False, ("full removal", i))
                out = comparable(answer["outputCatalog"])
                require(name not in out["schemaState"]["roles"] and
                        all(name not in (e["role"], e["member"], e["grantor"])
                            for e in out["roleCatalog"]["memberships"]["edges"]) and
                        all(x["role"] != name for x in out["roleCatalog"]["settings"]["rows"]), ("residue", i))
                for text in (q, form):
                    with db.transaction(force_rollback=True):
                        db.execute(text, prepare=True)
                        require(out == inventory(db), ("different native successor", i))
            require(inventory(db) == snapshot, "rollback failed to restore settings or grants")


def cohort(db, args, path):
    texts = corpus()
    sources = [texts[i] for i in DROPS]
    forms, compact = paired(args.binary, path, {"tables": []}, sources)
    items = list(zip(DROPS, sources, forms, strict=True))
    require(fingerprint(items) == REVIEWED[DROPS] and all(eligible(t) for _, q, f in items for t in (q, f)),
            "unreviewed role removals")
    require(Counter(parsed(f)[1] for f in forms) == {False: 230, True: 28}, "guard coverage")
    if args.baseline:
        require(fingerprint(compact) == PRIOR[DROPS], "unexpected prior DROP reports")
    else:
        for f, row in zip(forms, compact, strict=True):
            inspect(row, *parsed(f))
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE drop_reader")
        db.execute("CREATE ROLE drop_group")
        db.execute("CREATE ROLE drop_manager CREATEROLE")
        for i, q, f in items:
            expected = "00000" if parsed(f)[1] else "42704"
            require(drop(db, q, "drop_manager") == drop(db, f, "drop_manager") == expected, ("absent", i))
            require(drop(db, q, "drop_reader") == drop(db, f, "drop_reader") == "42501", ("authority", i))
        present(db, args.binary, path, items)


def controls(db, args, path):
    queries = ["DROP ROLE victim", "DROP USER IF EXISTS victim", "DROP GROUP victim"]
    forms, reports = paired(args.binary, path, {"tables": [], "rawModeVariables": []}, queries)
    actor = "drop_manager"
    base = ["CREATE ROLE drop_manager CREATEROLE", "CREATE ROLE victim", "CREATE ROLE drop_reader"]
    grant = "GRANT victim TO drop_manager WITH ADMIN OPTION"
    for q, f, row in zip(queries, forms, reports, strict=True):
        if not args.baseline:
            inspect(row, *parsed(f))
        for text in (q, f):
            direct(args.binary, path, text, row)
            for role, extra, state in [
                    (actor, [], "42501"), (actor, [grant], "00000"),
                    (actor, [grant, "ALTER ROLE victim SUPERUSER"], "42501"),
                    (actor, [grant, "CREATE SCHEMA owned AUTHORIZATION victim"], "2BP01"),
                    ("sqlean_test", ["GRANT victim TO drop_reader"], "00000"),
                    ("sqlean_test", ["GRANT drop_reader TO victim WITH ADMIN OPTION",
                                     "GRANT drop_reader TO drop_manager GRANTED BY victim"], "2BP01"),
                    ("victim", ["ALTER ROLE victim CREATEROLE"], "55006")]:
                exclusive(db, role, base + extra, text, state)
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE victim")
        db.execute("CREATE SCHEMA owned AUTHORIZATION victim")
        schema = {"tables": [], "schemaState": inventory(db)["schemaState"]}
        more = queries + ["DROP ROLE sqlean_test", "DROP USER IF EXISTS sqlean_test"]
        _, rows = paired(args.binary, path, schema, more)
        for row, reason in zip(rows, ["owns-schema"] * 3 + ["active"] * 2, strict=True):
            if args.baseline:
                require(status(row) == "pending", "prior names-only status")
            else:
                require(status(row) == "excluded" and row.get("roleExclusion") == reason, ("conflict", reason))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "roles.json"
        check_initial(db)
        controls(db, args, path)
        check_initial(db)
        cohort(db, args, path)
        check_initial(db)
    print("PASS PostgreSQL 16.15 role removals, 258 conditional effects and exact full successors,"
          " 230 absent targets, 28 guarded skips, 7 authority and dependency controls per spelling",
          "baseline" if args.baseline else "candidate")


if __name__ == "__main__":
    main()
