#!/usr/bin/env python3
"""Compare persistent USERSET enum spellings and deletion of stored defaults on PG16."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_database_role_actions_cli import FULL, owners
from check_initial_database_transitions_cli import local_cluster
from check_partial_privileges_cli import images, issue
from check_postgresql_grammar_cli import require
from check_role_attribute_actions_cli import SEED
from check_role_boolean_settings_cli import check
from check_role_prerequisites_cli import paired
from check_session_actions_cli import catalog, native
from check_session_role_resolution_cli import observe, settings
from check_stock_settings_cli import compare, observe as observe_session

TRANSACTION = ("transaction_deferrable", "transaction_isolation", "transaction_read_only")
ALIASES = ("backslash_quote", "constraint_exclusion", "debug_parallel_query", "synchronous_commit")


def population(db):
    rows = db.execute("""SELECT name, enumvals FROM pg_settings
        WHERE context='user' AND strpos(name,'.')=0 AND vartype<>'bool'
          AND name<>'application_name' AND name<>ALL(%s)
        ORDER BY name COLLATE "C" """, (list(TRANSACTION),)).fetchall()
    enums = {n: labels for n, labels in rows if labels}
    require(len(rows) == 95 and len(enums) == 16 and sum(map(len, enums.values())) == 59, rows)
    reset = [f'ALTER USER CURRENT_ROLE RESET "{name.upper()}"' for name, _ in rows]
    defaults = [f'ALTER ROLE CURRENT_USER SET "{name}" TO DEFAULT' for name, _ in rows]
    literals = [f"""ALTER ROLE CURRENT_USER SET "{name.upper()}" TO '{label.upper()}'"""
                for name, values in enums.items() for label in values]
    aliases = [f"ALTER USER CURRENT_ROLE SET {n} = '{v}'"
               for n in ALIASES for v in ("YeS", "TRUE", "1", "nO", "False", "0")]
    aliases += [f"ALTER USER CURRENT_ROLE SET {n} = '{v}'"
                for n in ("icu_validation_level", "client_min_messages") for v in ("DeBuG", "INFO")]
    bad = [f"ALTER ROLE CURRENT_ROLE SET {n} TO 'invalid_value'" for n in enums]
    bad += [f"ALTER USER CURRENT_ROLE SET {n} TO 'y'" for n in ALIASES]
    return [name for name, _ in rows], reset + defaults + literals + aliases + bad


def boundaries(db, binary, path, inventory, baseline):
    # A role without database ownership must fail before its enum input is read.
    edits = ["ALL", "ALL IN DATABASE postgres", "CURRENT_USER IN DATABASE missing_db"]
    sql = [f"ALTER ROLE {t} SET xmloption TO 'invalid_value'" for t in edits]
    forms, rows = paired(binary, path, inventory, sql)
    for q, form, row, code in zip(sql, forms, rows, ["42501", "42501", "3D000"], strict=True):
        require(native(db, q) == native(db, form) == (code, None) and issue(row) == code, (q, row))
    # An empty login-default catalog gives RESET no row to modify.
    controls = [f"ALTER USER CURRENT_ROLE RESET {name}" for name in TRANSACTION]
    controls += ["ALTER ROLE CURRENT_USER SET xmloption FROM CURRENT", "ALTER USER CURRENT_USER RESET ALL",
                 "ALTER ROLE CURRENT_ROLE RESET log_min_messages", "ALTER ROLE CURRENT_ROLE RESET bogus"]
    _, docs = paired(binary, path, dict(tables=[]), controls)
    from check_role_transitions_cli import previous
    reset = docs[-3]
    require(issue(reset) == "00000" and "roleAction" not in reset and "outputCatalog" not in reset
            and reset["roleTransition"]["additionalRoles"] == []
            and not any(reset["roleTransition"]["edits"].values()), "RESET ALL without stored defaults")
    if baseline:
        docs[-3] = previous(reset)
    else:
        from check_stock_role_settings_cli import stock_controls, stored
        empty = dict(rule="reset", sqlstate="00000", setting=None)
        prior = "b71ce5f2cc81ea5f55d08c24d0bd446c14d8fe9f7314a1d1e6562e31f1c3a9fb"
        docs = stock_controls(binary, path, controls, docs,
                              [empty] * len(TRANSACTION) + [stored("xmloption", "content"), prior, empty, empty])
    require(all(issue(doc) == "deferred" and "roleAction" not in doc for doc in docs), "open setting controls")


def session_cases(args, db, path):
    # The same enum produces a canonical display in a session and a
    # spelling-preserving write in pg_db_role_setting.
    key = "backslash_quote"
    literals = ("safe_encoding", "ON", "off", "YeS", "TRUE", "1", "nO", "False", "0", "y", "invalid")
    sql = [f"SET {key} TO '{v}'" for v in literals] + [f"SET LOCAL {key} TO DEFAULT", f"RESET {key}"]
    left = typed(args.binary, path, sql, dict(tables=[]))
    right = typed(args.binary, path, [r["canonical"] for r in left], dict(tables=[]))
    direct(args.binary, path, [(i, q, r["canonical"]) for i, (q, r) in enumerate(zip(sql, left, strict=True))],
           [r["static"] for r in left])
    seen = []
    for q, a, b in zip(sql, left, right, strict=True):
        form = a["canonical"]
        require((a["ast"], a["static"], form) == (b["ast"], b["static"], b["canonical"]), q)
        result = observe_session(db, key, q)
        require(result == observe_session(db, key, form), ("session", q, form))
        compare(args, db, key, q, a["static"], result, "ROLLBACK")
        seen.append((q, form, result))
    require(Counter(r[0] for _, _, r in seen) == {"00000": 11, "22023": 2}, seen)
    require(digest(seen) == "a99c05048c5634eb3884804c017d2630f6c50c0fa6e4a8089869bba64c1ae84c", digest(seen))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    records, counts = [], Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "roles.json"
        session_cases(args, db, path)
        if not args.baseline:
            from check_stock_role_settings_cli import observe as stock_effect
            empty = dict(rule="reset", sqlstate="00000", setting=None)
            for name in TRANSACTION:
                require(stock_effect(db, f"ALTER USER CURRENT_ROLE RESET {name}") == empty, name)
        db.execute(SEED)
        db.execute("CREATE DATABASE witness_1 OWNER pw_client")
        login = observe(db)
        names, commands = population(db)
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL ROLE pw_client")
            for name in names:
                db.execute(f'ALTER ROLE CURRENT_USER SET "{name}" FROM CURRENT')
            present = catalog(db)[1]["pw_client", None]
            require(set(present) == set(names) | {"enable_indexscan"}, "missing persistent defaults")
            inventory = owners(db)
            boundaries(db, args.binary, path, dict(tables=[], objectOwners=inventory), args.baseline)
            session = dict(tables=[], sessionSettings=settings(db, login))
            snapshots = [("implicit", dict(tables=[])), ("session", session),
                         *images(inventory, direct=True), ("full", db.execute(FULL).fetchone()[0])]
            before = list(db.execute("SELECT name, setting FROM pg_settings ORDER BY name"))
            for key, env in snapshots:
                extra = ["ALTER ROLE CURRENT_USER RESET ALL"] if key == "full" else []
                check(args, db, path, key, env, commands + extra, records, counts)
            owned = [f"ALTER ROLE ALL IN DATABASE witness_1 SET {name} TO '{value}'"
                     for name in ALIASES for value in ("true", "t")]
            check(args, db, path, "owned", dict(tables=[], objectOwners=inventory), owned, records, counts)
            require(before == list(db.execute("SELECT name, setting FROM pg_settings ORDER BY name")),
                    "persistent changes escaped to the session")
    print("Role enum settings", len(records), dict(sorted(counts.items())), digest(records), "session 11 2")
    require(len(records) == 1791 and counts == {"00000": 1667, "22023": 124, "changed": 1667}
            and digest(records) == "ca772dd60e1a530edb75cfc74995123f19b9c97468e3f8d0e3686e8915ba6bb3",
            (counts, digest(records)))


if __name__ == "__main__":
    main()
