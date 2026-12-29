#!/usr/bin/env python3
"""Persistent USERSET Booleans under six independent role catalog projections."""

import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_database_role_actions_cli import FULL, owners
from check_initial_database_transitions_cli import local_cluster
from check_owner_actions_cli import apply
from check_partial_privileges_cli import images, issue
from check_postgresql_grammar_cli import require
from check_role_attribute_actions_cli import SEED
from check_role_prerequisites_cli import paired, status
from check_session_actions_cli import catalog, effect, native
from check_session_role_resolution_cli import observe, settings


def check(args, db, path, key, env, commands, records, counts):
    before = catalog(db)
    forms, docs = paired(args.binary, path, env, commands)
    seen = set()
    for q, form, doc in zip(commands, forms, docs, strict=True):
        state, after = native(db, q)
        require((state, after) == native(db, form), ("canonical result", q))
        changed = after is not None and before != after
        records.append((key, q, form, state, changed))
        counts[state] += 1
        counts["changed"] += changed
        if args.baseline:
            reason = "role.catalog" if key != "full" else (
                "role.reset_all" if q.endswith("RESET ALL") else
                "role.parameter" if " SET NAMES " in q else "guc_name")
            require(issue(doc) == "deferred" and doc["diagnostic"]["code"] == reason,
                    ("expected prior deferral", key, q, doc.get("diagnostic")))
            continue
        require((status(doc) if key == "full" else issue(doc)) == state,
                (key, q, state, doc.get("diagnostic")))
        if after is None:
            require("roleAction" not in doc and "outputCatalog" not in doc, (key, q))
        elif key == "full":
            output = doc["outputCatalog"]
            expected = deepcopy(env)
            rows = output["roleCatalog"]["settings"]["rows"]
            actual = {(r["role"], r["database"]): {v["name"]: v["value"] for v in r["values"]}
                      for r in rows}
            expected["roleCatalog"]["settings"]["rows"] = rows
            require(len(rows) == len(actual) and after == (before[0], actual, before[2])
                    and output == expected and doc["catalogUnchanged"] is (not changed), (key, q))
        else:
            action = doc["roleAction"]
            require(action["kind"] == ("ownSettings" if key == "implicit" else "settings")
                    and "outputCatalog" not in doc and "catalogUnchanged" not in doc
                    and apply(before, effect(action, "pw_client")) == after, (key, q, action))
        if state not in seen:
            for text in (q, form):
                checked_report(args.binary, path, text, doc)
            seen.add(state)
    require(catalog(db) == before, "role settings escaped rollback")


def controls(args, db, path, inventory):
    # Closed missing database and ALL authority are resolved before GUC validation.
    bad = "SET jit TO 'o'"
    queries = [f"ALTER ROLE {target} {bad}" for target in
               ("ALL", "CURRENT_USER IN DATABASE missing_db", "ALL IN DATABASE postgres")]
    forms, docs = paired(args.binary, path, inventory, queries)
    for q, form, doc, expected in zip(queries, forms, docs, ("42501", "3D000", "42501"), strict=True):
        require(native(db, q) == native(db, form) == (expected, None) and issue(doc) == expected,
                (q, doc.get("diagnostic")))
    open_cases = [f"ALTER USER CURRENT_ROLE {edit}" for edit in (
        "SET transaction_read_only TO ON", "SET transaction_deferrable TO OFF",
        "SET default_with_oids TO ON", "SET jit FROM CURRENT", "RESET ALL")]
    _, docs = paired(args.binary, path, dict(tables=[]), open_cases)
    from check_role_transitions_cli import previous
    reset = docs[-1]
    require(issue(reset) == "00000" and "roleAction" not in reset and "outputCatalog" not in reset
            and reset["roleTransition"]["additionalRoles"] == []
            and not any(reset["roleTransition"]["edits"].values()), "RESET ALL without stored defaults")
    docs[-1] = previous(reset)
    require(all(issue(doc) == "deferred" for doc in docs), "insufficient role evidence")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    records, counts = [], Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "roles.json"
        db.execute(SEED)
        db.execute("CREATE DATABASE witness_1 OWNER pw_client")
        login = observe(db)
        names = [n for n, in db.execute("""
            SELECT name FROM pg_settings WHERE context='user' AND vartype='bool'
            AND strpos(name,'.')=0 AND name NOT IN ('transaction_read_only','transaction_deferrable')
            ORDER BY name COLLATE "C" """)]
        additional = [n for n in names if not n.startswith("enable_")]
        require(len(additional) == 22 and len(names) == 43, names)
        cases = [q for name in additional for q in (
            f"ALTER ROLE CURRENT_ROLE SET {name} TO 'YeS'",
            f'ALTER ROLE CURRENT_ROLE SET "{name.upper()}" = OFF',
            f"ALTER USER CURRENT_USER SET {name} TO 1",
            f"ALTER ROLE CURRENT_USER SET {name} TO DEFAULT",
            f"ALTER USER CURRENT_ROLE RESET {name}",
            f"ALTER USER CURRENT_ROLE SET {name} TO 'o'")]
        rejected = [f"ALTER ROLE CURRENT_USER SET {n} TO 'o'" for n in names if n.startswith("enable_")]
        with db.transaction(force_rollback=True):
            for name in additional:
                db.execute(f"ALTER ROLE pw_client SET {name} = off")
            db.execute("SET LOCAL ROLE pw_client")
            inventory = owners(db)
            if not args.baseline:
                controls(args, db, path, dict(tables=[], objectOwners=inventory))
            session = dict(tables=[], sessionSettings=settings(db, login))
            snapshots = [("implicit", dict(tables=[])), ("session", session),
                         *images(inventory, direct=True), ("full", db.execute(FULL).fetchone()[0])]
            before = list(db.execute("SELECT name, setting FROM pg_settings ORDER BY name"))
            for key, env in snapshots:
                extra = ["ALTER ROLE CURRENT_USER RESET ALL"] if key == "full" else rejected
                check(args, db, path, key, env, cases + extra, records, counts)
            connected = [f"ALTER USER CURRENT_ROLE IN DATABASE postgres SET {n} TO 'o'" for n in names]
            check(args, db, path, "connected", dict(tables=[], currentDatabase="postgres"),
                  connected, records, counts)
            owned = [f"ALTER ROLE ALL IN DATABASE witness_1 SET {n} TO '{v}'"
                     for n in additional for v in ("Of", "o")]
            check(args, db, path, "owned", dict(tables=[], objectOwners=inventory), owned, records, counts)
            require(before == list(db.execute("SELECT name, setting FROM pg_settings ORDER BY name")),
                    "persistent edit changed live settings")
    print("Role Boolean defaults", len(records), dict(sorted(counts.items())), digest(records))
    require(len(records) == 985 and counts == {"00000": 683, "22023": 302, "changed": 551}
            and digest(records) == "c27ced2632fd8a1088af2e52b22aca69b902440d302e4718eb2ea5d755a12852",
            (counts, digest(records)))


if __name__ == "__main__":
    main()
