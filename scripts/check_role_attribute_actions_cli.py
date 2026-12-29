#!/usr/bin/env python3
"""Compare password presence and planner defaults on PostgreSQL 16.15 NOLOGIN roles."""

import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_database_role_actions_cli import FULL
from check_initial_database_transitions_cli import local_cluster
from check_owner_actions_cli import apply
from check_owner_roles_cli import projected
from check_partial_privileges_cli import images, issue
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired
from check_session_actions_cli import catalog, effect, native
from check_session_role_resolution_cli import observe, settings

REVIEWED = "fbab18d4eb2839cef59ec569c7c2e7539fc221b47fc3e69843ee25f12a19721c"
EXPECTED = {"cases": 568, "changed": 284, "clear": 200}
PLANNER_REVIEWED = "1048d2b313ceb11054b48804b8349641ec544422d02ac511b653c87f30eefb4e"
PLANNER_EXPECTED = {"00000": 271, "changed": 217, "22023": 18}
ACTORS = ("pw_client", "pw_creator", "pw_admin")
SEED = """
CREATE ROLE pw_client NOLOGIN;
CREATE ROLE pw_creator NOLOGIN CREATEROLE;
CREATE ROLE pw_admin NOLOGIN SUPERUSER;
CREATE ROLE pw_peer NOLOGIN;
GRANT pw_peer TO pw_client;
ALTER ROLE pw_client SET enable_indexscan TO off;
"""


def cases(actor, implicit):
    targets = [("ROLE CURRENT_USER", actor), ("USER CURRENT_ROLE", actor)]
    if not implicit:
        targets.append(("ROLE " + actor, actor))
        if actor == "pw_admin":
            targets.append(("USER pw_peer", "pw_peer"))
    for ref, target in targets:
        for prefix in ("PASSWORD", "ENCRYPTED PASSWORD"):
            for value in ("", "example", "sample''text"):
                yield f"ALTER {ref} {prefix} '{value}'", target, not value
    if not implicit and actor != "pw_admin":
        yield f"ALTER ROLE {actor} PASSWORD NULL", actor, True


def check(args, db, path, key, env, actor, records, totals):
    implicit = key == "implicit"
    before = catalog(db)
    items = list(cases(actor, implicit))
    forms, docs = paired(args.binary, path, env, [q for q, _, _ in items])
    seen = set()
    for (q, target, free), form, doc in zip(items, forms, docs, strict=True):
        expected = deepcopy(before)
        flags, limit, prior = before[0][target]
        expected[0][target] = flags, limit, free
        for text in (q, form):
            state, after = native(db, text)
            require(state == "00000" and after == expected, (key, actor, q, state))
        records.append((key, actor, target, q, form, prior, free))
        totals["cases"] += 1
        totals["changed"] += prior != free
        totals["clear"] += free
        if args.baseline:
            require(issue(doc) == "deferred" and doc["diagnostic"]["code"] == "role.catalog",
                    ("baseline", actor, key, q, doc.get("diagnostic")))
            continue
        expected_action = ({"kind": "clearOwnPassword" if free else "setOwnPassword"} if implicit else
                           {"kind": "clearPassword" if free else "setPassword", "role": target})
        require(issue(doc) == "00000" and doc.get("roleAction") == expected_action and
                "outputCatalog" not in doc and "catalogUnchanged" not in doc and
                all(token not in json.dumps(doc) for token in ("example", "sample")),
                ("password action", actor, key, q, doc))
        if free not in seen:
            for text in (q, form):
                checked_report(args.binary, path, text, doc)
            seen.add(free)
    require(before == catalog(db), "role change escaped rollback")


def controls(args, db, path, login):
    with db.transaction(force_rollback=True):
        db.execute("SET TRANSACTION READ ONLY")
        db.execute("SET LOCAL ROLE pw_client")
        env = dict(tables=[], sessionSettings=settings(db, login))
        query = "ALTER ROLE CURRENT_USER PASSWORD 'example'"
        (form,), (doc,) = paired(args.binary, path, env, [query])
        require(doc["refutation"] == "transaction-read-only" and "roleAction" not in doc and
                issue(doc) == native(db, query)[0] == native(db, form)[0] == "25006", "read-only")
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL ROLE pw_client")
        env = dict(tables=[], sessionSettings=settings(db, login))
        for schema in (dict(tables=[]), env, projected(db, [])):
            queries = [
                "ALTER ROLE SESSION_USER PASSWORD 'example'",
                'ALTER USER "current_role" PASSWORD NULL',
                "ALTER ROLE pw_peer PASSWORD 'example'",
                "ALTER ROLE unknown_role PASSWORD 'example'",
                "ALTER ROLE CURRENT_USER PASSWORD 'SCRAM-SHA-256$sample'",
                "ALTER USER CURRENT_ROLE ENCRYPTED PASSWORD 'md5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'",
                "ALTER USER CURRENT_ROLE PASSWORD 'example' LOGIN",
            ]
            _, docs = paired(args.binary, path, schema, queries)
            if schema == {"tables": []}:
                from check_stock_role_settings_cli import stock_controls
                for i, role in enumerate(("current_role", "pw_peer", "unknown_role"), 1):
                    report = docs[i]
                    effect = report["roleTransition"]
                    require(issue(report) == "00000" and effect["additionalRoles"] == [role] and
                            effect["kind"] == ("role-catalog" if i == 1 else "registration") and
                            not any(effect["edits"].values()) and "example" not in json.dumps(report)
                            and "roleAction" not in report and "outputCatalog" not in report,
                            ("conditional attribute change", i))
                for i in (0, 6):
                    report = docs[i]
                    target, = [r for r in report["outputRoleRegistration"]["roleCatalog"]["entries"]
                               if r["name"] == "sqlean_test"]
                    require(issue(report) == "00000" and report["standaloneDDL"]["rule"] == "registration"
                            and "passwordFree" not in target and "example" not in json.dumps(report),
                            ("projected credential", i))
                credential = dict(rule="credential", sqlstate="00000", setting=None)
                require("SCRAM-SHA-256$sample" not in json.dumps(docs[4])
                        and "md5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" not in json.dumps(docs[5]),
                        "credential leaked in role report")
                docs = stock_controls(args.binary, path, queries, docs, [
                    "2cfa4cc39b86ecd4b1b51dea77d9dcb06dcec16d2ae6e84e4980c72344698dd9",
                    "9931ae42cd28fa2f860bdfaff9fb8cfe899246e8dced69689c17b294391a1a9d",
                    "5e5e1c8288cc717c47c85c943b3cb37a6d71a0956bd53795e86b815b6a177f9f",
                    "7ff659c3c686fbdf64d77c37a313556fe7c8479bafc80771fb7c938d579ef45a",
                    credential, credential,
                    "04226ab996cfa81da4396daa879743df6337f353b5dcae23bbf820ff0854d896"])
            require(all(issue(doc) == "deferred" and "roleAction" not in doc for doc in docs),
                    "insufficient evidence")
        _, docs = paired(args.binary, path, env, [
            "ALTER ROLE CURRENT_USER PASSWORD 'example' PASSWORD NULL",
            "ALTER ROLE CURRENT_USER UNENCRYPTED PASSWORD 'example'",
        ])
        require(all(doc["status"] == "invalid" and "roleAction" not in doc for doc in docs)
                and [doc["diagnostic"]["code"] for doc in docs] == ["postgresql.42601", "postgresql.0A000"],
                "attribute error precedence")


def planner(args, db, path, login):
    switches = [r[0] for r in db.execute("""
        SELECT name FROM pg_settings WHERE context='user' AND vartype='bool' AND left(name,7)='enable_'
        AND name NOT IN ('enable_seqscan','enable_indexscan','enable_hashjoin') ORDER BY name""")]
    require(len(switches) == 18, switches)
    queries = [query for name in switches for query in (
        f"ALTER ROLE CURRENT_ROLE SET {name} TO 'YeS'",
        f'ALTER ROLE CURRENT_ROLE SET "{name.upper()}" = OFF',
        f"ALTER USER CURRENT_USER SET {name} TO 1",
        f"ALTER ROLE CURRENT_USER SET {name} TO DEFAULT",
        f"ALTER USER CURRENT_ROLE RESET {name}")]
    extra = [f"ALTER USER CURRENT_ROLE SET {name} TO 'o'" for name in switches]
    extra.append("ALTER ROLE CURRENT_USER RESET ALL")
    records, totals = [], Counter()
    with db.transaction(force_rollback=True):
        for name in switches:
            db.execute(f"ALTER ROLE pw_client SET {name} = off")
        db.execute("SET LOCAL ROLE pw_client")
        before = catalog(db)
        session = dict(tables=[], sessionSettings=settings(db, login))
        full = db.execute(FULL).fetchone()[0]
        for key, env in [("implicit", dict(tables=[])), ("session", session), ("full", full)]:
            items = queries + extra if key == "full" else queries
            forms, docs = paired(args.binary, path, env, items)
            seen = set()
            for q, form, doc in zip(items, forms, docs, strict=True):
                state, after = native(db, q)
                require((state, after) == native(db, form), ("planner canonical result", q))
                changed = after is not None and after != before
                records.append((key, q, form, state, changed))
                totals[state] += 1
                totals["changed"] += changed
                if args.baseline:
                    reason = "role.catalog" if key != "full" else (
                        "role.reset_all" if q.endswith("RESET ALL") else "guc_name")
                    require(issue(doc) == "deferred" and doc["diagnostic"]["code"] == reason,
                            ("planner baseline", key, q))
                    continue
                if state != "00000":
                    require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state
                            and "outputCatalog" not in doc and "roleAction" not in doc, ("planner error", q, doc))
                elif key == "full":
                    output = doc["outputCatalog"]
                    expected = deepcopy(env)
                    rows = output["roleCatalog"]["settings"]["rows"]
                    actual = {(r["role"], r["database"]): {v["name"]: v["value"] for v in r["values"]}
                              for r in rows}
                    expected["roleCatalog"]["settings"]["rows"] = rows
                    require(issue(doc) == state and after == (before[0], actual, before[2]) and
                            output == expected and doc["catalogUnchanged"] is (not changed), ("planner result", q))
                else:
                    action = doc["roleAction"]
                    require(issue(doc) == state and "catalogUnchanged" not in doc and "outputCatalog" not in doc
                            and action["kind"] == ("ownSettings" if key == "implicit" else "settings")
                            and apply(before, effect(action, "pw_client")) == after, ("planner projection", key, q))
                if state not in seen:
                    for text in (q, form):
                        checked_report(args.binary, path, text, doc)
                    seen.add(state)
        require(catalog(db) == before, "planner defaults escaped rollback")
    require(totals == PLANNER_EXPECTED and digest(records) == PLANNER_REVIEWED, (totals, digest(records)))
    print("Role planner actions", len(records), dict(sorted(totals.items())), digest(records))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    records, totals = [], Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "roles.json"
        db.execute(SEED)
        login = observe(db)
        if not args.baseline:
            controls(args, db, path, login)
        for seeded in (False, True):
            for actor in ACTORS:
                with db.transaction(force_rollback=True):
                    if seeded:
                        for target in (actor, "pw_peer"):
                            db.execute(f"ALTER ROLE {target} PASSWORD 'initial'")
                    db.execute("SET LOCAL ROLE " + actor)
                    owners = projected(db, [])["objectOwners"]
                    rows = [("implicit", dict(tables=[])),
                            ("session", dict(tables=[], sessionSettings=settings(db, login))),
                            *images(owners, direct=True)]
                    for key, env in rows:
                        check(args, db, path, key, env, actor, records, totals)
        require(db.execute("SELECT bool_and(rolpassword IS NULL) FROM pg_authid").fetchone()[0],
                "password escaped rollback")
        planner(args, db, path, login)
    require(totals == EXPECTED and digest(records) == REVIEWED, (totals, digest(records)))
    print("Role password actions", dict(sorted(totals.items())), digest(records))


if __name__ == "__main__":
    main()
