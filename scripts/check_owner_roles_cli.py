#!/usr/bin/env python3
"""Compare role resolution using pg_authid closure in an existing object-owner inventory."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from psycopg import sql

from check_address_production_pairs_cli import checked_report, read
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import ROLES
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import ownership_pairs, paired
from check_session_role_resolution_cli import native


def names(item):
    if isinstance(item, dict):
        if item.get("kind") == "named":
            yield item["name"]
        else:
            for child in item.values():
                yield from names(child)


def projected(db, keys):
    database, actor, session = db.execute("SELECT current_database(),current_user,session_user").fetchone()
    roles = read(db, ROLES.replace("ACTOR", "current_user"))
    return dict(tables=[], objectOwners=dict(
        database=database, actor=actor, sessionUser=session, roles=roles, objects=[],
        searchPath=[], usableSchemas=[], closedNames=[["pg_authid", k] for k in sorted(keys)]))


def check_success(doc, env, text):
    require(doc["status"] == "valid", (text, doc))
    effect = doc.get("roleAction")
    if effect is None or effect["kind"] == "unchanged":
        require(doc["catalogUnchanged"] and doc["outputCatalog"] == env, (text, doc))
    else:
        # check_owner_actions_cli.py applies the action to the hidden
        # pg_authid and pg_db_role_setting rows and checks the successor.
        require(effect["kind"] in ("settings", "flags", "connectionLimit", "clearPassword", "create")
                and "catalogUnchanged" not in doc and "outputCatalog" not in doc, (text, doc))


def compare(args, db, path, items, env):
    counts = Counter()
    forms, answers = paired(args.binary, path, env, [q for q, _ in items])
    for (q, canonical), form, doc in zip(items, forms, answers, strict=True):
        require(form == canonical, (q, form))
        if args.baseline:
            require(doc["status"] == "unsupported", (q, doc))
            counts["deferred"] += 1
            continue
        if doc["status"] == "unsupported":
            require("outputCatalog" not in doc, doc)
            counts["deferred"] += 1
            continue
        for text in (q, form):
            checked_report(args.binary, path, text, doc)
            state = native(db, text)
            if state == "00000":
                check_success(doc, env, text)
            else:
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state
                        and "outputCatalog" not in doc, (text, state, doc))
        counts[state] += 1
    return counts


def generated(args, db, path):
    deferred = ownership_pairs(args.binary, path)
    # Initially all explicitly written names in the resolution plans are absent.
    first = Counter()
    for start in range(0, len(deferred), 20):
        group = deferred[start:start+20]
        targets = {n for *_,contract in group for n in names(contract)}
        env = projected(db, targets)
        first.update(compare(args, db, path, [(q,k) for _,q,k,_ in group], env))
    # Install the 389 contextual keyword targets in small groups, mixing
    # ordinary and superuser roles. This time only positive facts are needed.
    second = Counter()
    contextual = [(q,k) for i,q,k,_ in deferred if i >= 16913]
    require(len(contextual) == 389, len(contextual))
    for start in range(0, len(contextual), 20):
        with db.transaction(force_rollback=True):
            group = contextual[start:start+20]
            for i, (_, form) in enumerate(group, start):
                name = form.removeprefix('ALTER ROLE "').removesuffix('";')
                require(form == f'ALTER ROLE "{name}";', form)
                command = "CREATE ROLE {} SUPERUSER" if i % 3 == 0 else "CREATE ROLE {} NOSUPERUSER"
                db.execute(sql.SQL(command).format(sql.Identifier(name)))
            db.execute("SET LOCAL ROLE pg_monitor")
            second.update(compare(args, db, path, group, projected(db, [])))
    print("Role inventory before and after target installation", first, second)
    if not args.baseline:
        require(first == {"42704": 422, "0LP01": 1, "deferred": 4, "00000": 22}, first)
        require(second == {"00000": 259, "42501": 130}, second)


def guards(args, db, path):
    env = projected(db, [])
    wrong = deepcopy(env)
    wrong["objectOwners"]["closedNames"] = [["pg_type","missing"]]
    repeated = deepcopy(env)
    repeated["objectOwners"]["roles"].append(repeated["objectOwners"]["roles"][0])
    for image in [env, wrong, repeated, dict(env, extra=[]), dict(env, rawModeVariables=["x"])]:
        _, reports = paired(args.binary, path, image, [
            "ALTER ROLE missing", "ALTER USER missing INHERIT", "GRANT missing TO CURRENT_ROLE"])
        require(all(d["status"] == "unsupported" and "outputCatalog" not in d for d in reports), reports)
    env = projected(db, ["absent"])
    _, reports = paired(args.binary, path, env, [
        "GRANT absent TO unknown", "GRANT absent TO CURRENT_ROLE GRANTED BY unknown",
        "ALTER ROLE SESSION_USER SUPERUSER", "DROP ROLE absent"])
    require(all(d["status"] == "unsupported" and "outputCatalog" not in d for d in reports[:-1]), reports)
    require(reports[-1]["status"] == "invalid" and reports[-1]["diagnostic"]["code"] == "postgresql.42704"
            and reports[-1]["refutation"] == "role-action", reports[-1])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.info.server_version == 160015, "expected PG16.15")
        path = Path(tmp) / "roles.json"
        generated(args, db, path)
        if not args.baseline:
            guards(args, db, path)


if __name__ == "__main__":
    main()
