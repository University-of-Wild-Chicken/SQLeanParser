#!/usr/bin/env python3
"""PostgreSQL 16.15 role and object privilege checks from partial ownership facts."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

import check_address_production_pairs_cli as objects
import check_object_privilege_pairs_cli as grants
import check_owner_roles_cli as roles
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import ownership_pairs, paired


def images(owner, direct=False):
    """Omit unrelated rename, comment and membership details in each projection."""
    inventory = dict(owners=owner, relations=[], members=[], signatures=[])
    catalog = dict(inventory=inventory, closedNames=owner["closedNames"], casts=[], transforms=[],
                   loCompatPrivileges=False, descriptions=[], membership=[])
    if direct:
        yield "objectOwners", dict(tables=[], objectOwners=owner)
    yield "renameState", dict(tables=[], renameState=inventory)
    yield "catalogObjects", dict(tables=[], catalogObjects=catalog)


def issue(doc):
    status = doc["status"]
    if status != "valid":
        require(not any(k.startswith("output") for k in doc), doc)
    if status == "unsupported":
        return "deferred"
    require(status in ("invalid", "valid") and doc["externalConditions"], doc)
    return "00000" if status == "valid" else doc["diagnostic"]["code"].removeprefix("postgresql.")


def reports(args, path, env, rows):
    sources = [q for _, q, _ in rows]
    forms = [c for _, _, c in rows]
    if args.baseline:
        old_forms, old = paired(args.baseline, path, env, sources)
        require(old_forms == forms and all(issue(d) == "deferred" for d in old), "baseline changed")
    rendered, docs = paired(args.binary, path, env, sources)
    require(rendered == forms, "rendering changed")
    # Exercise both assurance tiers once per outcome in every batch.
    seen = set()
    for (_, q, c), d in zip(rows, docs, strict=True):
        key = issue(d), d.get("catalogUnchanged")
        if key in seen:
            continue
        seen.add(key)
        for text in (q, c):
            objects.checked_report(args.binary, path, text, d)
    return docs


def role_matrix(args, db, path):
    deferred = ownership_pairs(args.binary, path)
    installed = [item for item in deferred if item[0] >= 16913]
    require(len(installed) == 389, len(installed))
    for label, items in (("absent", deferred), ("installed", installed)):
        counts = {key: Counter() for key in ("renameState", "catalogObjects")}
        for start in range(0, len(items), 20):
            group = items[start:start+20]
            with db.transaction(force_rollback=True):
                keys = {n for *_, plan in group for n in roles.names(plan)}
                if label == "installed":
                    keys.clear()
                    for i, (_, _, form, _) in enumerate(group, start):
                        name = form.removeprefix('ALTER ROLE "').removesuffix('";')
                        require(form == f'ALTER ROLE "{name}";', form)
                        stmt = "CREATE ROLE {} SUPERUSER" if i % 3 == 0 else "CREATE ROLE {} NOSUPERUSER"
                        db.execute(sql.SQL(stmt).format(sql.Identifier(name)))
                    db.execute("SET LOCAL ROLE pg_monitor")
                owner = roles.projected(db, keys)["objectOwners"]
                rows = [r[:3] for r in group]
                for field, env in images(owner):
                    results = reports(args, path, env, rows)
                    for (i, q, c), doc in zip(rows, results, strict=True):
                        code = issue(doc)
                        counts[field][code] += 1
                        if code != "deferred":
                            require(code == roles.native(db, q) == roles.native(db, c), (field, i, q, code))
                        if code == "00000":
                            roles.check_success(doc, env, (field, i, q))
        expected = ({"42704": 422, "0LP01": 1, "deferred": 4, "00000": 22} if label == "absent" else
                    {"00000": 259, "42501": 130})
        print("Role projection", label, counts)
        require(all(c == expected for c in counts.values()), counts)


def acl_inventory(db):
    database, actor, session, search, usable, missing = db.execute("""
      SELECT current_database(),current_user,session_user,current_schemas(true),
        ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')),
        NOT EXISTS(SELECT FROM pg_database WHERE datname='witness_1') AND
        NOT EXISTS(SELECT FROM pg_tablespace WHERE spcname='witness_1')""").fetchone()
    require(missing and search == ["pg_catalog", "public"], search)
    closed = objects.CLOSED + [["pg_database", "witness_1"], ["pg_tablespace", "witness_1"]]
    actors = objects.read(db, objects.ACTORS.replace("IN (current_user,", "IN (current_user,session_user,"))
    return dict(database=database, actor=actor, sessionUser=session, roles=actors, searchPath=search,
                usableSchemas=usable, objects=objects.read(db, objects.OBJECTS), closedNames=closed)


def normalized(rows):
    out = deepcopy(rows)
    for row in out:
        if row["acl"] is not None:
            row["acl"].sort(key=lambda g: (g["grantor"], g["grantee"] or "", g["privilege"]))
    return out


def observe(db, statement):
    try:
        with db.transaction(force_rollback=True):
            db.execute(statement, prepare=True)
            return "00000", normalized(objects.read(db, objects.OBJECTS))
    except psycopg.Error as exc:
        return exc.sqlstate, None


# These owner-only revocations were deferred with the exact same ACLs
# before the column action could be carried through the projection.
SELF_REVOCATIONS = {125, 436, 3207, 3208, 3211, 3231, 3232, 3233, 3234, 3235, 3236, 3239,
                    3259, 3260, 3261, 3262}


# With no schema USAGE or CREATE and no wrapper USAGE, even an omitted
# object ACL cannot supply an effective grant option to this actor.
READER_DENIALS = {3187, 3196, 3213, 3223, 3241, 3251, 3294, 3302}


# For these owner commands, the target is known but its expanded ACL
# is absent. Apply the symbolic edit to PostgreSQL's actual ACL.
SYMBOLIC_OWNERS = {3187, 3188, 3196, 3198, 3213, 3214, 3223, 3225,
                   3241, 3242, 3251, 3253, 3294, 3295, 3302, 3304}


def expanded_acl(db):
    registry = grants.REGISTRY.replace("typtype IN ('e','d')", "typtype IN ('e','d','c')")
    registry = registry.replace("datname='witness_1'", "datname='postgres'").replace(
        "spcname='witness_1'", "spcname='pg_default'")
    rows, = db.execute(grants.projection(registry)).fetchone()
    return grants.sorted_state(dict(rows, acl=rows["acl"] or []))["acl"]


def observe_action(db, statement):
    try:
        with db.transaction(force_rollback=True):
            db.execute(statement, prepare=True)
            return "00000", expanded_acl(db)
    except psycopg.Error as exc:
        return exc.sqlstate, None


def apply_action(before, doc):
    require("catalogUnchanged" not in doc and "outputObjectOwners" not in doc, doc)
    action = doc["objectAclAction"]
    edit = action["edit"]
    rows = deepcopy(before)
    for request in action["requests"]:
        require(request["column"] is None and request["grantable"] is False, request)
        prior = [item for item in rows if dict(item, grantable=False) == request]
        require(len(prior) <= 1, (prior, request))
        if "grant" in edit:
            if not prior:
                prior = [deepcopy(request)]
                rows.extend(prior)
            prior[0]["grantable"] |= edit["grant"]["grantOption"]
        elif prior:
            if edit["revoke"]["optionOnly"]:
                prior[0]["grantable"] = False
            else:
                rows.remove(prior[0])
    return grants.sorted_state(dict(objects=[], acl=rows))["acl"]


def compare_acl(args, db, path, rows, label, expected=None):
    owner = acl_inventory(db)
    native = {}
    before = expanded_acl(db) if label == "main" else None
    counts = {}
    for field, env in images(owner, direct=True):
        counts[field] = Counter()
        changed = SELF_REVOCATIONS if label == "main" else (
            SELF_REVOCATIONS | {3212, 3240} if label == "sequence" else set())
        answers = reports(args, path, env, rows)
        for (i, q, c), doc in zip(rows, answers, strict=True):
            code = issue(doc)
            counts[field][code] += 1
            require((i in changed) == ("columnRevocation" in doc), (label, field, i, q))
            if i in changed:
                require(code == "00000" and "catalogUnchanged" not in doc and
                        "outputRelationAclColumns" not in doc, (label, field, i, q, doc))
            if label == "reader" and i in READER_DENIALS:
                require(code == "42501" and doc["refutation"] == "privilege-authority",
                        (label, field, i, q, code))
            if label == "sequence":
                was_missing = i in {3183, 3184, 3209, 3210, 3237, 3238, 3264, 3265}
                require((code == "42703") == was_missing, ("sequence column lookup", field, i, code))
            if expected:
                require(code == expected[q], (label, field, q, code, expected[q]))
            if code == "deferred":
                continue
            symbolic = label == "main" and i in SYMBOLIC_OWNERS
            require(symbolic == ("objectAclAction" in doc), (label, i, q))
            if symbolic:
                if i not in native:
                    native[i] = observe_action(db, q)
                    require(native[i] == observe_action(db, c), (label, i, q, c))
                require((code, apply_action(before, doc)) == native[i], (label, i, field, "symbolic edit"))
                continue
            if i not in native:
                native[i] = observe(db, q)
                require(native[i] == observe(db, c), (label, i, q, c))
            actual, successor = native[i]
            require(code == actual, (label, field, i, q, code, actual))
            if code == "00000":
                require(normalized(doc["outputObjectOwners"]) == successor and
                        doc.get("objectOwnersUnchanged", doc.get("catalogUnchanged", False))
                        == (normalized(owner["objects"]) == successor),
                        (label, field, i, q, "successor"))
            else:
                reason = "privilege-column" if code == "42703" else "privilege-lookup"
                if label == "reader" and i in READER_DENIALS:
                    reason = "privilege-authority"
                require(doc["refutation"] == reason, (label, field, i, q))
    print("ACL projection", label, counts)
    require(all(c == counts["objectOwners"] for c in counts.values()), counts)
    return counts["objectOwners"]


def acl_matrix(args, db, path):
    probes = grants.probes() + grants.probes(True)
    ids = [i for start, end in grants.RANGES for i in range(start, end+1)]
    sqls = [probes[i]["sql"] for i in ids]
    forms, _ = paired(args.binary, path, {"tables": []}, sqls)
    rows = list(zip(ids, sqls, forms, strict=True))
    require(len(rows) == 87 and objects.digest(rows) == grants.REVIEWED, "unreviewed privilege pairs")
    setups = {
        "absent": "",
        "main": grants.SETUP["main"] + ";" + grants.SEED,
        "sequence": grants.SETUP["sequence"] + "; CREATE ROLE witness_1; GRANT USAGE ON witness_1 TO witness_1",
        "reader": grants.SETUP["main"] + "; SET LOCAL ROLE pg_monitor",
    }
    expected = {
        "absent": {"42P01": 47, "42704": 24, "3F000": 12, "3D000": 4},
        "main": {"deferred": 20, "00000": 51, "3D000": 4, "42704": 4, "42809": 8},
        # Eight previously deferred column lists name no sequence attribute.
        "sequence": {"42703": 8, "42704": 24, "00000": 39, "3F000": 12, "3D000": 4},
        "reader": {"deferred": 55, "42501": 16, "3D000": 4, "42704": 4, "42809": 8},
    }
    for label, setup in setups.items():
        with db.transaction(force_rollback=True):
            if setup:
                db.execute(setup)
            counts = compare_acl(args, db, path, rows, label)
            require(counts == expected[label], (label, counts))


def focused(args, db, path):
    examples = {
        "GRANT ALL ON missing TO missing GRANTED BY witness_1": "0A000",
        "GRANT ALL ON missing TO missing GRANTED BY missing": "42704",
        "GRANT ALL ON missing TO PUBLIC GRANTED BY PUBLIC": "42704",
        "GRANT SELECT ON missing.witness_1 TO missing": "3F000",
        "GRANT SELECT ON foreign_db.public.witness_1 TO missing": "0A000",
        "GRANT SELECT ON witness_1, missing TO missing": "42P01",
        "GRANT ALL ON DOMAIN witness_1 TO missing": "42704",
        "GRANT ALL ON SEQUENCE witness_1 TO missing": "42704",
        "GRANT ALL ON SEQUENCE witness_1 TO PUBLIC WITH GRANT OPTION": "42809",
        "GRANT nonsense ON DOMAIN witness_1 TO missing": "42704",
        "GRANT nonsense ON DOMAIN witness_1 TO CURRENT_USER": "42601",
        "REVOKE CONNECT ON witness_1 FROM CURRENT_USER": "0LP01",
        "GRANT SELECT ON ALL TABLES IN SCHEMA witness_1, missing TO missing": "3F000",
        "GRANT SELECT ON witness_1 TO PUBLIC": "00000",
        "GRANT SELECT, UPDATE ON public.witness_1, witness_1 TO witness_1 WITH GRANT OPTION": "00000",
        "GRANT ALL ON witness_1 TO CURRENT_ROLE GRANTED BY SESSION_USER": "00000",
        "GRANT ALL ON witness_1 TO witness_1 WITH GRANT OPTION": "00000",
        "GRANT ALL ON witness_1 TO unregistered": "deferred",
        "GRANT nonsense ON witness_1 TO unregistered, missing": "deferred",
        "GRANT ALL ON unregistered, missing TO missing": "deferred",
        "GRANT ALL ON missing TO CURRENT_ROLE GRANTED BY unregistered": "deferred",
        "GRANT ALL ON pg_temp.missing TO missing": "deferred",
        "REVOKE SELECT ON witness_1 FROM witness_1": "deferred",
        "GRANT SELECT (extra) ON witness_1 TO witness_1": "deferred",
    }
    forms, _ = paired(args.binary, path, {"tables": []}, list(examples))
    rows = list(zip(range(len(examples)), examples, forms, strict=True))
    with db.transaction(force_rollback=True):
        db.execute(grants.SETUP["main"] + ";" + grants.SEED)
        compare_acl(args, db, path, rows, "precedence", examples)
        db.execute("SET LOCAL ROLE pg_monitor")
        checks = {"GRANT ALL ON witness_1.t TO missing": "42501",
                  "GRANT ALL ON ALL TABLES IN SCHEMA witness_1 TO missing": "42501",
                  "GRANT ALL ON missing TO missing GRANTED BY SESSION_USER": "0A000"}
        forms, _ = paired(args.binary, path, {"tables": []}, list(checks))
        rows = list(zip(range(len(checks)), checks, forms, strict=True))
        compare_acl(args, db, path, rows, "restricted", checks)


def guards(args, db, path):
    owner = acl_inventory(db)
    for _, env in images(owner):
        for image in (dict(env, objectOwners=owner), dict(env, rawModeVariables=["x"]),
                      dict(env, extra=[])):
            _, docs = paired(args.binary, path, image, ["ALTER ROLE missing", "GRANT ALL ON missing TO missing"])
            require(all(issue(d) == "deferred" for d in docs), ("conflicting registrations", docs))
    with db.transaction(force_rollback=True):
        db.execute(grants.SETUP["main"])
        owner = acl_inventory(db)
        for _, env in images(owner, direct=True):
            _, docs = paired(args.binary, path, env, ["GRANT ALL ON witness_1 TO CURRENT_ROLE"])
            require(issue(docs[0]) == "deferred", ("unreported ACL", docs))
    for field, env in images(owner):
        damaged = deepcopy(env)
        inv = damaged[field] if field == "renameState" else damaged[field]["inventory"]
        inv["owners"]["roles"].append(inv["owners"]["roles"][0])
        _, docs = paired(args.binary, path, damaged, ["ALTER ROLE missing", "GRANT ALL ON missing TO missing"])
        require(all(issue(d) == "deferred" for d in docs), ("malformed nested inventory", docs))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", required=True)
    p.add_argument("--baseline", type=Path)
    args = p.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.info.server_version == 160015, "expected PG16.15")
        path = Path(tmp) / "inventory.json"
        focused(args, db, path)
        guards(args, db, path)
        acl_matrix(args, db, path)
        role_matrix(args, db, path)


if __name__ == "__main__":
    main()
