#!/usr/bin/env python3
"""Compare symbolic default ACL actions with PostgreSQL 16.15 catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg
from psycopg import sql

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_create_schema_cli import STATE
from check_default_privilege_pairs_cli import IDS, NAMED, REVIEWED, SEED, SHAPE
from check_default_privileges_cli import PROFILE, TEMPLATES
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import EMPTY, probes
from check_vendored_postgresql_cli import collect

MIXED = """
CREATE ROLE m_editor;
CREATE ROLE m_reader;
CREATE SCHEMA witness_1;
ALTER DEFAULT PRIVILEGES GRANT USAGE ON TYPES TO m_reader;
SET LOCAL ROLE m_editor;
ALTER DEFAULT PRIVILEGES REVOKE ALL ON TYPES FROM PUBLIC, CURRENT_USER;
ALTER DEFAULT PRIVILEGES REVOKE EXECUTE ON ROUTINES FROM PUBLIC;
ALTER DEFAULT PRIVILEGES REVOKE SELECT,INSERT ON TABLES FROM CURRENT_ROLE;
ALTER DEFAULT PRIVILEGES GRANT UPDATE ON TABLES TO m_reader WITH GRANT OPTION;
ALTER DEFAULT PRIVILEGES IN SCHEMA witness_1 GRANT USAGE ON SEQUENCES TO PUBLIC;
"""
EXAMPLES = [
    "IN SCHEMA witness_1, witness_1 GRANT USAGE ON SEQUENCES TO m_reader, PUBLIC",
    "FOR ROLE m_editor GRANT CREATE, USAGE ON SCHEMAS TO m_reader WITH GRANT OPTION",
    "FOR ROLE CURRENT_USER, m_editor REVOKE GRANT OPTION FOR UPDATE ON TABLES FROM m_reader",
    "REVOKE ALL ON TYPES FROM m_reader",
    "GRANT RULE ON TABLES TO CURRENT_USER",
    "GRANT UPDATE, UPDATE ON TABLES TO CURRENT_ROLE, SESSION_USER",
    "IN SCHEMA missing GRANT ALL ON TABLES TO unknown_role",
    "IN SCHEMA missing GRANT SELECT ON TABLES TO PUBLIC WITH GRANT OPTION",
    "IN SCHEMA witness_1 GRANT ALL ON SCHEMAS TO PUBLIC",
    "GRANT SELECT ON TABLES TO PUBLIC WITH GRANT OPTION",
    "FOR ROLE unknown_role IN SCHEMA missing GRANT ALL ON TABLES TO CURRENT_USER",
    "REVOKE ALL ON TABLES FROM missing",
]
MASKS = dict(tables="select insert update delete truncate references trigger",
             sequences="usage select update", schemas="usage create", routines="execute", types="usage")


def view(db):
    data = db.execute(TEMPLATES).fetchone()[0]
    rows = {}
    for row in data["rows"]:
        k = row["key"]
        key = k["owner"], k["schema"] or "", k["kind"]
        acl = {(a["grantee"] or "", a["privilege"]): a["grantable"] for a in row["acl"]}
        require(key not in rows and len(acl) == len(row["acl"]), "duplicate ACL slot")
        rows[key] = acl
    # pg_shdepend omits dependencies on pinned bootstrap roles.
    deps = db.execute("""
        SELECT DISTINCT r.rolname FROM pg_shdepend d JOIN pg_roles r ON d.refobjid=r.oid
        WHERE d.classid='pg_default_acl'::regclass AND d.refclassid='pg_authid'::regclass
        AND d.dbid=(SELECT oid FROM pg_database WHERE datname=current_database())
    """).fetchall()
    expected = {n for (owner, _, _), acl in rows.items() for n in [owner, *(g for g, _ in acl)]
                if n.startswith(("m_", "regress_"))}
    require(expected == {n for n, in deps if n.startswith(("m_", "regress_"))}, "template dependencies")
    return rows


def native(db, statement):
    try:
        with db.transaction(force_rollback=True):
            db.execute(statement, prepare=True)
            return "00000", view(db)
    except psycopg.Error as exc:
        return exc.sqlstate, None


def apply(before, ctx, action):
    def resolve(ref):
        if isinstance(ref, dict):
            return ref["name"]
        return {"public": "", "current": ctx["currentUser"], "session": ctx["sessionUser"]}[ref]

    rows = deepcopy(before)
    kind, edit = action["kind"], action["edit"]
    for principal in action["owners"]:
        owner = resolve(principal)
        require(owner == ctx["currentUser"], action)
        for namespace in action["schemas"]:
            key = owner, namespace or "", kind
            # An absent global row and an explicit empty row differ.
            default = {}
            if namespace is None:
                default = {(owner, name): False for name in MASKS[kind].split()}
                if kind in ("routines", "types"):
                    default["", MASKS[kind]] = False
            acl = rows.get(key, default.copy())
            for grantee in action["grantees"]:
                for name in action["privileges"]:
                    slot = resolve(grantee), name
                    if edit["operation"] == "grant":
                        acl[slot] = acl.get(slot, False) or edit["grantOption"]
                    elif edit["optionOnly"]:
                        if slot in acl:
                            acl[slot] = False
                    else:
                        acl.pop(slot, None)
            if acl == default:
                rows.pop(key, None)
            else:
                rows[key] = acl
    return rows


def expected_action(cmd):
    def principal(ref):
        if isinstance(ref, dict):
            return ref["named"]
        return {"currentRole": "current", "currentUser": "current",
                "sessionUser": "session", "publicRole": "public"}[ref]

    owners, schemas = ["current"], [None]
    for clause in cmd["scopes"]:
        if "roles" in clause:
            owners = list(map(principal, clause["roles"]["names"]))
        else:
            schemas = clause["schemas"]["names"]
    operation, options = next(iter(cmd["edit"].items()))
    privs = cmd["privileges"]
    rights = MASKS[cmd["kind"]].split() if "all" in privs else [
        item["name"] for item in privs["listed"]["privileges"] if item["name"] != "rule"]
    return dict(owners=owners, schemas=schemas, kind=cmd["kind"], edit=dict(options, operation=operation),
                privileges=rights, grantees=list(map(principal, cmd["grantees"])))


def reports(args, path, image, items):
    left = typed(args.binary, path, [q for _, q in items], image)
    pairs = [(i, q, a["canonical"]) for (i, q), a in zip(items, left, strict=True)]
    right = typed(args.binary, path, [c for _, _, c in pairs], image)
    require(all(all(a[k] == b[k] for k in ("ast", "canonical", "static"))
                for a, b in zip(left, right, strict=True)), "template round trip")
    docs = [a["static"] for a in left]
    for item, doc in zip(left, docs, strict=True):
        if doc["status"] == "valid":
            expected = expected_action(item["ast"]["defaultPrivileges"]["command"])
            require(doc["defaultPrivilegeAction"] == expected, ("symbolic action", item))
    direct(args.binary, path, pairs, docs)
    return pairs, docs


def deferred(doc):
    require(doc["profile"] == PROFILE and doc["status"] == "unsupported" and doc["evidence"] == "none"
            and doc["diagnostic"]["code"] == "default_privileges.catalog"
            and "defaultPrivilegeAction" not in doc and "outputCatalog" not in doc, doc)


def compare(args, label, db, items, docs, records):
    ctx = db.execute(STATE).fetchone()[0]
    before = view(db)
    for (i, q, form), doc in zip(items, docs, strict=True):
        state, after = native(db, q)
        require((state, after) == native(db, form), (i, q, form, state))
        observed = None if after is None else sorted((k, sorted(v.items())) for k, v in after.items())
        records.append([label, i, q, form, state, after is not None and after != before, digest(observed)])
        if args.baseline:
            deferred(doc)
            continue
        require(doc["profile"] == PROFILE and doc["assurance"] == "declarative"
                and doc.get("externalConditions") and "outputCatalog" not in doc
                and "catalogUnchanged" not in doc and "outputSequenceState" not in doc, doc)
        if state == "00000":
            require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                    and doc["outputColumns"] == [] and doc["outputCollations"] == [], (label, i, doc))
            effect = doc["defaultPrivilegeAction"]
            require(apply(before, ctx, effect) == after, (label, i, q, effect, before, after))
        else:
            require(doc["status"] == "invalid" and doc["evidence"] == "none"
                    and doc["diagnostic"]["code"] == "postgresql." + state
                    and doc["refutation"] == "default-privilege-action" and "defaultPrivilegeAction" not in doc,
                    (label, i, q, state, doc))
    require(view(db) == before, "template rollback")


def named(args, path, db, label, items, records):
    image = dict(tables=[], schemaState=db.execute(STATE).fetchone()[0])
    pairs, docs = reports(args, path, image, items)
    compare(args, label, db, pairs, docs, records)


def generated(args, path, db, records):
    source = probes()
    items = [(i, source[i]["sql"]) for i in IDS]
    pairs, docs = reports(args, path, dict(tables=[]), items)
    require(len(pairs) == 45 and digest(pairs) == REVIEWED, "reviewed pairs")
    require((pairs, docs) == reports(args, path, EMPTY, items), "raw environment changed default privileges")
    accepted = []
    for item, doc in zip(pairs, docs, strict=True):
        i = item[0]
        if i in SHAPE:
            require(doc["status"] == "invalid" and doc["refutation"] == "default-privilege"
                    and "defaultPrivilegeAction" not in doc, doc)
        elif i in NAMED:
            from check_privilege_lookup_cli import generated as checked_lookup
            deferred(doc if args.baseline else checked_lookup(i, doc))
        else:
            require(doc["staticContract"]["resolution"] == "template-successor"
                    and doc["staticContract"]["status"] == doc["status"], (i, doc))
            accepted.append((item, doc))
    require(len(accepted) == 36, len(accepted))
    for label, setup in [("empty", ""), ("options", SEED), ("mixed", MIXED)]:
        with db.transaction(force_rollback=True):
            if setup:
                db.execute(setup)
            compare(args, label, db, *zip(*accepted), records)
            named(args, path, db, label + "-schema", [(i, q) for i, q in items if i in NAMED], records)
            if setup == MIXED:
                named(args, path, db, "control",
                      [(i, "ALTER DEFAULT PRIVILEGES " + tail) for i, tail in enumerate(EXAMPLES)], records)


def upstream(args, path, db, records):
    items = sorted((refs[0][:2], q) for q, refs in collect()[2].items()
                   if re.match("ALTER DEFAULT PRIVILEGES", q, re.I))
    require(len(items) == 27 and digest(items) ==
            "1f324804bee0d75c4fb1bbf1eb0eb9207f214b9d23a9831b3151587acf5afcf8", "upstream SQL changed")
    with db.transaction(force_rollback=True):
        for name in sorted({n for _, q in items for n in re.findall(r"regress_[a-z0-9_]+", q)}):
            db.execute(sql.SQL("CREATE ROLE {}").format(sql.Identifier(name)))
        db.execute("CREATE SCHEMA testns; CREATE SCHEMA deptest")
        for location, q in items:
            with db.transaction(force_rollback=True):
                owner = re.search(r"FOR ROLE ([a-z0-9_]+)", q, re.I)
                if owner:
                    db.execute(sql.SQL("SET LOCAL ROLE {}").format(sql.Identifier(owner[1])))
                named(args, path, db, "upstream", [(location, q)], records)


def guards(args, path, db):
    state = db.execute(STATE).fetchone()[0]
    env = dict(tables=[], schemaState=state)
    duplicate = deepcopy(env)
    duplicate["schemaState"]["roles"].append(state["currentUser"])
    q = "ALTER DEFAULT PRIVILEGES GRANT SELECT ON TABLES TO CURRENT_ROLE"
    for image in [duplicate, dict(env, unknown=True), dict(env, rawModeVariables=["x"]),
                  dict(env, roleCatalog={}), dict(env, defaultPrivilegeState={})]:
        _, (doc,) = reports(args, path, image, [(0, q)])
        if "roleCatalog" in image or "defaultPrivilegeState" in image:
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "default_privileges.catalog"
                    and "defaultPrivilegeAction" not in doc, doc)
        else:
            deferred(doc)
    other = "ALTER DEFAULT PRIVILEGES FOR ROLE pg_monitor GRANT SELECT ON TABLES TO CURRENT_ROLE"
    _, (doc,) = reports(args, path, env, [(0, other)])
    deferred(doc)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    records = []
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "templates.json"
        generated(args, path, db, records)
        upstream(args, path, db, records)
        guards(args, path, db)
    result = len(records), dict(Counter(r[4] for r in records)), sum(r[5] for r in records), digest(records)
    require(result == (153, {"00000": 144, "3F000": 3, "42704": 3, "0LP01": 3}, 81,
                       "ab1a9e0103d971d620bf6d024dcb8472266290f7a37977433402cd2b01492ece"), result)
    print("Default privilege actions", result)


if __name__ == "__main__":
    main()
