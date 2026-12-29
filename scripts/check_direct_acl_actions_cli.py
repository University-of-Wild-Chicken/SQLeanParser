#!/usr/bin/env python3
"""Expand compact, conditional owner ACL actions in PostgreSQL 16.15 catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_object_privileges_cli import PROFILE, SIMPLE_CATALOGS, projection, sorted_state
from check_postgresql_grammar_cli import require
from check_privilege_targets_cli import corpus, pending

IDS = (*range(2, 12), 13, *range(40, 51), *range(177, 194), 195, 196, 197, *range(199, 205),
       215, 216, 229, *range(232, 238), *range(262, 269), 270, 282)
PAIRS = "2e538ab32d86a28ff6beec7c16791dd813306f6e5a173e631e45357315f0b1ed"
TREES = "a11c4309b32bb1e50b7d415cd0924aefa3d121195b7117a56474cf4d57fa4e47"
PRIOR = "cf36e520dde67945b2c8e1dba56c1f8b5098a1692a7663090fcdaa2a145cd1b8"
MASK = {"SCHEMA": ["usage", "create"], "DATABASE": ["create", "connect", "temporary"],
        "TABLESPACE": ["create"], "FOREIGN SERVER": ["usage"], "FOREIGN DATA WRAPPER": ["usage"],
        "LANGUAGE": ["usage"]}
KINDS = {k.upper(): k for k in ("database", "schema", "language", "tablespace")}
KINDS.update({"FOREIGN SERVER": "foreignServer", "FOREIGN DATA WRAPPER": "foreignWrapper"})
CATALOG = {k: catalog for k, catalog, *_ in SIMPLE_CATALOGS}
ABSENT = {"SCHEMA": "3F000", "DATABASE": "3D000"}
OWNER = "sqlean_test"


def changed():
    queries = corpus()
    return {queries[i]: ("valid", None) for i in IDS}


def expected(plan):
    kind = plan["target"]["kind"]
    paths = plan["target"]["paths"]
    grantee, = plan["grantees"]
    name = None if grantee == "PUBLIC" else grantee["name"]
    rights = plan["privileges"]
    bits = MASK[kind] if rights["all"] else [p["name"] for p in rights["items"]]
    edit = plan["edit"]
    if edit["operation"] == "grant":
        action = "grantWithOption" if edit["grantOption"] else "grant"
    else:
        action = "removeOption" if edit["optionOnly"] else "revoke"
    slots = [dict(name=n, privilege=bit, grantee=name) for (n,) in paths for bit in bits]
    return dict(kind="directOwner", missingTarget=ABSENT.get(kind, "42704"), missingGrantee="42704",
                grantor="CURRENT_USER", onSuccess=action, slots=slots)


def check_action(row):
    plan = row["staticContract"]
    require(row["status"] == plan["status"] == "valid" and row["profile"] == PROFILE
            and row["evidence"] == "declarative-derivation" and row["outputColumns"] == []
            and not {"outputPrivilegeState", "catalogUnchanged", "diagnostic"} & row.keys()
            and plan["kind"] == "object-privilege-prerequisites" and plan["resolution"] == "conditional-owner-acl"
            and plan["obligations"] == [dict(field="privilegeState", type="PrivilegeContract.State")]
            and plan["conditions"] == row["externalConditions"] and "complete target" in plan["conditions"][0]
            and "direct" in plan["conditions"][1] and plan["action"] == expected(plan), row)


def review(args, path):
    queries = corpus()
    left = typed(args.binary, path, [queries[i] for i in IDS], {"tables": []})
    pairs = [(i, queries[i], r["canonical"]) for i, r in zip(IDS, left, strict=True)]
    require(len(pairs) == 66 and digest(pairs) == PAIRS and digest([r["ast"] for r in left]) == TREES,
            "unreviewed ACL source, rendering or AST")
    right = typed(args.binary, path, [c for _, _, c in pairs], {"tables": [], "rawModeVariables": []})
    rows = []
    for (i, q, c), a, b in zip(pairs, left, right, strict=True):
        require(all(a[k] == b[k] for k in ("ast", "canonical", "static")), (i, "round trip"))
        doc = a["static"]
        if args.baseline:
            pending(doc)
        else:
            check_action(doc)
        rows.append(dict(index=i, sql=q, canonical=c, static=doc))
    docs = [r["static"] for r in rows]
    if args.baseline:
        require(digest(docs) == PRIOR, "baseline ACL contracts changed")
    # Every part of the old plan, including path and recipient spelling,
    # is independently pinned for both modes before building any fixtures.
    bindings = [{k: v for k, v in doc["staticContract"].items()
                 if k not in ("status", "resolution", "conditions", "action")} for doc in docs]
    require(digest(bindings) == "dfd29e96afa8acababa531ba5ca2b34819d8b95c14d421a6461a8eb9f50db693", ("changed command binding", digest(bindings)))
    direct(args.binary, path, pairs, docs)
    return rows


def identifier(name):
    require(re.fullmatch("[a-z_][a-z0-9_]*", name), name)
    return '"' + name + '"'


def registry(names):
    parts = []
    for kind, relation, field, _, owner, acl, tag in SIMPLE_CATALOGS:
        selected = ",".join("'" + n + "'" for n in sorted(names[kind]))
        parts.append(f"""SELECT '{kind}' AS kind,{field} AS name,NULL::text AS schema,{owner} AS owner,
          coalesce({acl}, acldefault('{tag}',{owner})) AS acl,'{{}}'::text[] AS columns
          FROM {relation} WHERE {field} IN ({selected})""")
    return projection(" UNION ALL ".join(parts))


def snapshot(db, sql):
    row, = db.execute(sql).fetchone()
    roles, schemas, actor = db.execute("""SELECT ARRAY(SELECT rolname FROM pg_roles ORDER BY rolname),
        ARRAY(SELECT nspname FROM pg_namespace ORDER BY nspname), current_user""").fetchone()
    row.update(roles=roles, namespaces=schemas, database="postgres", currentUser=actor,
               sessionUser=OWNER, searchPath=[], usableSchemas=[])
    return sorted_state(row)


def create(db, names):
    from psycopg import sql

    for name in sorted(names["schema"] - {"public"}):
        db.execute("CREATE SCHEMA " + identifier(name))
    for name in sorted(names["foreignWrapper"]):
        db.execute("CREATE FOREIGN DATA WRAPPER " + identifier(name))
    for name in sorted(names["foreignServer"]):
        db.execute("CREATE SERVER " + identifier(name) + " FOREIGN DATA WRAPPER dummy")
    require(names["language"] == {"sql"} and names["database"] == {"regression"}
            and names["tablespace"] == {"regress_tblspace"}, names)
    db.execute("CREATE DATABASE regression")
    directory = Path(db.info.host).parent / "acl_space"
    directory.mkdir(mode=0o700)
    db.execute(sql.SQL("CREATE TABLESPACE regress_tblspace LOCATION {}").format(sql.Literal(str(directory))))


def observe(db, sql, registry_sql):
    import psycopg

    try:
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=True)
            return "00000", snapshot(db, registry_sql)
    except psycopg.Error as error:
        return error.sqlstate, None


def evaluate(before, plan):
    """Apply the reported slots, retaining earlier grant options and all unrelated rights."""
    action = plan.get("action") or expected(plan)
    kind = KINDS[plan["target"]["kind"]]
    objects = {o["id"]["name"]: o for o in before["objects"] if o["id"]["kind"] == kind}
    slots = action["slots"]
    if any(slot["name"] not in objects for slot in slots):
        return action["missingTarget"], None
    if any(slot["grantee"] is not None and slot["grantee"] not in before["roles"] for slot in slots):
        return action["missingGrantee"], None
    after = deepcopy(before)
    acl = after["acl"]
    operation = action["onSuccess"]
    for slot in slots:
        obj = objects[slot["name"]]
        require(obj["owner"] == before["currentUser"] and all(
            e["grantor"] == obj["owner"] for e in acl if e["object"] == obj["id"]), obj)
        key = dict(object=obj["id"], column=None, grantor=obj["owner"], grantee=slot["grantee"],
                   privilege=slot["privilege"])
        previous = next((e for e in acl if all(e[k] == v for k, v in key.items())), None)
        if operation in ("grant", "grantWithOption"):
            if previous:
                previous["grantable"] |= operation == "grantWithOption"
            else:
                acl.append(dict(key, grantable=operation == "grantWithOption"))
        elif previous:
            if operation == "revoke":
                acl.remove(previous)
            else:
                require(operation == "removeOption", operation)
                previous["grantable"] = False
    return "00000", sorted_state(after)


def replay(args, db, path, registry_sql, rows, stage):
    before = snapshot(db, registry_sql)
    closed = sorted({(r["static"]["staticContract"]["target"]["catalog"], slot["name"])
                     for r in rows for slot in expected(r["static"]["staticContract"])["slots"]})
    env = dict(tables=[], privilegeState=before, closedPrivilegeNames=closed)
    source = typed(args.binary, path, [r["sql"] for r in rows], env)
    rendered = typed(args.binary, path, [r["canonical"] for r in rows], env)
    seen = []
    for row, a, b in zip(rows, source, rendered, strict=True):
        q, c = row["sql"], row["canonical"]
        require(a["canonical"] == c and all(a[k] == b[k] for k in ("ast", "canonical", "static")),
                ("supplied round trip", stage, q))
        result = observe(db, q, registry_sql)
        require(result == observe(db, c, registry_sql), ("native round trip", stage, q))
        predicted = evaluate(before, row["static"]["staticContract"])
        require(result == predicted, ("owner effect", stage, q, result[0], predicted[0]))
        code, after = result
        doc = a["static"]
        require("staticContract" not in doc, ("compact fallback", stage, q))
        if code == "00000":
            require(doc["status"] == "valid" and sorted_state(doc["outputPrivilegeState"]) == after,
                    ("supplied image", stage, q, doc.get("diagnostic")))
        else:
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code
                    and "outputPrivilegeState" not in doc, ("supplied refusal", stage, q, code, doc))
        seen.append(dict(sqlstate=code, aclSha256=digest(after["acl"]) if after else None))
    require(snapshot(db, registry_sql) == before, ("rollback", stage))
    return dict(beforeAclSha256=digest(before["acl"]), counts=Counter(r["sqlstate"] for r in seen), native=seen)


BOUNDARY = [
    "REVOKE GRANT OPTION FOR USAGE ON SCHEMA sts_sch1 FROM regress_stats_user1",
    "GRANT CREATE ON SCHEMA sts_sch1,missing_schema TO missing_acl_user",
    "REVOKE USAGE ON SCHEMA sts_sch1 FROM regress_stats_user1",
    "REVOKE USAGE ON SCHEMA sts_sch1 FROM regress_stats_user1 CASCADE",
    "GRANT USAGE ON SCHEMA sts_sch1 TO PUBLIC WITH GRANT OPTION",
    "GRANT USAGE ON SCHEMA sts_sch1 TO CURRENT_ROLE",
    "GRANT USAGE ON SCHEMA sts_sch1 TO regress_stats_user1 GRANTED BY CURRENT_USER",
    "GRANT USAGE ON LANGUAGE c TO PUBLIC",
    "GRANT USAGE ON SCHEMA pg_toast TO regress_stats_user1",
    "GRANT USAGE ON SCHEMA sts_sch1 TO regress_stats_user1, acl_bystander",
]


def boundaries(args, db, path, sql):
    left = typed(args.binary, path, BOUNDARY, {"tables": []})
    forms = [r["canonical"] for r in left]
    require(digest(list(zip(BOUNDARY, forms))) == "a60ff006078085a0b5386e8a4ef707effb85a06f8a23504db0e2ac239be53780", "unreviewed boundary command")
    right = typed(args.binary, path, forms, {"tables": []})
    for i, (a, b) in enumerate(zip(left, right, strict=True)):
        require(all(a[k] == b[k] for k in ("ast", "canonical", "static")), ("boundary rendering", i))
        if args.baseline:
            pending(a["static"])
        elif i >= 4:
            from check_privilege_lookup_cli import restore
            pending(restore(a["static"], {7: "42809", 8: "42704"}.get(i, "3F000")))
        else:
            check_action(a["static"])
    extra = typed(args.binary, path, BOUNDARY[:4], {"tables": [], "unregistered": True})
    require(all(r["static"]["status"] == "unsupported" and "staticContract" not in r["static"]
                for r in extra), "noncompact context accepted")

    def run(i, code, chain=False):
        before = snapshot(db, sql)
        q, c = BOUNDARY[i], forms[i]
        result = observe(db, q, sql)
        require(result == observe(db, c, sql) and result[0] == code, (q, result[0], code))
        env = dict(tables=[], privilegeState=before)
        result_docs = typed(args.binary, path, [q, c], env)
        doc = result_docs[0]["static"]
        require(doc == result_docs[1]["static"] and "staticContract" not in doc, (i, doc))
        if chain or i == 1:
            expected_code = "acl.grant_chain" if chain else "acl.targets"
            require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == expected_code
                    and "outputPrivilegeState" not in doc, (q, doc))
        else:
            require(doc["status"] == "valid" and sorted_state(doc["outputPrivilegeState"]) == result[1], (q, doc))
        if not chain:
            require(evaluate(before, left[i]["static"]["staticContract"]) == result, ("control effect", q))
        return dict(sql=q, actor=before["currentUser"], sqlstate=code, supplied=doc["status"],
                    afterAclSha256=digest(result[1]["acl"]) if result[1] else None)

    controls = [run(1, "3F000")]
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE acl_owner")
        db.execute("ALTER SCHEMA sts_sch1 OWNER TO acl_owner")
        db.execute("SET LOCAL ROLE acl_owner")
        controls.append(run(0, "00000"))
    with db.transaction(force_rollback=True):
        db.execute("CREATE ROLE acl_edge")
        db.execute("SET LOCAL ROLE regress_stats_user1")
        db.execute("GRANT USAGE ON SCHEMA sts_sch1 TO acl_edge")
        db.execute("RESET ROLE")
        controls.append(run(2, "2BP01", True))
        controls.append(run(3, "00000", True))
    return controls


def exercise(args, path, db, rows):
    plans = [r["static"]["staticContract"] for r in rows]
    names = {k: set() for k in KINDS.values()}
    roles = set()
    seeds = set()
    for p in plans:
        kind = p["target"]["kind"]
        for slot in expected(p)["slots"]:
            name, role = slot["name"], slot["grantee"]
            names[KINDS[kind]].add(name)
            target = kind + " " + identifier(name)
            seeds.add("GRANT ALL ON " + target + " TO acl_bystander")
            if role:
                roles.add(role)
                seeds.add("GRANT ALL ON " + target + " TO " + identifier(role) + " WITH GRANT OPTION")
            else:
                seeds.add("GRANT ALL ON " + target + " TO PUBLIC")
    require(len(roles) == 24 and sum(map(len, names.values())) == 37, "owner fixture drift")
    registry_sql = registry(names)
    db.execute("ALTER SCHEMA public OWNER TO sqlean_test")
    reports = {}
    for stage in ("partial", "objects", "roles", "seeded"):
        if stage == "objects":
            create(db, names)
        elif stage == "roles":
            for role in sorted(roles | {"acl_bystander"}):
                db.execute("CREATE ROLE " + identifier(role))
        elif stage == "seeded":
            for stmt in sorted(seeds):
                db.execute(stmt)
        reports[stage] = replay(args, db, path, registry_sql, rows, stage)
    return reports, boundaries(args, db, path, registry_sql)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        rows = review(args, path)
        with local_cluster(args.local_bin) as db:
            reports, controls = exercise(args, path, db, rows)
    require(digest(reports) == "0dbfa536696c8d5a8356754b070aecadcc8a959a8fd66d1d30bdf2861611a44b",
            ("changed ACL snapshots or SQLSTATEs", digest(reports)))
    require(digest(controls) == "d0a276995df54afc254ae7ca5808572b02458e91efc7f332ec9942490c7e2094",
            ("changed ACL delegation or option result", digest(controls)))
    print("Direct owner ACLs", len(rows), {k: dict(v["counts"]) for k, v in reports.items()}, digest(reports), digest(controls))
    if args.report_json:
        args.report_json.write_text(json.dumps(dict(parserSha256=hashlib.sha256(args.binary.read_bytes()).hexdigest(),
            baseline=args.baseline, pairSha256=PAIRS, treeSha256=TREES, rows=rows, stages=reports, controls=controls),
            indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
