#!/usr/bin/env python3
"""Replay remaining routine and object removals with live name and signature inventories."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "scripts"))
from audit_supplied_statements import digest, population, require, sha
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import ROLES, catalog_row
from object_drop_fixture import ATTACHED

PAIR_DIGEST = "ebbf6a074100e69c7df1375c3759ce4c7521aede89cec46c3729c3957bc4a0b7"


def cohort(args, path):
    rows = population(args.vendored_report)
    require(json.loads(args.vendored_report.read_bytes())["sha256"]["binary"] == digest(args.binary),
            "wrong replay binary")
    entries = sorted((k, r) for k, r in rows.items() if r["nativeNodeOrState"] == "DropStmt")
    answers = typed(args.binary, path, [r["sql"] for k, r in entries], {"tables": []})
    cases, pending = [], Counter()
    for (_, r), item in zip(entries, answers, strict=True):
        require(r["canonical"] == item["canonical"], r["sql"])
        doc = item["static"]
        if doc["status"] != "unsupported":
            continue
        code = doc["diagnostic"]["code"]
        pending[code] += 1
        if code in {"routine_drop.catalog", "call_environment", "object_drop.catalog"}:
            cases.append((r["sql"], r["canonical"], code))
    cases.sort()
    pairs = [(q, form) for q, form, _ in cases]
    require(len(cases) == 135 and sum(pending.values()) == 224 and
            sha(json.dumps(pairs, separators=(",", ":"))) == PAIR_DIGEST, "unreviewed drop commands")
    return pending, cases


def ledger(db, cases):
    # All identifiers in this spelling are quoted. INT and TEXT also occur
    # as built-in type names. Read all matching rows, including overloads.
    keys = {"int4", "text", "pg_catalog", "public"}
    for _, form, _ in cases:
        keys.update(m.replace('""', '"') for m in re.findall(r'"((?:""|[^"])*)"', form))
    # The written integer[] reference binds through int4.typarray. Read
    # that target row as well, without assuming its generated spelling.
    if any("INTEGER[]" in form for _, form, _ in cases):
        keys.add(db.execute("""
            SELECT a.typname FROM pg_type b JOIN pg_type a ON a.oid=b.typarray
            WHERE b.oid='pg_catalog.int4'::regtype
        """).fetchone()[0])
    names = sorted(keys)
    objects, closed = [], []

    def collect(cat, field, owner, ns=None, **kw):
        closed.extend([cat, name] for name in names)
        query = catalog_row(cat, field, owner, field + " = ANY(%s::name[])", ns=ns, **kw)
        objects.extend(obj for obj, in db.execute(query, (names,)))

    collect("pg_namespace", "nspname", "nspowner")
    collect("pg_proc", "proname", "proowner", "pronamespace", kind="prokind", args="proargtypes::oid[]")
    collect("pg_type", "typname", "typowner", "typnamespace", kind="typtype", array_oid="nullif(typarray,0)",
            implicit="typsubscript='array_subscript_handler'::regproc")
    collect("pg_class", "relname", "relowner", "relnamespace", kind="relkind")
    collect("pg_statistic_ext", "stxname", "stxowner", "stxnamespace")
    ids = [o["oid"] for o in objects if o["catalog"] == "pg_proc"]
    sigs = db.execute("""SELECT oid::bigint, coalesce(proallargtypes,proargtypes::oid[])::bigint[]
                          FROM pg_proc WHERE oid=ANY(%s::oid[]) ORDER BY oid""", (ids,))
    signatures = [dict(oid=oid, allArgs=args) for oid, args in sigs]
    parents = [o["oid"] for o in objects if o["catalog"] == "pg_class"]
    members = []
    for cat, field, parent in ATTACHED:
        closed.extend([cat, name] for name in names)
        query = f"SELECT oid,{parent},{field} FROM {cat} WHERE {parent}=ANY(%s::oid[]) ORDER BY oid"
        for oid, rel, name in db.execute(query, (parents,)):
            members.append(dict(catalog=cat, oid=oid, subId=0, parentCatalog="pg_class", parent=rel, name=name,
                                inheritedCount=0, inheritable=False, index=None))
    actor, login, search, usable, temporary = db.execute("""
        SELECT current_user,session_user,current_schemas(true),
               ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE') ORDER BY nspname),
               pg_my_temp_schema()
    """).fetchone()
    require(search == ["pg_catalog", "public"] and temporary == 0, "unexpected path or temp schema")
    role_sql = ROLES.replace("ACTOR", "current_user") + " WHERE rolname IN (current_user,session_user,'pg_database_owner')"
    roles = db.execute(role_sql).fetchone()[0]
    objects.sort(key=lambda o: (o["catalog"], o["oid"]))
    owners = dict(database="postgres", actor=actor, sessionUser=login, roles=roles, searchPath=search,
                  usableSchemas=usable, objects=objects, closedNames=closed)
    return dict(owners=owners, members=members, relations=[], signatures=signatures)


def native(db, q):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(q, prepare=False)
        return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def batch(args, path, db, cases):
    facts = ledger(db, cases)
    schema = dict(tables=[], renameState=facts)
    left = typed(args.binary, path, [q for q, _, _ in cases], schema)
    right = typed(args.binary, path, [f for _, f, _ in cases], schema)
    results = []
    for (q, form, previous), a, b in zip(cases, left, right, strict=True):
        require(a["canonical"] == form == b["canonical"] and a["ast"] == b["ast"] and
                a["static"] == b["static"], ("rendering", q))
        state = native(db, q)
        require(state == native(db, form), ("native rendering", q))
        doc = a["static"]
        status = doc["status"]
        code = doc.get("diagnostic", {}).get("code")
        if status == "valid":
            require(state == "00000" and doc["catalogUnchanged"] and not doc["removedAddresses"], (q, doc, state))
        elif status == "invalid":
            require(state != "00000" and code == "postgresql." + state, (q, doc, state))
        else:
            require(status == "unsupported", (q, doc))
        results.append(dict(sql=q, canonical=form, original=previous, status=status, diagnostic=code, sqlstate=state))
    require(ledger(db, cases) == facts, "unexpected catalog change")
    return results


def audit(args, path, db, cases):
    # Bound the projection by the requested names. Each batch closes its
    # own set of lookup keys against the same unchanged database.
    actor = db.execute("SELECT current_user").fetchone()[0]
    results = []
    for start in range(0, len(cases), args.batch):
        results.extend(batch(args, path, db, cases[start:start+args.batch]))
    counts = Counter(r["status"] for r in results)
    states = Counter(r["sqlstate"] for r in results)
    print(actor, counts, states, flush=True)
    return dict(actor=actor, counts=counts, native=states, records=results)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, required=True)
    p.add_argument("--vendored-report", type=Path, required=True)
    p.add_argument("--report-json", type=Path, required=True)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--batch", type=int, default=6, choices=range(1, 9))
    args = p.parse_args()
    before = digest(args.binary)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.json"
        pending, cases = cohort(args, path)
        with local_cluster(args.local_bin) as db:
            db.execute("CREATE ROLE lookup_user")
            db.execute("GRANT USAGE ON SCHEMA public TO lookup_user")
            admin = audit(args, path, db, cases)
            db.execute("SET ROLE lookup_user")
            ordinary = audit(args, path, db, cases)
    require(digest(args.binary) == before, "binary changed")
    require(admin["records"] == ordinary["records"], "role-dependent results")
    require(admin["counts"] == dict(valid=6, invalid=127, unsupported=2), admin["counts"])
    require([r["sql"] for r in admin["records"] if r["status"] == "unsupported"] ==
            ["DROP STATISTICS pg_temp.stats_ext_temp;", "drop function pg_temp.twophase_func();"],
            "unexpected deferred names")
    report = dict(parserSha256=before, postgres=160015, pairSha256=PAIR_DIGEST, deferredDropStatements=pending,
                  bootstrap=admin, ordinary=ordinary)
    args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
