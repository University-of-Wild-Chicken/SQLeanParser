#!/usr/bin/env python3
"""Replay ALTER lookups and local field updates using isolated ownership inventories."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from psycopg import sql

from check_address_production_pairs_cli import checked_report, digest, read
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import ROLES, catalog_row
from check_partial_privileges_cli import images
from check_postgresql_grammar_cli import require
from check_relation_lookup_cli import patch, reviewed, setting
from check_role_prerequisites_cli import paired

LOCAL = {754, 779, 780, 781, 782, 783, 942, 943}
PIN = "e7284916aef7570c12c928243637ca21e286b38492a5fcdaae7c03996747ec4b"
COUNTS = {"00000": 186, "22023": 3, "42501": 190, "42704": 45, "42809": 85, "42P01": 522}

CLASSES = catalog_row("pg_class", "relname", "relowner", "relname='witness_1'",
                      ns="relnamespace", kind="relkind", acl="relacl")
SPACES = catalog_row("pg_tablespace", "spcname", "spcowner",
                     "spcname IN ('witness_1','pg_global','pg_default')", acl="spcacl")


def owners(db):
    database, actor, session, path, schemas = db.execute("""
        SELECT current_database(),current_user,session_user,current_schemas(true),
           ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE'))""").fetchone()
    objects = read(db, "SELECT json_agg(obj) FROM (" + CLASSES + " UNION ALL " + SPACES + ") o")
    keys = [["pg_class", "witness_1"], ["pg_class", "vacant"]]
    keys += [["pg_tablespace", n] for n in ("witness_1", "pg_global", "pg_default")]
    roles = read(db, ROLES.replace("ACTOR", "current_user"))
    observed = {actor, session} | {o["owner"] for o in objects}
    return dict(database=database, actor=actor, sessionUser=session, objects=objects, closedNames=keys,
                roles=[r for r in roles if r["name"] in observed], searchPath=path, usableSchemas=schemas)


def replay(args, path, data, cases):
    commands = [q for _, q, _ in cases]
    forms, answers = paired(args.binary, path, data, commands)
    for (i, q, canonical), form, doc in zip(cases, forms, answers, strict=True):
        require(canonical is None or form == canonical, ("ALTER rendering", i, form))
        if args.baseline:
            require(doc["status"] == "unsupported", ("already decided", i, q, doc))
        for text in (q, form):
            checked_report(args.binary, path, text, doc)
        yield i, q, form, doc


def examples(queries):
    return [(None, q, None) for q in queries]


def compare(args, db, path, tag, cases, rows, nested=False):
    inventory = owners(db)
    before = setting.relations(db)
    for key, data in images(inventory, direct=True):
        if not nested and key != "objectOwners":
            continue
        for i, q, c, doc in replay(args, path, data, cases):
            context = tag, key, i, q
            code, after = setting.observe(db, q)
            require((code, after) == setting.observe(db, c), ("native canonical", context))
            changed = after is not None and after != before
            rows.append((tag, key, i, q, c, code, changed))
            if args.baseline:
                continue
            require(doc.get("externalConditions") and
                    not any(k in doc for k in ("outputRelationSettings", "outputRelationAlterState",
                                               "outputCatalog")), ("projection scope", context, doc))
            if code != "00000":
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code
                        and "relationSettingChange" not in doc and "catalogUnchanged" not in doc,
                        ("first error", context, code, doc))
            elif "relationSettingChange" in doc:
                change = doc["relationSettingChange"]
                require(doc["status"] == "valid" and doc["outputColumns"] == [] and
                        not doc.get("catalogUnchanged") and patch(before, change) == after,
                        ("row security or replica identity patch", context, change))
            else:
                require(doc["status"] == "valid" and doc["catalogUnchanged"] and after == before
                        and doc["skipped"] == (tag == "absent" or "vacant" in q),
                        ("unexpected write", context, doc))
    require(setting.relations(db) == before, ("escaped rollback", tag))


def registrations(args, db, path, alters, settings, spaces, rows):
    compare(args, db, path, "absent", alters + settings + spaces, rows, nested=True)
    local = [p for p in settings if p[0] in LOCAL]
    require({i for i, _, _ in local} == LOCAL, "local registration drift")
    for tag in ("limited", "view", "indexed", "child", "inherited", "shadow"):
        with db.transaction(force_rollback=True):
            setup = {"limited": "present", "view": "view", "shadow": "present"}.get(tag, "indexed")
            for stmt in setting.CATALOGS[setup]:
                db.execute(stmt)
            if tag == "limited":
                db.execute("SET LOCAL ROLE pg_monitor")
                compare(args, db, path, tag, alters + settings, rows)
            elif tag == "view":
                compare(args, db, path, tag, settings, rows)
            elif tag == "shadow":
                db.execute("""CREATE SCHEMA shadow;
                    CREATE VIEW shadow.witness_1 AS SELECT 1;
                    SET LOCAL search_path=shadow,public""")
                compare(args, db, path, tag, examples([
                    "ALTER TABLE witness_1 ENABLE ROW LEVEL SECURITY",
                    "ALTER TABLE public.witness_1 ENABLE ROW LEVEL SECURITY",
                    "ALTER TABLE postgres.public.witness_1 REPLICA IDENTITY FULL",
                    "ALTER TABLE IF EXISTS shadow.vacant ALTER n DROP IDENTITY",
                    "ALTER TABLE IF EXISTS shadow.vacant SET LOGGED",
                    "ALTER TABLE shadow.vacant ALTER n DROP IDENTITY",
                    "ALTER TABLE postgres.shadow.vacant SET LOGGED",
                ]), rows, nested=True)
            else:
                db.execute("ALTER TABLE witness_1 REPLICA IDENTITY USING INDEX fixture_ident")
                if tag == "child":
                    db.execute("CREATE TABLE child() INHERITS(witness_1)")
                    db.execute("ALTER TABLE witness_1 ENABLE ROW LEVEL SECURITY")
                if tag == "inherited":
                    db.execute("""CREATE ROLE keeper;
                        CREATE ROLE manager;
                        ALTER TABLE witness_1 OWNER TO keeper;
                        GRANT keeper TO manager WITH INHERIT TRUE;
                        SET LOCAL ROLE manager""")
                compare(args, db, path, tag, local, rows, nested=True)
    with TemporaryDirectory() as folder:
        db.execute(sql.SQL("CREATE TABLESPACE witness_1 LOCATION {}").format(sql.Literal(folder)))
        try:
            compare(args, db, path, "space", spaces + examples([
                "ALTER TABLE ALL IN TABLESPACE pg_default SET TABLESPACE pg_default",
                "ALTER INDEX ALL IN TABLESPACE pg_global SET TABLESPACE pg_global",
            ]), rows, nested=True)
        finally:
            db.execute("DROP TABLESPACE witness_1")


def guards(args, db, path):
    total = 0
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE public.witness_1(n integer)")
        inventory = owners(db)
        env = dict(tables=[], objectOwners=inventory)
        query = "ALTER TABLE IF EXISTS vacant SET LOGGED"
        space = "ALTER TABLE ALL IN TABLESPACE witness_1 SET TABLESPACE pg_default"
        cases = [(env, [
            "ALTER TABLE witness_1 ALTER n SET STATISTICS 10",
            "ALTER TABLE witness_1 ALTER missing SET COMPRESSION DEFAULT",
            "ALTER TABLE witness_1 ALTER missing DROP EXPRESSION",
            "ALTER TABLE witness_1 DISABLE TRIGGER USER",
            "ALTER TABLE witness_1 SET LOGGED, ENABLE ROW LEVEL SECURITY",
            "ALTER TABLE witness_1 ALTER n ADD GENERATED ALWAYS AS IDENTITY",
            "ALTER TABLE IF EXISTS other.vacant SET LOGGED",
            "ALTER TABLE IF EXISTS elsewhere.public.vacant SET LOGGED",
            "ALTER TABLE IF EXISTS pg_temp.vacant SET LOGGED",
            "ALTER TABLE IF EXISTS open_name ENABLE ROW LEVEL SECURITY",
            "ALTER TABLE ALL IN TABLESPACE open_name SET TABLESPACE pg_default",
        ])]
        for k, v in [("rawModeVariables", ["x"]), ("unknown", {}), ("renameState", {})]:
            cases.append(({**env, k: v}, [query]))
        for k, v in [("closedNames", []), ("searchPath", ["public"]),
                     ("searchPath", ["pg_catalog", "pg_temp", "public"]),
                     ("searchPath", ["pg_catalog", "pg_catalog"]), ("roles", []),
                     ("closedNames", inventory["closedNames"] + [["pg_database", "postgres"]])]:
            cases.append((dict(env, objectOwners={**inventory, k: v}), [query, space]))
        bad = deepcopy(env)
        row, = [r for r in bad["objectOwners"]["objects"] if r["catalog"] == "pg_class"]
        row["oid"] = 500
        cases.append((bad, ["ALTER TABLE witness_1 ENABLE ROW LEVEL SECURITY"]))
        for data, qs in cases:
            for _, q, _, doc in replay(args, path, data, examples(qs)):
                require(doc["status"] == "unsupported" and "relationSettingChange" not in doc and
                        "catalogUnchanged" not in doc, ("open ALTER facts", q, doc))
                total += 1
    return total


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "owner.json"
        alters, settings, spaces = reviewed(args.binary, path)
        require((len(alters), len(settings), len(spaces)) == (108, 82, 15), "ALTER inventory")
        controls = guards(args, db, path)
        rows = []
        registrations(args, db, path, alters, settings, spaces, rows)
    totals = dict(sorted(Counter(r[-2] for r in rows).items()))
    changes = sum(r[-1] for r in rows)
    print("Relation owner lookup", len(rows), totals, "changes", changes, "guards", controls, digest(rows))
    require(digest(rows) == PIN and totals == COUNTS and controls == 27, ("ALTER drift", totals))


if __name__ == "__main__":
    main()
