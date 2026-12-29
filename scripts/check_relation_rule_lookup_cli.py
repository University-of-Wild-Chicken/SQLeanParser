#!/usr/bin/env python3
"""Compare unmodified ALTER pairs using CREATE RULE and CREATE TABLE inventories."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_create_population_cli import PHYSICAL
from check_initial_database_transitions_cli import local_cluster
from check_partial_privileges_cli import images
from check_postgresql_grammar_cli import require
from check_relation_owner_lookup_cli import owners
from check_relation_lookup_cli import patch, reviewed, setting
from check_role_prerequisites_cli import paired
from check_rule_cli import RULES, TARGETS
from table_creation_catalog import NAMESPACE_SQL

MIXED = {*range(786, 795), 798, *range(801, 808), *range(810, 814), 816, *range(833, 837), 838}
LOCAL = {754, 779, 780, 781, 782, 783, 942, 943}
SWITCH = {766, 767, 768, 769}
LOGGED = {225, 226, 686, 687, 688, 689, 785, 814, 839, 840, 841, 842, 843}
LOGGED_RULE = {826, 827, 828, 829}
WRONG = {231, 235, 236, 238, 240, 244, 702, 708, 710, 714, 718, 724, 725}
REWRITE = RULES.replace("='app'", "='public'")
REGISTER = TARGETS.replace("='app'", "='public'")
PINS = (888, {"00000": 104, "42501": 190, "42704": 5, "42809": 417, "42P01": 172},
        42, 28, "4e612eeb2933420165c000f93750c24393a1cd1218d2526318a622c9028bc22a")


def snapshot(db, *, names=False, storage=False, rules=True):
    database, path, usable = db.execute("""
        SELECT current_database(),current_schemas(true),
           ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE'))""").fetchone()
    tables = []
    targets = db.execute(REGISTER).fetchone()[0] or []
    for row in targets:
        name = row["name"]
        cols = db.execute("""SELECT a.attname,format_type(a.atttypid,a.atttypmod),
            pg_table_is_visible(c.oid), NOT a.attnotnull
            FROM pg_attribute a JOIN pg_class c ON a.attrelid=c.oid
            WHERE c.relnamespace='public'::regnamespace AND c.relname=%s
              AND a.attnum>0 AND NOT a.attisdropped ORDER BY a.attnum""", (name,)).fetchall()
        require(cols and row["kind"] in ("v", "r", "m"), row)
        tables.append(dict(schema="public", name=name, exposeUnqualified=cols[0][2],
                           columns=[dict(name=k, type=t, nullable=b) for k, t, _, b in cols]))
    data = dict(tables=tables)
    if rules:
        data["ruleState"] = dict(database=database, searchPath=path, usableSchemas=usable,
                                 targets=targets, rules=db.execute(REWRITE).fetchone()[0])
    if names or storage:
        data["tableNamespace"] = db.execute(NAMESPACE_SQL).fetchone()[0]
    if storage:
        physical = db.execute(PHYSICAL).fetchone()[0]
        for r in setting.relations(db):
            require(r["owned"] and r["kind"] == "r" and r["persistence"] == "p" and
                    not r["indexes"] and not r["hasChildren"] and not r["triggers"], r)
            key = [r["schema"], r["name"]]
            physical["simpleParents"].append(key)
            physical["stored"].append(dict(id=key, persistence=r["persistence"], onCommit=None,
                ofType=None, parents=[], properties=dict(bound=None, partition=None, attributes=[],
                    constraints=[], sequences=[], options=[])))
        data["tableStorage"] = physical
    return data


def observe(db, text):
    try:
        with db.transaction(force_rollback=True):
            db.execute(text)
            return "00000", setting.relations(db), db.execute(REWRITE).fetchone()[0]
    except psycopg.Error as exc:
        return exc.sqlstate, None, None


def compare(args, db, path, tag, data, cases, rows):
    before = setting.relations(db)
    forms, docs = paired(args.binary, path, data, [q for _, q, _ in cases])
    for (i, q, canonical), form, doc in zip(cases, forms, docs, strict=True):
        key = tag, i, q
        require(canonical is None or canonical == form, ("canonical", key, form))
        observed = observe(db, q)
        require(observed == observe(db, form), ("native rendering", key))
        code, after, rules = observed
        rows.append((tag, i, q, form, digest((before, observed)), code, after is not None and after != before))
        for text in (q, form):
            checked_report(args.binary, path, text, doc)
        if args.baseline:
            require(doc["status"] == "unsupported", ("earlier decision", key, doc))
            continue
        require(doc.get("externalConditions") and all(k not in doc for k in
                ("outputRelationSettings", "outputRelationAlterState", "outputCatalog")), (key, doc))
        if code != "00000":
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code
                    and not any(k in doc for k in ("relationSettingChange", "catalogUnchanged", "outputRules")),
                    ("SQLSTATE", key, code, doc))
            continue
        require(doc["status"] == "valid" and doc["outputColumns"] == [], ("expected valid", key, doc))
        if "relationSettingChange" in doc:
            fields = doc["relationSettingChange"]
            require(patch(before, fields) == after and "catalogUnchanged" not in doc, ("effect", key, doc))
            if "ruleMode" in fields:
                require(doc["outputRules"] == rules, ("pg_rewrite", key, doc, rules))
                continue
        else:
            require(doc["catalogUnchanged"] and before == after, ("preservation", key, doc))
        require("outputRules" not in doc, ("extraneous rules", key))
    print(tag, len(cases), flush=True)


def subset(pairs, ids):
    result = [r for r in pairs if r[0] in ids]
    require({i for i, _, _ in result} == ids, ("missing witnesses", ids))
    return result


def guards(args, db, path):
    cases = []
    for label in ("absent", "invisible", "protected", "path", "extra", "duplicate", "foreign-rule"):
        data = snapshot(db)
        rules = data["ruleState"]
        if label == "absent":
            data["tables"].clear()
            rules.update(targets=[], rules=[])
        elif label == "invisible":
            data["tables"][0]["exposeUnqualified"] = False
        elif label == "protected":
            rules["targets"][0]["systemProtected"] = True
        elif label == "path":
            rules["searchPath"] = ["public"]
        elif label == "extra":
            data["triggerState"] = {}
        elif label == "duplicate":
            rules["targets"] *= 2
        else:
            rules["rules"][0]["relation"] = "alien"
        cases.append((data, ["ALTER TABLE witness_1 ENABLE ROW LEVEL SECURITY",
                             "ALTER TABLE witness_1 DISABLE RULE witness_1",
                             "ALTER TABLE witness_1 ALTER witness_1 DROP IDENTITY"]))
    cases.append((snapshot(db), [
        "ALTER TABLE witness_1 SET LOGGED",
        "ALTER TABLE witness_1 DISABLE TRIGGER ALL",
        "ALTER TABLE witness_1 ALTER witness_1 SET STATISTICS 5",
        "ALTER TABLE IF EXISTS vacant ALTER c DROP IDENTITY",
        "ALTER TABLE elsewhere.public.witness_1 DISABLE RULE witness_1",
        "ALTER TABLE IF EXISTS vacant ENABLE ROW LEVEL SECURITY"]))
    data = snapshot(db, storage=True)
    data["ruleState"]["targets"][0]["owned"] = False
    cases.append((data, ["ALTER TABLE witness_1 SET LOGGED"]))
    total = 0
    for data, sql in cases:
        forms, docs = paired(args.binary, path, data, sql)
        for q, form, doc in zip(sql, forms, docs, strict=True):
            require(doc["status"] == "unsupported" and all(k not in doc for k in
                    ("catalogUnchanged", "outputRules", "relationSettingChange")), ("open", q, doc))
            for text in (q, form):
                checked_report(args.binary, path, text, doc)
            total += 1
    return total


def run(args, db, path, alters, settings, rows):
    for label in ("denied", "view", "matview", "missing-rule", "rule", "inherited", "stored", "combined", "vacant"):
        with db.transaction(force_rollback=True):
            if label == "vacant":
                db.execute("CREATE TABLE public.other(k integer)")
                compare(args, db, path, label, snapshot(db, names=True, rules=False), alters + settings, rows)
                continue
            for stmt in setting.CATALOGS[label if label in ("view", "matview") else "present"]:
                db.execute(stmt)
            if label == "denied":
                db.execute("SET LOCAL ROLE pg_monitor")
                compare(args, db, path, label, snapshot(db), alters + settings, rows)
            elif label in ("view", "matview"):
                mixed = subset(alters, MIXED)
                if label == "view":
                    compare(args, db, path, label, snapshot(db), settings, rows)
                compare(args, db, path, label + "-rewrite", snapshot(db), mixed, rows)
                compare(args, db, path, label + "-settings", setting.snapshot(db), mixed, rows)
                for key, data in images(owners(db), direct=True):
                    compare(args, db, path, label + "-" + key, data, mixed, rows)
            elif label == "stored":
                compare(args, db, path, label, snapshot(db, storage=True, rules=False),
                        subset(settings, LOCAL | LOGGED | WRONG), rows)
            else:
                if label != "missing-rule":
                    db.execute("CREATE RULE witness_1 AS ON DELETE TO public.witness_1 DO ALSO NOTIFY hit")
                    db.execute("CREATE RULE keep AS ON INSERT TO public.witness_1 DO ALSO NOTIFY kept")
                if label == "inherited":
                    db.execute("CREATE ROLE manager; CREATE ROLE keeper; ALTER TABLE witness_1 OWNER TO keeper;"
                               " GRANT keeper TO manager WITH INHERIT TRUE; SET LOCAL ROLE manager")
                if label == "rule":
                    controls = guards(args, db, path)
                    db.execute("CREATE TABLE other(k integer);"
                               " CREATE RULE witness_1 AS ON DELETE TO other DO ALSO NOTIFY other_hit")
                    qualified = [
                        "ALTER TABLE public.witness_1 ENABLE ALWAYS RULE witness_1",
                        "ALTER TABLE postgres.public.witness_1 DISABLE RULE witness_1",
                        "ALTER TABLE ONLY public.witness_1 ENABLE REPLICA RULE witness_1",
                        "ALTER TABLE public.witness_1 DISABLE RULE missing",
                        "ALTER TABLE public.other DISABLE RULE witness_1"]
                    compare(args, db, path, "qualified", snapshot(db),
                            [(None, q, None) for q in qualified], rows)
                ids = SWITCH | LOCAL | WRONG
                if label == "combined":
                    ids |= LOGGED_RULE | LOGGED
                compare(args, db, path, label, snapshot(db, storage=label == "combined"),
                        subset(settings, ids), rows)
    return controls


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "rules.json"
        alters, settings, spaces = reviewed(args.binary, path)
        require((len(alters), len(settings), len(spaces)) == (108, 82, 15), "ALTER population")
        rows = []
        controls = run(args, db, path, alters, settings, rows)
    totals = dict(sorted(Counter(r[-2] for r in rows).items()))
    summary = (len(rows), totals, sum(r[-1] for r in rows), controls, digest(rows))
    print("Rule lookup", summary)
    require(summary == PINS, ("ALTER drift", summary))


if __name__ == "__main__":
    main()
