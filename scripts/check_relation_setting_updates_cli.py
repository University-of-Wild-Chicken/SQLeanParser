#!/usr/bin/env python3
"""Compare ALTER target absence and edits on physical columns, indexes, triggers and rewrite rules."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import check_relation_production_pairs_cli as alter
import check_relation_setting_pairs_cli as setting
import check_rule_cli as rules
import check_trigger_cli as triggers
from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_relation_lookup_cli import deferred, patch, reviewed
from table_creation_catalog import NAMESPACE_SQL


def snapshot(db, use_triggers=True, use_rules=True):
    data = alter.snapshot(db)
    catalog = data["relationAlterState"]
    catalog["relationships"].pop("environment")
    table, = catalog["relations"]
    require(table["kind"] == "r" and table["owned"], table)
    data["tables"] = [dict(schema="public", name="witness_1", columns=[dict(name="witness_1", type="integer")])]
    common = {k: catalog[k] for k in ("database", "searchPath", "usableSchemas")}

    def rows(sql):
        return db.execute(sql.replace("'app'", "'public'")).fetchone()[0] or []

    if use_triggers:
        targets = rows(triggers.TARGETS.replace("('t','vw','other')", "('witness_1')"))
        selected = [t for t in rows(triggers.TRIGGERS) if t["relation"] == "witness_1"]
        data["triggerState"] = dict(**common, targets=targets, closedFunctions=[], functions=[], triggers=selected)
    if use_rules:
        targets = [r for r in rows(rules.TARGETS) if r["name"] == "witness_1"]
        selected = [r for r in rows(rules.RULES) if r["relation"] == "witness_1"]
        data["ruleState"] = dict(**common, targets=targets, rules=selected)
    return data


def compare(args, path, db, label, env, cases, outcomes):
    before = setting.relations(db)
    left, right = [typed(args.binary, path, [case[j] for case in cases], env) for j in (1, 2)]
    for (i, sql, form), a, b in zip(cases, left, right, strict=True):
        require(a["ast"] == b["ast"] and a["static"] == b["static"] and a["canonical"] == form == b["canonical"],
                (label, sql, "changed rendering"))
        result = a["static"]
        require("outputRelationSettings" not in result and "outputRelationAlterState" not in result, result)
        if args.baseline:
            require(result["status"] == "unsupported", (label, sql, result))
            outcomes.append((label, i, "unsupported"))
            continue
        observation = setting.observe(db, sql)
        require(observation == setting.observe(db, form), (label, sql, "native reparse"))
        code, after = observation
        for text in (sql, form):
            checked_report(args.binary, path, text, result)
        if code != "00000":
            require(result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + code and
                    "relationSettingChange" not in result, (label, sql, code, result))
            event = code
        elif "tableNamespace" in env:
            require(result["status"] == "valid" and result["catalogUnchanged"] and result["skipped"] and
                    after == before, (label, sql, result))
            event = "skipped"
        else:
            require(result["status"] == "valid" and "catalogUnchanged" not in result and
                    patch(before, result["relationSettingChange"]) == after, (label, sql, result))
            event = "updated" if before != after else "retained"
        outcomes.append((label, i, event))


def fixtures(db, name):
    db.execute(alter.OPTIONS)
    if name == "absent":
        return {"tables": [], "tableNamespace": db.execute(NAMESPACE_SQL).fetchone()[0]}
    if name == "missing":
        db.execute("CREATE TABLE witness_1(different int)")
        return setting.snapshot(db)
    if name == "physical":
        db.execute("""
          CREATE TABLE witness_1(gone integer, witness_1 text NOT NULL, abort text, between text);
          ALTER TABLE witness_1 DROP COLUMN gone;
          CREATE UNIQUE INDEX identity_key ON witness_1(witness_1);
          CREATE INDEX included ON witness_1(abort) INCLUDE (witness_1, between);
          ALTER TABLE witness_1 REPLICA IDENTITY USING INDEX identity_key;
          ALTER TABLE witness_1 ALTER witness_1 SET STORAGE EXTERNAL, ALTER witness_1 SET COMPRESSION pglz,
            ALTER abort SET STORAGE MAIN, ALTER abort SET COMPRESSION pglz,
            ALTER between SET STORAGE MAIN, ALTER between SET COMPRESSION pglz
        """)
        env = alter.snapshot(db)
        env["relationAlterState"].pop("relationships")
        return env
    db.execute("CREATE TABLE witness_1(witness_1 integer)")
    if name != "plain":
        db.execute("""
          CREATE FUNCTION switch_func() RETURNS trigger LANGUAGE plpgsql AS $$BEGIN RETURN NEW; END$$;
          CREATE TRIGGER witness_1 BEFORE INSERT ON witness_1 EXECUTE FUNCTION switch_func();
          CREATE TRIGGER retained AFTER INSERT ON witness_1 EXECUTE FUNCTION switch_func();
          ALTER TABLE witness_1 DISABLE TRIGGER retained;
          CREATE RULE witness_1 AS ON DELETE TO witness_1 DO INSTEAD NOTHING;
          CREATE RULE retained AS ON UPDATE TO witness_1 DO INSTEAD NOTHING
        """)
    if name in ("internal", "owner"):
        db.execute("""
          CREATE TABLE referenced(k integer PRIMARY KEY);
          ALTER TABLE witness_1 ADD FOREIGN KEY (witness_1) REFERENCES referenced(k)
        """)
    if name == "owner":
        db.execute("CREATE ROLE switch_owner; ALTER TABLE witness_1 OWNER TO switch_owner; SET LOCAL ROLE switch_owner")
    return snapshot(db, name != "rule", name != "trigger")


def guards(binary, path, db, label, env, baseline):
    if label == "absent":
        for edit in (lambda e: e.update(extra=True),
                     lambda e: e["tableNamespace"]["searchPath"].remove("pg_catalog"),
                     lambda e: e["tableNamespace"].update(surplus=[])):
            broken = deepcopy(env)
            edit(broken)
            deferred(binary, path, broken, "ALTER TABLE IF EXISTS witness_1 SET LOGGED")
        for sql in ("ALTER TABLE remote.witness_1 SET LOGGED",
                    "ALTER TABLE remote.witness_1 ALTER COLUMN c DROP EXPRESSION"):
            deferred(binary, path, env, sql)
        db.execute("CREATE VIEW witness_1 AS SELECT 1")
        occupied = {"tables": [], "tableNamespace": db.execute(NAMESPACE_SQL).fetchone()[0]}
        deferred(binary, path, occupied, "ALTER TABLE IF EXISTS witness_1 SET LOGGED")
    if label == "missing":
        command = "ALTER TABLE witness_1 ALTER different DROP IDENTITY"
        if baseline:
            deferred(binary, path, env, command)
        else:
            item, = typed(binary, path, [command], env)
            row = item["static"]
            require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql.55000"
                    and row["relationIdentityCheck"]["identity"] is False
                    and setting.observe(db, command)[0] == "55000", row)
            checked_report(binary, path, command, row)
        for command in ("ALTER TABLE witness_1 ALTER ctid DROP EXPRESSION",
                        "ALTER TABLE witness_1 ALTER witness_1 RESTART, DROP CONSTRAINT tab_ck"):
            deferred(binary, path, env, command)
    if label == "trigger":
        deferred(binary, path, env, "ALTER TABLE witness_1 ENABLE RULE witness_1")
    if label == "rule":
        deferred(binary, path, env, "ALTER TABLE witness_1 DISABLE TRIGGER witness_1")
    if label == "owner":
        for edit in (lambda e: e["triggerState"].update(searchPath=["public"]),
                     lambda e: e["ruleState"]["targets"][0].update(owned=False),
                     lambda e: e["ruleState"].update(unexpected=True),
                     lambda e: e["triggerState"]["targets"][0].update(attributes=["other"]),
                     lambda e: e["triggerState"]["triggers"].append(e["triggerState"]["triggers"][0]),
                     lambda e: e["relationAlterState"]["relations"][0].update(hasChildren=True),
                     lambda e: e.update(tables=[]), lambda e: e.pop("triggerState")):
            broken = deepcopy(env)
            edit(broken)
            deferred(binary, path, broken, "ALTER TABLE witness_1 DISABLE TRIGGER ALL")
        deferred(binary, path, {"tables": [], "relationAlterState": env["relationAlterState"]},
                 "ALTER TABLE witness_1 ENABLE TRIGGER ALL")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    outcomes = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        alterations, settings, _ = reviewed(args.binary, path)
        for name in ("missing", "physical", "plain", "trigger", "rule", "internal", "owner", "absent"):
            with db.transaction(force_rollback=True):
                env = fixtures(db, name)
                if name == "absent":
                    cases = alterations + settings
                elif name == "missing":
                    ids = {733, 734, 741, 742, 743, 744, 748, 784, *range(863, 869), *range(891, 899),
                           *range(900, 906), 927, 928, 929, 1121, 1122, 1125, 1126, 1130, 1133, 1138, 1139, 1146}
                    cases = [p for p in alterations if p[0] in ids]
                    require(len(cases) == len(ids), "changed attribute command set")
                elif name == "physical":
                    cases = [p for p in settings if "SET LOGGED" not in p[1] and any(
                        x in p[1] for x in (" STORAGE ", " COMPRESSION ", " REPLICA IDENTITY ")) and
                        " USING INDEX " not in p[1]]
                else:
                    cases = [p for p in settings if (" RULE " in p[1] and name != "trigger") or
                             (" TRIGGER " in p[1] and name != "rule")]
                compare(args, path, db, name, env, cases, outcomes)
                guards(args.binary, path, db, name, env, args.baseline)
    counts = Counter(event for _, _, event in outcomes)
    digest = alter.digest(outcomes)
    if args.baseline:
        require(counts == {"unsupported": 337} and
                digest == "935264ff10bf957e0761f390e1947c2f342ba4be09c17634fb9f74efcc298050", (counts, digest))
    else:
        require(counts == {"42P01": 172, "updated": 67, "42703": 35, "retained": 20, "skipped": 18,
                           "42704": 16, "42809": 5, "42501": 4} and
                digest == "06c59070b90c5a4df981e6b179e8a15dcfc505c9dfabcba34df80d97c0f571c4", (counts, digest))
    print("ALTER on 337 partial catalogs with PostgreSQL 16.15", counts)


if __name__ == "__main__":
    main()
