#!/usr/bin/env python3
"""Replay ALTER TABLE, INDEX and related statements across partial catalog views."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import check_relation_production_pairs_cli as alter
import check_relation_setting_pairs_cli as setting
import check_session_role_resolution_cli as session
from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_closed_alter_cli import WITNESS
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_vendored_guc_contracts import hook_catalog


def reviewed(binary, path):
    rows = probes() + probes(True)
    groups = []
    for module, blocked, size in ((alter, alter.REFUSED, 123), (setting, setting.EXCLUDED, 82)):
        ids = [i for lo, hi in module.RANGES for i in range(lo, hi+1)]
        sql = [rows[i]["sql"] for i in ids]
        # Keep the target available while selecting cases that need a richer
        # inventory. The pair checks also replay every case without this table.
        left = typed(binary, path, sql, WITNESS)
        pairs = [(i, q, row["canonical"]) for i, q, row in zip(ids, sql, left, strict=True)]
        require(alter.digest(pairs) == module.REVIEWED, "unreviewed relation command")
        subset = [p for p in pairs if p[0] not in blocked]
        require(subset == [p for p, row in zip(pairs, left, strict=True) if row["static"]["status"] == "unsupported"]
                and len(subset) == size, "changed conditional ALTER population")
        groups.append(subset)
    a, s = groups
    return [p for p in a if p[0] not in alter.ALL_SPACES], s, [p for p in a if p[0] in alter.ALL_SPACES]


def patch(before, fields):
    rows = deepcopy(before)
    target, = [r for r in rows if r["name"] == fields["name"] and r["schema"] == fields["schema"]]
    if "column" in fields:
        col, = [c for c in target["columns"] if c["name"] == fields["column"] and c["ordinal"] == fields["ordinal"]]
        if "reset" not in fields:
            col["statistics"] = fields["statistics"]
        else:
            key = fields["reset"]
            require(key in ("compression", "storage") and fields["propagateToIndexes"] is True, fields)
            col[key] = col["defaultStorage"] if key == "storage" else ""
            for idx in target["indexes"]:
                if col["ordinal"] in idx["keys"]:
                    row, = [r for r in rows if r["schema"] == target["schema"] and r["name"] == idx["name"]]
                    pos = idx["keys"].index(col["ordinal"]) + 1
                    att, = [a for a in row["columns"] if a["ordinal"] == pos]
                    att[key] = col[key]
    elif "identity" in fields:
        require(fields["clearReplicaIndexes"] is True, fields)
        target["identity"] = fields["identity"]
        for idx in target["indexes"]:
            idx["replica"] = False
    elif "triggerMode" in fields:
        for trg in target["triggers"]:
            selected = fields.get("triggerSelection")
            if selected == "all" or (selected == "user" and not trg["internal"]) or trg["name"] == fields.get("triggerName"):
                trg["mode"] = fields["triggerMode"]
    elif "ruleMode" in fields:
        rule, = [r for r in target["rules"] if r["name"] == fields["ruleName"]]
        rule["mode"] = fields["ruleMode"]
    else:
        for k in ("rowSecurity", "forceSecurity"):
            if k in fields:
                target[k] = fields[k]
    return rows


def compare(args, path, db, group, env, rows, outcomes):
    before = setting.relations(db)
    original = typed(args.binary, path, [q for _, q, _ in rows], env)
    rendered = typed(args.binary, path, [c for _, _, c in rows], env)
    for (i, q, form), a, b in zip(rows, original, rendered, strict=True):
        case = group, i, q
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == form and
                a["static"] == b["static"], ("ALTER rendering", case))
        result = a["static"]
        for k in ("outputRelationSettings", "outputRelationAlterState"):
            require(k not in result, ("fabricated full projection", case))
        observed = setting.observe(db, q)
        require(observed == setting.observe(db, form), ("native mismatch", case))
        code, after = observed
        status = result["status"]
        outcomes.append((group, i, status, code))
        if args.baseline:
            require(status == "unsupported", ("earlier outcome", case, result))
            continue
        if status == "unsupported":
            require("relationSettingChange" not in result, case)
            continue
        require(result["externalConditions"], case)
        if code != "00000":
            require(status == "invalid" and result["diagnostic"]["code"] == "postgresql."+code
                    and "relationSettingChange" not in result, (case, code, result))
        else:
            require(status == "valid" and result["outputColumns"] == [], (case, result))
            if "relationSettingChange" in result:
                require(patch(before, result["relationSettingChange"]) == after, ("setting change", case))
            else:
                require(result["catalogUnchanged"] and before == after, ("unexpected change", case))
        if i in {227, 228, 229, 230, 225, 226, 231, 700, 736, 737, 738, 754, 757, 780, 796, 817,
                 840, 869, 871, 886, 920, 925, 941, 1012, 18206}:
            for text in (q, form):
                checked_report(args.binary, path, text, result)


def catalogs(args, path, db, a, s, outcomes):
    for label, setup in [
            ("absent", []), ("heap", setting.CATALOGS["present"]), ("other", setting.CATALOGS["other"]),
            ("limited", setting.CATALOGS["present"]), ("view", ["CREATE VIEW public.witness_1 AS SELECT 1::integer AS witness_1 WHERE false"]),
            ("unlogged", ["CREATE UNLOGGED TABLE public.witness_1(witness_1 integer)"])]:
        with db.transaction(force_rollback=True):
            db.execute(alter.OPTIONS)
            for stmt in setup:
                db.execute(stmt)
            if label == "limited":
                db.execute("GRANT SELECT ON public.witness_1 TO pg_monitor")
                db.execute("SET LOCAL ROLE pg_monitor")
            env = alter.snapshot(db)
            compare(args, path, db, "settings-"+label, env, s, outcomes)
            if label == "limited":
                db.execute("RESET ROLE")
                rights = setting.snapshot(db)
                db.execute("SET LOCAL ROLE pg_monitor")
                rights["relationSettings"].update(superuser=False, relations=setting.relations(db))
                compare(args, path, db, "alter-"+label, rights, a, outcomes)
            elif label in ("absent", "heap"):
                compare(args, path, db, "alter-"+label, setting.snapshot(db), a, outcomes)


def spaces(args, path, db, rows, outcomes):
    from psycopg import sql
    pg = [str(args.local_bin / "psql"), "-h", db.info.host, "-U", db.info.user, "-d", db.info.dbname]
    with TemporaryDirectory() as folder:
        for present in (False, True):
            if present:
                db.execute(sql.SQL("CREATE TABLESPACE witness_1 LOCATION {}").format(sql.Literal(folder)))
            try:
                state = session.settings(db, session.observe(db))
                state.update(phase="idle", snapshotTaken=False, hooks=hook_catalog(pg))
                require(("witness_1" in state["hooks"]["tablespaces"]) == present, "space observation")
                compare(args, path, db, "space-"+str(present), {"tables": [], "sessionSettings": state}, rows, outcomes)
                if not present:
                    for k, v in (("hooks", None), ("phase", "failed"), ("recovery", True)):
                        deferred(args.binary, path, {"tables": [], "sessionSettings": {**state, k: v}}, rows[0][1])
                    no_auth = {**state, "roles": []}
                    deferred(args.binary, path, {"tables": [], "sessionSettings": no_auth}, rows[0][1])
            finally:
                if present:
                    db.execute("DROP TABLESPACE witness_1")


def deferred(binary, path, env, text):
    result, = typed(binary, path, [text], env)
    report = result["static"]
    require(report["status"] == "unsupported" and
            all(k not in report for k in ("outputRelationSettings", "outputRelationAlterState",
                                          "relationSettingChange", "catalogUnchanged")),
            ("premature projected decision", text, report))


def guards(args, path, db):
    alter_cmd = "ALTER TABLE IF EXISTS witness_1 DETACH PARTITION witness_1"
    setting_cmd = "ALTER TABLE IF EXISTS witness_1 SET LOGGED"
    with db.transaction(force_rollback=True):
        db.execute(alter.OPTIONS)
        for env, key, query in [(alter.snapshot(db), "relationAlterState", setting_cmd),
                                (setting.snapshot(db), "relationSettings", alter_cmd)]:
            state = env[key]
            for k, v in (("rawModeVariables", ["x"]), ("conflicting", True)):
                deferred(args.binary, path, {**env, k: v}, query)
            for k, v in (("closedNames", []), ("searchPath", ["pg_temp", "public"]),
                         ("searchPath", ["public", "public"]), ("unexpected", 0)):
                deferred(args.binary, path, {**env, key: {**state, k: v}}, query)
        db.execute("CREATE TABLE public.witness_1(oldcol integer, witness_1 integer)")
        db.execute("ALTER TABLE public.witness_1 DROP COLUMN oldcol")
        env = alter.snapshot(db)
        state = env["relationAlterState"]
        require(state["relations"][0]["columns"][0]["ordinal"] == 2, "missing physical gap")
        deferred(args.binary, path, {"tables": [], "relationAlterState": {**state, "relationships": None}},
                 setting_cmd)
        for cmd in ["ALTER TABLE witness_1 SET UNLOGGED", "ALTER TABLE witness_1 ALTER ctid SET STATISTICS 5",
                    "ALTER TABLE witness_1 SET LOGGED, ENABLE TRIGGER hidden",
                    "ALTER TABLE witness_1 ALTER witness_1 SET COMPRESSION lz4"]:
            deferred(args.binary, path, env, cmd)
        controls = ["ALTER TABLE witness_1 SET LOGGED, ENABLE TRIGGER ALL",
                    "ALTER TABLE witness_1 ALTER witness_1 SET COMPRESSION DEFAULT",
                    "ALTER TABLE public.witness_1 ALTER witness_1 SET STATISTICS 20000",
                    "ALTER TABLE public.witness_1 SET LOGGED, ALTER witness_1 SET STATISTICS 5",
                    "ALTER TABLE public.witness_1 SET LOGGED, FORCE ROW LEVEL SECURITY",
                    "ALTER TABLE public.witness_1 SET LOGGED, ENABLE ROW LEVEL SECURITY",
                    "ALTER TABLE public.witness_1 SET WITHOUT OIDS",
                    "ALTER TABLE public.witness_1 ALTER oldcol SET STORAGE DEFAULT",
                    "ALTER TABLE public.witness_1 ALTER oldcol SET COMPRESSION DEFAULT"]
        extra = []
        forms = typed(args.binary, path, controls, {"tables": []})
        pairs = [(i, q, item["canonical"]) for i, (q, item) in enumerate(zip(controls, forms, strict=True))]
        compare(args, path, db, "attribute", env, pairs, extra)
        if not args.baseline:
            require(Counter(x[2] for x in extra) == {"valid": 7, "invalid": 2}, extra)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    outcomes = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        a, s, t = reviewed(args.binary, path)
        catalogs(args, path, db, a, s, outcomes)
        spaces(args, path, db, t, outcomes)
        guards(args, path, db)
    totals = Counter(r[2] for r in outcomes)
    digest = alter.digest(outcomes)
    if args.baseline:
        require(totals == {"unsupported": 846} and
                digest == "473525e802d7e3bf62fd8c7ba5c16f3f45d81bf90ff1b3d7ea6a9300f1db76b3",
                ("earlier ALTER decisions", totals, digest))
    else:
        require(totals == {"valid": 125, "invalid": 571, "unsupported": 150} and
                digest == "61c6dd834b3761fa3fc846574ed6ebca980302c50fd2d56ba576a0f2f052e51a",
                ("ALTER decisions and native outcomes", totals, digest))
        require(len({r[1] for r in outcomes if r[2] != "unsupported"}) == 205, "unresolved pair")
    print("PostgreSQL 16.15 ALTER lookup across 205 generated pairs, 846 registrations,"
          " nine physical-column controls and 21 guards", totals)


if __name__ == "__main__":
    main()
