#!/usr/bin/env python3
"""Replay explicit PG16.15 regression maintenance targets in a disposable local cluster.

VACUUM is top-level, so every executed source and printed statement is pinned
before starting the postmaster. No caller-supplied connection or SQL is used.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_installed_queries_cli import typed
from check_maintenance_production_pairs_cli import observe
from check_object_privileges_cli import projection, sorted_state
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_regression_tables_cli import INPUT, INPUT_SHA, describe

PROFILE = "sqlean-pg16-vacuum-analyze-v0.1"
FORMS = "4124b63f02d208b49e0755806fffaaac1260c8c8418747b1fb40578c3b7db408"
BOUNDARIES = "e43791c129d07744da56a8672a584239af4f8da74c1b9f543d64f338c32fe4be"
BEFORE = "afbd6f66078569c62d921e3a54328173cbb6177351ba4d05b1cf0d153fc8e35d"
RETAINED = "287a64ee1a1119b4c49e60fe5ae8b78569c6ee9a1d8581780a2be4f15ef59be5"
CASES = [(425, 65), (525, 55), (528, 65), (531, 75), (534, 85), (537, 107),
         (539, 139), (541, 142), (543, 165), (545, 168)]
ACTORS = {"owner": "admin_tester", "observer": "spectator"}
# The last four stay on the general option path, outside the new allowance.
EXTRA = {
    "qualified": "VACUUM (ANALYZE) public.onek;",
    "column": "VACUUM ANALYZE onek(unique1);",
    "missing-column": "VACUUM ANALYZE onek(missing_column);",
    "duplicate-column": "VACUUM ANALYZE onek(unique1, unique1);",
    "missing-relation": "VACUUM ANALYZE missing_table;",
    "repeated": "VACUUM ANALYZE onek, onek;",
    "explicit-on": "VACUUM (ANALYZE ON) onek;",
    "explicit-off": "VACUUM (ANALYZE OFF) onek;",
    "extra-option": "VACUUM (FREEZE, ANALYZE) onek;",
    "repeated-option": "VACUUM (ANALYZE, ANALYZE) onek;",
}
GENERAL = {"explicit-on", "explicit-off", "extra-option", "repeated-option"}
ERRORS = {"missing-column": "42703", "duplicate-column": "42701", "missing-relation": "42P01"}


def reviewed(binary, path, schema):
    path.write_text(json.dumps(schema))
    forms, sources = {}, []
    for index, line in CASES:
        filename = "select" if index == 425 else "test_setup"
        source = f"src/test/regress/sql/{filename}.sql"
        sql = (ROOT / "fixtures/statement_families/sources/postgres" / source).read_text().splitlines()[line-1].strip()
        sources.append([index, source, line, sql])
        forms[index] = sql
    forms.update(EXTRA)
    items = typed(binary, path, list(forms.values()))
    pairs = {label: (q, item["canonical"]) for (label, q), item in zip(forms.items(), items, strict=True)}
    require(fingerprint([row + [pairs[row[0]][1]] for row in sources]) == FORMS, "Changed regression commands")
    edges = fingerprint([[k, *pairs[k]] for k in EXTRA])
    require(edges == BOUNDARIES, ("Changed maintenance boundaries", edges))
    return pairs


def inventory(db, schema, actor):
    session, database, superuser, search, owner = db.execute("""
        SELECT session_user,current_database(),rolsuper,current_schemas(true),pg_get_userbyid(datdba)
        FROM pg_roles JOIN pg_database ON datname=current_database()
        WHERE rolname=current_user AND current_user=%s""", (actor,)).fetchone()
    roles = db.execute("SELECT rolname,pg_has_role(oid,'USAGE') FROM pg_roles ORDER BY rolname").fetchall()
    schemas = db.execute("SELECT nspname,has_schema_privilege(oid,'USAGE') FROM pg_namespace ORDER BY nspname").fetchall()
    registry = """SELECT 'table' AS kind, relname AS name, 'public' AS schema, relowner AS owner,
        coalesce(relacl,acldefault('r',relowner)) AS acl,
        ARRAY(SELECT attname::text FROM pg_attribute WHERE attrelid=c.oid AND attnum>0
              AND NOT attisdropped ORDER BY attnum) AS columns
        FROM pg_class c WHERE relnamespace='public'::regnamespace AND relkind='r' AND NOT relispartition
        UNION ALL SELECT 'database',datname,NULL,datdba,coalesce(datacl,acldefault('d',datdba)), '{}'
        FROM pg_database WHERE datname=current_database()"""
    catalog = sorted_state(db.execute(projection(registry)).fetchone()[0])
    objects = [o for o in catalog["objects"] if o["id"]["kind"] == "table"]
    tables = {t["name"]: [c["name"] for c in t["columns"]] for t in schema["tables"]}
    require({o["id"]["name"]: o["columns"] for o in objects} == tables
            and all(o["owner"] == ACTORS["owner"] for o in objects) and not superuser
            and owner == session == "sqlean_test" and database == "postgres", objects)
    access = dict(superuser=superuser, ownedRoles=[r for r, held in roles if held],
                  closedRelations=sorted([*tables, "missing_table"]))
    require(access["ownedRoles"] == [actor], access)
    state = dict(database=database, currentUser=actor, sessionUser=session, roles=[r for r, _ in roles],
                 namespaces=[s for s, _ in schemas], usableSchemas=[s for s, ok in schemas if ok],
                 searchPath=search, **catalog)
    return dict(schema, privilegeState=state, maintenanceAccess=access)


def counters(db, actor):
    db.execute("RESET ROLE")
    db.execute("SELECT pg_stat_force_next_flush()")
    db.execute("SELECT pg_stat_clear_snapshot()")
    counts = {t: (v, a) for t, v, a in db.execute("""SELECT relname,vacuum_count,analyze_count
        FROM pg_stat_user_tables WHERE schemaname='public' ORDER BY relname""")}
    db.execute("SET ROLE " + actor)
    require(len(counts) == 9, counts)
    return counts


def expected(label, sql, mode):
    target = sql.removesuffix(";").split()[-1].lower() if label not in EXTRA else "onek"
    count = 2 if label == "repeated" else 1
    vacuum = int(sql.startswith("VACUUM"))
    analyze = int("ANALYZE" in sql and label != "explicit-off")
    if label == "missing-relation":
        return "42P01", [], {}
    if mode == "observer":
        return "00000", ["01000"] * count, {}
    if label in ERRORS:
        # VACUUM commits its work before ANALYZE checks column names.
        return ERRORS[label], [], {target: [1, 0]}
    return "00000", [], {target: [vacuum * count, analyze * count]}


def reference(bins, schema, pairs):
    snapshots = {"tables": schema, "closed": dict(schema, routineRegistry=dict(searchPath=["public"], definitions=[]))}
    answers = {}
    with local_cluster(bins) as db:
        require(db.autocommit and db.info.server_version == 160015, "isolated PG16.15 primary required")
        db.execute("CREATE ROLE admin_tester; CREATE ROLE spectator; GRANT CREATE ON SCHEMA public TO admin_tester")
        db.execute("SET ROLE admin_tester")
        for table in schema["tables"]:
            cols = ", ".join(c["name"] + " " + c["type"] for c in table["columns"])
            db.execute("CREATE TABLE " + table["name"] + "(" + cols + ")")
        for mode, actor in ACTORS.items():
            db.execute("SET ROLE " + actor)
            rich = inventory(db, schema, actor)
            snapshots[mode] = dict(schema, privilegeState=rich["privilegeState"])
            snapshots[mode + "Access"] = rich
            answers[mode] = {}
            before = counters(db, actor)
            for label, pair in pairs.items():
                target = expected(label, pair[0], mode)
                for sql in pair:
                    require(describe(db, sql) == ["00000", []], ("Parse/Describe", sql))
                    state, warnings = observe(db, sql)
                    after = counters(db, actor)
                    changes = {t: [n-o for n, o in zip(now, before[t], strict=True)]
                               for t, now in after.items() if now != before[t]}
                    require((state, warnings, changes) == target, (mode, sql, state, warnings, changes, target))
                    before = after
                answers[mode][str(label)] = target
            require(rich == inventory(db, schema, actor), ("metadata changed", mode))
        db.execute("SET ROLE admin_tester")
        for label, _ in CASES:
            for sql in pairs[label]:
                with db.transaction(force_rollback=True):
                    obs = observe(db, sql)
                    require(obs == ("00000" if label == 425 else "25001", []), ("transaction", sql, obs))
    return snapshots, answers


def extended(mode, label):
    return mode.endswith("Access") and (label in EXTRA and label not in GENERAL or label in (539, 541, 543, 545))


def verify(doc, mode, label, answer, prior=False):
    state, warnings, delta = answer
    routed = mode.endswith("Access") and label not in GENERAL and not (prior and extended(mode, label))
    code = None
    if mode in ("tables", "closed"):
        code = "maintenance.catalog"
    elif not routed and (mode.startswith("observer") or label in ERRORS):
        code = "maintenance.target"
    elif state != "00000":
        code = "postgresql." + state
    status = "valid" if not code else "invalid" if code.startswith("postgresql.") else "unsupported"
    detail = (mode, label, doc, answer)
    require(doc["profile"] == PROFILE and doc["assurance"] == "declarative"
            and doc["status"] == status and doc.get("diagnostic", {}).get("code") == code, detail)
    if code:
        require(doc["evidence"] == "none" and not doc.keys() & {"maintenanceWork", "skippedMaintenance", "outputColumns"},
                detail)
        return
    target = "onek" if label in EXTRA else {425: "onek2", 525: "float8_tbl", 528: "int2_tbl", 531: "int4_tbl",
                                            534: "int8_tbl", 537: "text_tbl", 539: "onek", 541: "onek2",
                                            543: "tenk1", 545: "tenk2"}[label]
    obj = dict(kind="table", schema="public", name=target)
    work = dict(relation=obj, columns=["unique1"] if label == "column" else [])
    analyze = label not in (525, 528, 531, 534, 537, "explicit-off")
    require(doc["catalogUnchanged"] and doc["externalConditions"] and doc["evidence"] == "declarative-derivation"
            and doc["outputColumns"] == doc["outputCollations"] == [] and doc["typePrecision"] == "exact"
            and doc["analyze"] == analyze and doc.get("skippedMaintenance") == ([obj] * len(warnings) if routed else None)
            and doc["maintenanceWork"] == ([] if warnings else [work] * max(delta[target])), detail)


def direct(binary, path, pair, expected_doc=None, active=None):
    for sql in pair:
        for tier in ("contract", "checked"):
            args = [binary, "--schema", path, "--assurance", tier]
            if active:
                args += ["--transaction-state", active]
            p = subprocess.run(args, input=sql, text=True, capture_output=True, timeout=30)
            doc = json.loads(p.stdout)
            require(p.returncode == EXIT_CODES[doc["status"]] and not p.stderr, (sql, tier, doc, p.stderr))
            if expected_doc is None:
                expected_doc = doc
            wanted = expected_doc
            if tier == "checked":
                wanted = dict(expected_doc, assurance="executable")
                if wanted["status"] == "valid":
                    wanted.update(status="checked", typePrecision="family", evidence="checker-acceptance")
                elif wanted["status"] == "invalid":
                    wanted.update(status="rejected")
            require(doc == wanted, ("assurance", sql, tier, doc, wanted))
    return expected_doc


def replay(binary, root, pairs, snapshots, answers, prior, assurances):
    path = root / "schema.json"
    records = []
    for mode, schema in snapshots.items():
        path.write_text(json.dumps(schema))
        cases = {k: v for k, v in pairs.items() if mode.endswith("Access") or k not in EXTRA}
        left, right = [typed(binary, path, list(forms)) for forms in zip(*cases.values(), strict=True)]
        for (label, pair), a, b in zip(cases.items(), left, right, strict=True):
            doc = a["static"]
            require(a["canonical"] == b["canonical"] == pair[1] and a["ast"] == b["ast"] and doc == b["static"],
                    ("typed round trip", mode, label))
            command = a["ast"]["maintenance"]["command"]
            require(command["vacuum"] == (label != 425) and command["targets"], (label, command))
            if mode == "tables":
                require(doc["staticContract"]["command"] == command, (mode, label, doc))
            role = "observer" if mode.startswith("observer") else "owner"
            verify(doc, mode, label, answers[role][str(label)], prior)
            if assurances:
                direct(binary, path, pair, doc)
            records.append((mode, label, doc))
    return records


def transactions(binary, root, pairs, schema):
    # --transaction-state is a direct assurance option, separate from typed scripts.
    path, tx = root / "schema.json", root / "tx.json"
    path.write_text(json.dumps(schema))
    tx.write_text(json.dumps(dict(phase="active")))
    for label, _ in CASES:
        doc = direct(binary, path, pairs[label], active=tx)
        answer = ("00000", [], {"onek2": [0, 1]}) if label == 425 else ("25001", [], {})
        verify(doc, "ownerAccess", label, answer)


def run(args, root):
    binary, postgres = digest(args.binary), digest(args.local_bin / "postgres")
    require(digest(INPUT) == INPUT_SHA, "Changed inventory")
    schema = json.loads(INPUT.read_bytes())["schema"]
    pairs = reviewed(args.binary, root / "schema.json", schema)
    snapshots, answers = reference(args.local_bin, schema, pairs)
    if args.prior_binary:
        prior = replay(args.prior_binary, root, pairs, snapshots, answers, prior=True, assurances=False)
        require(fingerprint(prior) == BEFORE, "Changed previous checkpoint")
    now = replay(args.binary, root, pairs, snapshots, answers, prior=False, assurances=True)
    transactions(args.binary, root, pairs, snapshots["ownerAccess"])
    retained = [row for row in now if not extended(*row[:2])]
    require(len(now) == 80 and len(retained) == 60 and fingerprint(retained) == RETAINED,
            "Unrelated report changes")
    require(binary == digest(args.binary) and postgres == digest(args.local_bin / "postgres"), "Changed executable")
    counts = {mode: Counter(doc["status"] for key, label, doc in now if mode == key and label not in EXTRA)
              for mode in snapshots}
    edges = {mode: Counter(doc["status"] for key, label, doc in now if mode == key and label in EXTRA)
             for mode in ("ownerAccess", "observerAccess")}
    return dict(serverVersion=160015, postgresCommit=COMMIT, postgresSha256=postgres, binarySha256=binary,
                driverSha256=digest(Path(__file__)), inventorySha256=INPUT_SHA, regressionIndices=[i for i, _ in CASES],
                formsSha256=FORMS, boundariesSha256=BOUNDARIES, snapshotSha256=fingerprint(snapshots),
                nativeSha256=fingerprint(answers), native=answers, staticSha256=fingerprint(now),
                priorStaticSha256=BEFORE, priorBinarySha256=digest(args.prior_binary) if args.prior_binary else None,
                retainedSha256=RETAINED, counts=counts, boundaries=edges, typedContexts=len(now),
                typedChecks=len(now)*2, directAssuranceChecks=(len(now)+len(CASES))*4,
                topLevelCommands=4*len(pairs), activeTransactionCommands=2*len(CASES),
                regressionObserverSkipsResolved=[539, 541, 543, 545])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--prior-binary", type=Path)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = run(args, Path(tmp))
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Maintenance", report["counts"], report["boundaries"])


if __name__ == "__main__":
    main()
