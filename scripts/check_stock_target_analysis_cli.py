#!/usr/bin/env python3
"""Check PostgreSQL 16.15 relation lookup order and conditional stock judgments.

Only the frozen spellings below are executed, on a private postmaster.
Compare both the skipped-target and rejected-target paths. DECLARE needs a
transaction, whereas LOCK without a transaction fails before name lookup.
"""
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance


INDEX = Path(__file__).resolve().parents[1] / (
    "docs/corpus/typed-coverage-v0.37/2026-12-27-routine-analysis/open-statements.json")
INDEX_SHA = "39dd6ed9f5932acc19bf82c0b7e87b6487c882f699d7b12cd738ca30586a0156"
PRIOR = "35136b6f693f226e829e05ef208892e824b564957920719d8401c2f72142b675"
KINDS = set("""objectRemoval objectPrivileges cursor rule transactionControl commentOn view dropTable
               catalogObject withStatement foreignTable doOptions dropRoutine prepared""".split())
MODES = {"fresh": None, "explicit": {"tables": []}, "rich": {"tables": [], "rawModeVariables": ["v"]}}
RETAINED = {
    "fresh": (18, "758a38244b8ae0b1ba8cae8740ad34c048197d3d136065e8b82bd3971026305f"),
    "explicit": (5, "2485cb1c99f746f7b85700d05c286ac662b36f395ad5195d718c23d67f9ba674"),
    "rich": (40, "50ce8f8c6bb019f0456b35db0d1bcf2b8684a6671d338fad7c051f6d64316d04"),
}
EXPECTED = {
    "00000": [28, 88, 96, 148, 164, 178, 182, 204, 205],
    "0A000": [38, 116, 231], "3F000": [39, 108, 186, 225],
    "42P01": [78, 110, 125, 139, 142, 208, 215, 224, 238],
    "42703": [145], "42704": [240], "42883": [13, 75, 136, 158],
    "25P01": [19, 126, 220], "42601": [1, 104], "42809": [21],
    "22023": [95], "42804": [34], "42501": [239],
}


def population():
    require(digest(INDEX) == INDEX_SHA, "target inventory changed")
    index = json.loads(INDEX.read_bytes())
    rows = {i: r for i, r in enumerate(index["records"]) if r["kind"] in KINDS}
    ids = [i for group in EXPECTED.values() for i in group]
    require(index["binarySha256"] == PRIOR and len(rows) == len(ids) == 40 and set(rows) == set(ids),
            "unreviewed target statement")
    return rows


def rules(db):
    return db.execute("""
        SELECT ev_class::int, rulename, ev_type, is_instead, ev_enabled
        FROM pg_catalog.pg_rewrite WHERE ev_class='pg_catalog.pg_settings'::regclass
        ORDER BY rulename COLLATE "C"
    """).fetchall()


def observe(db, i, sql):
    import psycopg

    if i in (19, 21, 126, 148, 220):
        try:
            db.execute(sql)
        except psycopg.Error as e:
            return e.sqlstate
        return "00000"
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as e:
            return e.sqlstate
        if i == 28:
            require((12104, "r", "4", True, "O") in rules(db), ("rule registration", rules(db)))
        if i == 96:
            types, = db.execute("""SELECT parameter_types::oid[] FROM pg_catalog.pg_prepared_statements
                                   WHERE name = 'inferred'""").fetchone()
            require(types == [23, 23], ("parameter inference", types))
            db.execute("DEALLOCATE inferred")
        return "00000"


def native(bins, rows):
    expected = {i: code for code, ids in EXPECTED.items() for i in ids}
    with local_cluster(bins) as db:
        require(db.execute("""SELECT pg_my_temp_schema()=0 AND NOT current_setting('allow_system_table_mods')::bool
                            AND NOT EXISTS (SELECT FROM pg_foreign_server)""").fetchone() == (True,),
                "wrong stock profile")
        before = rules(db)
        for i, row in rows.items():
            for form in ("source", "canonical"):
                actual = observe(db, i, row[form])
                require(actual == expected[i], ("first error", i, form, actual, expected[i]))
        require(rules(db) == before and db.execute("SELECT pg_my_temp_schema()").fetchone() == (0,),
                "isolated observation leaked state")
        # The same SQL now refers to a real temporary table. No result
        # under the uninitialized-namespace premise applies here.
        with db.transaction(force_rollback=True):
            db.execute("CREATE TEMP TABLE t(x integer)")
            db.execute(rows[108]["source"])
            db.execute(rows[238]["source"])
    return expected


def verify(i, item, mode, doc, state):
    reason = item["open"][mode + ".outer"]
    key = "priorDiagnostic" if "targetAnalysis" in doc else "snapshotObligation"
    ok = state == "00000"
    require(doc[key]["code"] == reason and doc["externalConditions"] and
            doc["status"] == ("valid" if ok else "invalid") and
            doc.get("diagnostic", {}).get("code") == (None if ok else "postgresql." + state),
            ("new judgment", i, mode, doc))
    if key == "snapshotObligation":
        require(mode == "explicit", (i, doc))
        if i == 96:
            entry, = doc["outputPreparedState"]["statements"]
            require(entry["parameterTypes"] == ["INTEGER", "INTEGER"], entry)
        return "stock"
    a = doc["targetAnalysis"]
    require(doc["profile"] == "sqlean-pg16-initial-relation-target-v0.1"
            and a["sqlstate"] == (None if ok else state), (i, a))
    facts = a["facts"]
    if i == 28:
        new, = [r for r in facts["after"] if r not in facts["before"]]
        require(facts["relationOid"] == 12104 and new == dict(
            name="r", enabled="O", event="DELETE", instead=True, qualified=False,
            schema="pg_catalog", relation="pg_settings") and doc["catalogUnchanged"] is False, facts)
    elif a["phase"] in ("required", "if-exists", "range-table"):
        require(facts["skipped"] == ok and facts["target"] and
                (not ok or (a["phase"] == "if-exists" and doc["catalogUnchanged"])), facts)
        if i in (38, 116, 231):
            require(facts["failure"] == "database" and state == "0A000", facts)
        if i in (39, 108, 164, 182, 186, 225, 238):
            require(facts["failure"] == "schema" and facts["target"][0] == "pg_temp", facts)
    return a["phase"]


def run(args, path):
    rows = population()
    original = digest(args.binary)
    states = native(args.local_bin, rows)
    results, profiles = [], {}
    changed, direct = set(), 0
    for mode, schema in MODES.items():
        pairs = [typed(args.binary, path, [r[k] for r in rows.values()], schema) for k in ("source", "canonical")]
        retained, phases, codes = [], Counter(), Counter()
        for i, a, b in zip(rows, *pairs, strict=True):
            row = rows[i]
            doc = a["static"]
            rendered = deepcopy(doc)
            if i == 96 and "outputPreparedState" in rendered:
                entry, = rendered["outputPreparedState"]["statements"]
                require(entry["sql"] == row["source"], ("prepared text", entry))
                entry["sql"] = row["canonical"].removesuffix(";")
            require(a["source"] == row["source"] and a["canonical"] == b["canonical"] == row["canonical"]
                    and a["ast"] == b["ast"] and fingerprint(a["ast"]) == row["astSha256"]
                    and rendered == b["static"], ("target round trip", i, mode))
            results.append([mode, i, doc])
            if mode + ".outer" not in row["open"]:
                retained.append([i, doc])
                continue
            changed.add(i)
            phases[verify(i, row, mode, doc, states[i])] += 1
            codes[states[i]] += 1
            for form in ("source", "canonical"):
                for level in ("contract", "checked"):
                    got = assurance(args.binary, row[form], level, path if schema else None)
                    wanted = doc["status"] if level == "contract" else (
                        "checked" if states[i] == "00000" else "rejected")
                    require(got["status"] == wanted and all(got.get(key) == doc.get(key) for key in
                            ("profile", "targetAnalysis", "diagnostic", "priorDiagnostic", "snapshotObligation",
                             "staticContract", "externalConditions", "catalogUnchanged")),
                            ("direct report", mode, i, form, level, got))
                    direct += 1
        require((len(retained), fingerprint(retained)) == RETAINED[mode], ("prior results", mode))
        profiles[mode] = dict(resolved=sum(codes.values()), retained=len(retained), phases=phases, states=codes)
    require(len(changed) == 40 and direct == 228 and digest(args.binary) == original, "incomplete target replay")
    return dict(binarySha256=original, priorBinarySha256=PRIOR, driverSha256=digest(Path(__file__)),
                serverVersion=160015, postgresSha256=digest(args.local_bin / "postgres"), openStatementsSha256=INDEX_SHA,
                decisionsSha256=fingerprint(results), nativeSha256=fingerprint(sorted(states.items())), profiles=profiles,
                pairs=len(rows), assuranceChecks=direct)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(parents=True, exist_ok=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "target pairs,", report["assuranceChecks"], "direct checks")
