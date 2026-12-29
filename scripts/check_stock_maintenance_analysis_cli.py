#!/usr/bin/env python3
"""Check standalone PostgreSQL 16.15 CLUSTER, REINDEX and ANALYZE against stock catalogs."""
from collections import Counter
from contextlib import nullcontext
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_catalog_maintenance_cli import expected, inventory
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest
from check_sql_polymorphic_families_cli import assurance

BASE = Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37/2026-12-27-routine-analysis"
INDEX = "39dd6ed9f5932acc19bf82c0b7e87b6487c882f699d7b12cd738ca30586a0156"
INPUTS = "9f8a8c6bc894b66b051e4cd73a836b5595a2f8c07d2f91e2781bee551c2fd797"
PRIOR_BINARY = "35136b6f693f226e829e05ef208892e824b564957920719d8401c2f72142b675"
PRIOR = {
    "explicit": (10, "4108817025b64acf9bbd769bb841ece465d58dc61f82fbdc5889bc76e78dabac"),
    "rich": (12, "7d41cef50402b524bcf2cb1415b9cf13f05fd43b76375baeb49d3d523498b627"),
}
OPEN = {
    "fresh": (12, "c75559055e801f02784dc9c5023307985b1e1b46cc676f01a438269c65620687"),
    "explicit": (2, "9991ae16cf2042bb1016e60f50b3574a13f8108a0208658fe96cda68de069113"),
}
NATIVE = "e947519402af9b03c65f968f47b71cf8a957e71ef979047d925f8355588e89ee"
PROFILE = "sqlean-pg16-initial-maintenance-v0.1"
MODES = {"fresh": None, "explicit": {"tables": []}, "rich": {"tables": [], "rawModeVariables": ["x"]}}


def key(row):
    return f"{row['sqlSha256']}:{row['ordinal']}"


def reviewed(binary, path):
    index = BASE / "open-statements.json"
    require(digest(index) == INDEX, "changed prior inventory")
    prior = json.loads(index.read_bytes())
    rows = [r for r in prior["records"] if r["kind"] in ("maintenance", "indexMaintenance")]
    pairs = [(key(r), r["source"], r["canonical"]) for r in rows]
    require(prior["binarySha256"] == PRIOR_BINARY and len(rows) == 12 and fingerprint(pairs) == INPUTS,
            "unreviewed maintenance statements")
    docs = typed(binary, path, [r["source"] for r in rows], None)
    for r, doc in zip(rows, docs, strict=True):
        require(sha(r["source"]) == r["statementSha256"] and fingerprint(doc["ast"]) == r["astSha256"]
                and doc["canonical"] == r["canonical"], ("changed target", key(r)))
    return rows, [doc["ast"] for doc in docs]


def plan(ast, heaps, indexes):
    """Resolve direct index membership from the live pg_index inventory."""
    requested = space = None
    if "maintenance" in ast:
        target, = ast["maintenance"]["command"]["targets"]
        ref = target["relation"]
        action, scope, name, heap, index = "analyze", "table", ref["name"], None, None
    else:
        action, scope, name, heap, index = expected(ast, heaps, indexes)
        cmd = ast["indexMaintenance"]["command"][action]
        if action == "cluster":
            ref, requested = cmd["relation"]
        elif scope == "schema":
            ref = {"name": name}
        else:
            ref = cmd["target"][scope]["ref"]
            opt, = cmd["options"]
            require(opt["name"] == "tablespace", ast)
            space = opt["value"]["text"]["value"]
    path = [ref[k] for k in ("database", "schema", "name") if ref.get(k)]
    return dict(action=action, scope=scope, target=name, heap=heap, index=index, path=path,
                requestedIndex=requested, tablespace=space, topLevelRequired=scope == "schema")


def observe(db, sql, work):
    import psycopg
    before, _, marker = inventory(db)
    require(db.autocommit and marker is None, "noninitial transaction or marker")
    state = None
    try:
        cur = db.execute(sql)
    except psycopg.Error as err:
        require(err.sqlstate, (sql, err))
        state = err.sqlstate
    else:
        require(cur.statusmessage == work["action"].upper(), cur.statusmessage)
    after, _, selected = inventory(db)
    require(before == after and (selected is None or
            (state is None and work["action"] == "cluster" and selected == work["index"]["oid"])),
            ("unrelated catalog changes", sql))
    if work["topLevelRequired"]:
        try:
            with db.transaction(force_rollback=True):
                db.execute(sql)
        except psycopg.Error as err:
            require(err.sqlstate == "25001", ("unexpected in-block error", err))
        else:
            raise AssertionError("REINDEX SCHEMA unexpectedly succeeded in a transaction block")
    return dict(work, sqlstate=state, clusteredBefore=marker, clusteredAfter=selected)


def native(bins, rows, asts):
    results, temp = [], []
    with local_cluster(bins) as db:
        heaps, indexes, marker = inventory(db)
        require(len(heaps) == 66 and len(indexes) == 126 and marker is None, "unexpected initial catalog")
        for row, ast in zip(rows, asts, strict=True):
            work = plan(ast, heaps, indexes)
            if work["action"] == "analyze" and work["path"][0] == "pg_temp":
                temp.append(row)
            # Never reuse a backend once CLUSTER can have published a new marker.
            writes = work["action"] == "cluster" and work["index"] and not work["heap"]["shared"]
            observations = []
            for spelling in ("source", "canonical"):
                with (local_cluster(bins) if writes else nullcontext(db)) as conn:
                    observations.append(observe(conn, row[spelling], work))
            require(observations[0] == observations[1], ("native rendering", key(row)))
            results.append(observations[0])
        # Initializing this backend's namespace changes name lookup, even
        # though the application's permanent table inventory is still empty.
        target, = temp
        with db.transaction(force_rollback=True):
            db.execute("CREATE TEMP TABLE t(x int)")
            for spelling in ("source", "canonical"):
                require(db.execute(target[spelling]).statusmessage == "ANALYZE", key(target))
    return results


def compare(doc, work, reason):
    """Compare an effect or failure at the same catalog and transaction site."""
    if reason:
        require(doc["profile"] == PROFILE and doc["priorDiagnostic"]["code"] == reason
                and doc["maintenanceAnalysis"] == work and "catalogMaintenance" not in doc,
                ("maintenance resolution", doc, work))
        conditions = " ".join(doc["externalConditions"])
        require(all(t in conditions for t in ("16.15", "sqlean_test", "No clustered markers",
                                              "outside a transaction block", "pg_temp does not exist",
                                              "public schema contains no relations")), conditions)
    else:
        # Earlier compact decisions keep their original inventory projection.
        base = {k: v for k, v in work.items() if k not in ("requestedIndex", "path", "tablespace", "topLevelRequired")}
        require(doc["catalogMaintenance"] == base and "maintenanceAnalysis" not in doc, (doc, base))
    if work["sqlstate"]:
        require(doc["status"] == "invalid" and doc["evidence"] == "none"
                and doc["diagnostic"]["code"] == "postgresql." + work["sqlstate"]
                and "catalogUnchanged" not in doc and not any(k.startswith("output") for k in doc), doc)
    else:
        require(doc["status"] == "valid" and doc["evidence"] == "declarative-derivation"
                and doc["outputColumns"] == doc["outputCollations"] == [] and doc["typePrecision"] == "exact"
                and "outputCatalog" not in doc and "diagnostic" not in doc, doc)
        if reason:
            require(doc["catalogUnchanged"] is (work["clusteredBefore"] == work["clusteredAfter"]), doc)


def tiers(binary, path, row, doc):
    checked = dict(doc, assurance="executable", status={
        "valid": "checked", "invalid": "rejected", "unsupported": "unsupported"}[doc["status"]])
    if doc["status"] == "valid":
        checked.update(typePrecision="family", evidence="checker-acceptance")
    for form in ("source", "canonical"):
        for tier, want in (("contract", doc), ("checked", checked)):
            got = assurance(binary, row[form], tier, path)
            require(got == want, ("assurance drift", key(row), form, tier, got, want))


def run(args, path):
    binary = args.binary.resolve()
    before = digest(binary)
    rows, asts = reviewed(binary, path)
    observations = native(args.local_bin.resolve(), rows, asts)
    require(fingerprint(observations) == NATIVE, "changed PostgreSQL maintenance outcomes")
    decisions, profiles, resolved, direct = [], {}, set(), 0
    for mode, schema in MODES.items():
        left, right = [typed(binary, path, [r[f] for r in rows], schema) for f in ("source", "canonical")]
        retained, pending = [], []
        states = Counter()
        for row, work, a, b in zip(rows, observations, left, right, strict=True):
            ident = key(row)
            require(a["source"] == row["source"] and a["canonical"] == b["canonical"] == row["canonical"]
                    and a["ast"] == b["ast"] and fingerprint(a["ast"]) == row["astSha256"]
                    and a["static"] == b["static"], ("maintenance round trip", ident, mode))
            doc = a["static"]
            decisions.append([mode, ident, doc])
            tiers(binary, path if schema else None, row, doc)
            direct += 4
            reason = row["open"].get(mode + ".outer")
            if mode == "rich":
                require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == row["open"]["fresh.outer"]
                        and "maintenanceAnalysis" not in doc and "catalogMaintenance" not in doc, doc)
            else:
                compare(doc, work, reason)
            if reason:
                resolved.add(ident)
                pending.append([ident, doc["priorDiagnostic"], doc.get("staticContract")])
                states[work["sqlstate"] or "00000"] += 1
            else:
                retained.append([ident, doc])
        if mode in PRIOR:
            require((len(retained), fingerprint(retained)) == PRIOR[mode], ("prior report drift", mode))
        if mode in OPEN:
            require((len(pending), fingerprint(pending)) == OPEN[mode], ("prior obligation drift", mode))
        profiles[mode] = dict(retained=len(retained), resolved=len(pending), states=states)
    require(len(resolved) == 12 and direct == 144 and digest(binary) == before, "maintenance replay incomplete")
    return dict(binarySha256=before, priorBinarySha256=PRIOR_BINARY, serverVersion=160015,
                postgresSha256=digest(args.local_bin / "postgres"), driverSha256=digest(Path(__file__)),
                nativeSha256=NATIVE, inputsSha256=INPUTS, openStatementsSha256=INDEX, pairs=len(rows),
                decisionsSha256=fingerprint(decisions), profiles=profiles, assuranceChecks=direct,
                nativeCommands=2 * len(rows), transactionRefusals=2, temporaryNamespaceAcceptances=2)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as tmp:
        report = run(opts, Path(tmp) / "schema.json")
    if opts.report_json:
        opts.report_json.parent.mkdir(exist_ok=True, parents=True)
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "maintenance pairs,", report["assuranceChecks"], "direct checks")
