#!/usr/bin/env python3
"""Compare conditional LOCK TABLE actions with PostgreSQL 16.15 and full transaction snapshots."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_transaction_control_cli import MODES, ROOT

UPSTREAM = "7fb8375f074fe228c80508a9cb5a9f404d6665c4096ade3964040ec20a3c4379"
PAIRS = "e67b6340860f97c6e3a269f160ee0b5453ea12901f18af7f0a1507c08f2147ec"
TREES = "7c9d7719a7033d1b67f599dfa0ae798cc1e4a7614f648fbb4766ba618c8bf216"
PRIOR = "6ac9336056bd12cf8ce370c50de2e9bd9c31275ca9837bb504aa5db85690fe49"
CONTROLS = [
    "LOCK TABLE ONLY (postgres.public.lock_tbl1), public.lock_tbl2 *, lock_tbl1 IN SHARE MODE NOWAIT",
    "LOCK TABLE otherdb.public.lock_tbl1", "LOCK missing_schema.t", "LOCK absent", "LOCK seq",
    "LOCK TABLE denied.lock_tbl1", "LOCK TABLE lock_tbl1, missing_schema.t", "LOCK TABLE v",
    "LOCK TABLE lock_tbl1, otherdb.public.t IN ACCESS SHARE MODE",
]
CONTROL_PAIRS = "7a15e5ba94fd36c24d9e82fdbc31787e73812228938ad4e69434fc4d41944f25"
CONTROL_TREES = "57173cd8abce4b4890f71970c050506c20bbf3f567d0e112c6164ed925e781d7"
CONTROL_PRIOR = "128a0b19714bbc9fd19a90aca47daa90a25359e82ce056e94a97621f2f8e9b68"
GRANTS = ["select", "insert", "update", "delete", "truncate"]
# Positions in ascending PostgreSQL lock mode order. Check every entry with
# two real backends before using it to interpret the compact result.
CONFLICTS = [(8,), (7, 8), (5, 6, 7, 8), (4, 5, 6, 7, 8),
             (3, 4, 6, 7, 8), (3, 4, 5, 6, 7, 8), tuple(range(2, 9)), tuple(range(1, 9))]
LOCK_NAMES = {"".join(w.title() for w in name.split()) + "Lock": name for name in MODES.values()}
READ_LOCKS = """SELECT relname, mode FROM pg_locks JOIN pg_class ON oid = relation
WHERE pid = pg_backend_pid() AND granted AND locktype = 'relation'
 AND relnamespace = 'public'::regnamespace ORDER BY relname,mode"""


def changed():
    corpus = ROOT / "fixtures/statement_families/concrete.jsonl"
    rows = [json.loads(line) for line in corpus.read_text().splitlines()]
    sources = [r["sql"] for r in rows if r["grammar_family"] == "LockStmt"]
    require(len(set(sources)) == 40 and digest(sources) == UPSTREAM, "LOCK population changed")
    return {q: ("valid", None) for q in sources}


def privileges(i):
    return GRANTS[0 if i == 0 else 1 if i < 3 else 2:]


def expected(lock):
    i = list(MODES).index(lock["mode"])
    return dict(kind="acquireTableLocks", requiredPhase="active", idle="25P01", failed="25P02",
                otherDatabase="0A000", missingSchema="3F000", missingRelation="42P01", wrongKind="42809",
                denied="42501", anyPrivilege=privileges(i),
                conflictingModes=[list(MODES.values())[j - 1] for j in CONFLICTS[i]],
                onConflict="55P03" if lock["nowait"] else "wait", onSuccess="addModeOnce")


def check_plan(row, lock):
    report = row["staticContract"]
    refs = [lock["first"], *lock["rest"]]
    targets = [dict(path=[r[k] for k in ("database", "schema", "name") if r[k] is not None],
                    inheritance=r["inheritance"]) for r in refs]
    require(row["status"] == report["status"] == "valid" and row["commandTag"] == "LOCK TABLE"
            and row["profile"] == "sqlean-pg16-transaction-control-v0.1"
            and row["outputColumns"] == [] and row["evidence"] == "declarative-derivation"
            and not {"diagnostic", "outputTransactionControl", "outputCatalog", "catalogUnchanged"} & row.keys()
            and report["operation"] == "lock" and report["kind"] == "transaction-prerequisites"
            and report["resolution"] == "conditional-lock" and report["stage"] == "catalog-check"
            and report["obligations"] == [dict(field="transactionControl", type="TransactionControlContract.State")]
            and report["conditions"] == row["externalConditions"] and report["conditions"]
            and report["mode"] == MODES[lock["mode"]] and report["nowait"] == lock["nowait"]
            and report["targets"] == targets and report["action"] == expected(lock), (row, lock))


def review(args, path, queries, pins):
    original = typed(args.binary, path, queries, {"tables": []})
    forms = [r["canonical"] for r in original]
    pairs = list(zip(queries, forms, strict=True))
    require(digest(pairs) == pins[0] and digest([r["ast"] for r in original]) == pins[1],
            "unreviewed lock statement or rendering")
    canonical = typed(args.binary, path, forms, {"tables": [], "rawModeVariables": []})
    rows = [r["static"] for r in original]
    if args.baseline:
        require(digest(rows) == pins[2] and all(r["status"] == "unsupported" for r in rows), "baseline drift")
    for a, b in zip(original, canonical, strict=True):
        require(all(a[k] == b[k] for k in ("canonical", "ast", "static")), "lock round trip")
        if not args.baseline:
            check_plan(a["static"], a["ast"]["transactionControl"]["command"]["lockTable"])
    direct(args.binary, path, [(i, q, c) for i, (q, c) in enumerate(pairs)], rows)
    return [dict(sql=q, canonical=c, plan=r["staticContract"]) for (q, c), r in zip(pairs, rows, strict=True)]


def observe(db, sql, phase="active", guest=False):
    import psycopg
    if phase != "idle":
        db.execute("BEGIN")
    try:
        if guest:
            db.execute("SET LOCAL ROLE visitor")
        if phase == "failed":
            try:
                db.execute("SELECT 1/0")
            except psycopg.errors.DivisionByZero:
                pass
        try:
            tag = db.execute(sql).statusmessage
        except psycopg.Error as exc:
            return exc.sqlstate, []
        require(tag == "LOCK TABLE", (sql, tag))
        return "00000", [(name, LOCK_NAMES[mode]) for name, mode in db.execute(READ_LOCKS)]
    finally:
        if phase != "idle":
            db.execute("ROLLBACK")


def native(db, case, code, locks=(), **kwargs):
    for sql in (case["sql"], case["canonical"]):
        result = observe(db, sql, **kwargs)
        require(result == (code, list(locks)), (sql, code, locks, result))


def inventory(names, phase="active", privileges=None):
    grants = GRANTS if privileges is None else privileges
    table_ids = [dict(name=n, schema="public") for n in names]
    relations = [dict(id=t, privileges=grants, held=[], others=[]) for t in table_ids]
    return dict(tables=[dict(**t, columns=[dict(name="id", type="int")]) for t in table_ids],
                transactionControl=dict(transaction=phase, database="postgres", schemas=["pg_catalog", "public"],
                                        searchPath=["pg_catalog", "public"], relations=relations, constraints=[]))


def registered(args, path, cases, schema):
    left = typed(args.binary, path, [r["sql"] for r in cases], schema)
    right = typed(args.binary, path, [r["canonical"] for r in cases], schema)
    for a, b in zip(left, right, strict=True):
        require(all(a[k] == b[k] for k in ("canonical", "ast", "static")), "registered round trip")
    return [item["static"] for item in left]


def replay(args, path, db, cases):
    from psycopg import sql
    names = sorted({row["plan"]["targets"][0]["path"][0] for row in cases})
    for phase, code in (("idle", "25P01"), ("failed", "25P02"), ("active", "42P01")):
        reports = registered(args, path, cases, inventory([], phase))
        for row, case in zip(reports, cases, strict=True):
            native(db, case, code, phase=phase)
            require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code,
                    (case, row))
    # In this completion even names spelled lock_viewN denote ordinary
    # tables. The view control below exercises a different completion.
    for name in names:
        db.execute(sql.SQL("CREATE TABLE public.{} (id int)").format(sql.Identifier(name)))
    db.execute("CREATE ROLE visitor")
    reports = registered(args, path, cases, inventory(names))
    for row, case in zip(reports, cases, strict=True):
        plan = case["plan"]
        name = plan["targets"][0]["path"][0]
        mode = plan["mode"]
        native(db, case, "00000", [(name, mode)])
        require(row["status"] == "valid" and "staticContract" not in row and
                [(r["id"]["name"], [MODES[m] for m in r["held"]])
                 for r in row["outputTransactionControl"]["relations"] if r["held"]] == [(name, [mode])],
                (case, row))
    return names


def matrices(db, cases):
    import psycopg
    by_mode = {r["plan"]["mode"]: r for r in cases if r["plan"]["nowait"]
               and r["plan"]["targets"][0]["path"] == ["lock_tbl1"]}
    require(set(by_mode) == set(MODES.values()), "incomplete NOWAIT inventory")
    acl = Counter()
    for grant in [None, *GRANTS]:
        if grant:
            db.execute(f"GRANT {grant} ON lock_tbl1 TO visitor")
        for i, mode in enumerate(MODES.values()):
            allowed = grant in privileges(i)
            code = "00000" if allowed else "42501"
            native(db, by_mode[mode], code, [("lock_tbl1", mode)] if allowed else [], guest=True)
            acl[code] += 1
        if grant:
            db.execute("REVOKE ALL ON lock_tbl1 FROM visitor")
    conflicts = Counter()
    with psycopg.connect(db.info.dsn, autocommit=True, prepare_threshold=None) as peer:
        require(peer.info.host == db.info.host and peer.info.backend_pid != db.info.backend_pid, "peer connection")
        for j, blocker in enumerate(MODES.values(), 1):
            with peer.transaction(force_rollback=True):
                peer.execute(f"LOCK lock_tbl1 IN {blocker} MODE")
                for i, mode in enumerate(MODES.values()):
                    blocked = j in CONFLICTS[i]
                    code = "55P03" if blocked else "00000"
                    native(db, by_mode[mode], code, [] if blocked else [("lock_tbl1", mode)])
                    conflicts[code] += 1
    return dict(privileges=acl, conflicts=conflicts)


def controls(args, path, db, names, checks):
    db.execute("CREATE SEQUENCE seq")
    db.execute("CREATE SCHEMA denied")
    db.execute("CREATE TABLE denied.lock_tbl1(id int)")
    db.execute("CREATE VIEW v AS SELECT id FROM lock_tbl1")
    codes = ("00000", "0A000", "3F000", "42P01", "42809", "42501", "3F000", "00000", "0A000")
    for i, (case, code) in enumerate(zip(checks, codes, strict=True)):
        locks = {0: [("lock_tbl1", "SHARE"), ("lock_tbl2", "SHARE")],
                 7: [("lock_tbl1", "ACCESS EXCLUSIVE"), ("v", "ACCESS EXCLUSIVE")]}
        native(db, case, code, locks.get(i, []), guest=i == 5)
    # The first target's ACL denial preempts a later schema failure.
    native(db, checks[6], "42501", guest=True)
    env = inventory(names)
    env["transactionControl"]["otherRelations"] = [
        dict(id=dict(name=n, schema="public"), kind=k) for n, k in (("v", "view"), ("seq", "sequence"))]
    env["transactionControl"]["schemas"].append("denied")
    env["transactionControl"]["unusableSchemas"] = ["denied"]
    reports = registered(args, path, checks, env)
    require(reports[0]["status"] == "valid" and
            [(r["id"]["name"], r["held"]) for r in reports[0]["outputTransactionControl"]["relations"] if r["held"]]
            == [("lock_tbl1", ["share"]), ("lock_tbl2", ["share"])], reports[0])
    for i in (1, 2, 3, 4, 5, 6, 8):
        require(reports[i]["status"] == "invalid" and reports[i]["diagnostic"]["code"] == "postgresql." + codes[i],
                reports[i])
    require(reports[7]["status"] == "unsupported" and reports[7]["diagnostic"]["code"] == "lock_expansion",
            reports[7])
    # Granting the same mode twice preserves the entire first successor.
    env["transactionControl"] = reports[0]["outputTransactionControl"]
    repeated, = registered(args, path, checks[:1], env)
    require(repeated == reports[0], repeated)
    held = inventory(names)
    target = next(r for r in held["transactionControl"]["relations"] if r["id"]["name"] == "lock_tbl1")
    target["others"] = ["accessExclusive"]
    nowait, waiting = registered(args, path, [checks[0], checks[6]], held)
    require(nowait["status"] == "invalid" and nowait["diagnostic"]["code"] == "postgresql.55P03"
            and waiting["status"] == "unsupported" and waiting["diagnostic"]["code"] == "lock_wait",
            (nowait, waiting))
    partial = [{"tables": [], "rawModeVariables": ["x"]}, {"tables": [], "currentDatabase": "postgres"},
               {"tables": [dict(name="lock_tbl1", schema="public", columns=[])]}]
    for schema in partial:
        row, = registered(args, path, checks[:1], schema)
        require(row["status"] == "unsupported" and row.get("staticContract", {}).get("resolution") != "conditional-lock",
                row)
    # The idle-transaction error precedes even the first target lookup.
    # A caller with an unspecified transaction state still needs a snapshot.
    queries = ["LOCK pg_temp.t", "LOCK lock_tbl1, pg_temp.t"]
    richer = typed(args.binary, path, queries, {"tables": [], "rawModeVariables": ["bound"]})
    probes = [dict(sql=q, canonical=item["canonical"]) for q, item in zip(queries, richer, strict=True)]
    opened = registered(args, path, probes, {"tables": [], "rawModeVariables": ["bound"]})
    compact = registered(args, path, probes, {"tables": []})
    previous = []
    for case, prior, row in zip(probes, opened, compact, strict=True):
        native(db, case, "25P01", phase="idle")
        require(prior["status"] == "unsupported" and prior["diagnostic"]["code"] == "transaction_control_environment"
                and "staticContract" not in prior, prior)
        if args.baseline:
            require(row["status"] == "unsupported", row)
            continue
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql.25P01"
                and row["snapshotObligation"] == prior["diagnostic"] and row["profile"] == prior["profile"]
                and "idle" in " ".join(row["externalConditions"]) and row["evidence"] == "none"
                and "outputTransactionControl" not in row, row)
        previous.append(dict(sorted(dict(prior, staticContract=row["staticContract"]).items())))
    if not args.baseline:
        require(digest(previous) == "3925544506a19d8e1627b91d56108e05f1bd2d4b13785cdd132f01e8ba0e0a03",
                "lock snapshot prerequisites changed")
        direct(args.binary, path, [(i, q["sql"], q["canonical"]) for i, q in enumerate(probes)], compact)
    return codes


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    sha = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        cases = review(args, path, list(changed()), (PAIRS, TREES, PRIOR))
        extra = review(args, path, CONTROLS, (CONTROL_PAIRS, CONTROL_TREES, CONTROL_PRIOR))
        with local_cluster(args.local_bin) as db:
            names = replay(args, path, db, cases)
            results = matrices(db, cases)
            codes = controls(args, path, db, names, extra)
    require(sha == hashlib.sha256(args.binary.read_bytes()).hexdigest(), "parser changed")
    report = dict(parserSha256=sha, postgres=160015, baseline=args.baseline, pairSha256=PAIRS,
                  treesSha256=TREES, cases=cases, names=names, matrices=results, controls=extra, controlStates=codes)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("40 LOCK commands in four contexts, 9 controls and two matrices", results)


if __name__ == "__main__":
    main()
