#!/usr/bin/env python3
"""Check phase, name lookup and symbolic constraint timing on an isolated PG 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_session_setting_pairs_cli import snapshot
from check_transaction_control_cli import ROOT
from check_transaction_prerequisites_cli import CONTROL, SETUP

REVIEWED = "9390077b1621d0eee18c08179447bc65e8d1e774ee46d10c26d7717f98fbcfaa"
QUALIFIED = [
    ("LOCK TABLE otherdb.missing.t NOWAIT", "0A000"),
    ("SET CONSTRAINTS otherdb.missing.c IMMEDIATE", "0A000"),
    ("LOCK TABLE postgres.missing.t", "3F000"),
    ("LOCK TABLE ONLY public.missing, otherdb.public.missing", "42P01"),
    ("SET CONSTRAINTS missing.c, otherdb.missing.c DEFERRED", "3F000"),
]
ALL = "SET CONSTRAINTS ALL DEFERRED"
NOW = "SET CONSTRAINTS ALL IMMEDIATE"
WARNING = "SET CONSTRAINTS can only be used in transaction blocks"


def sources():
    source = probes()
    generated = [source[i]["sql"] for i in CONTROL]
    upstream = []
    corpus = ROOT / "fixtures/statement_families/concrete.jsonl"
    for line in corpus.read_text().splitlines():
        row = json.loads(line)
        if row["grammar_family"] in {"LockStmt", "ConstraintsSetStmt"}:
            require(row["sql"] == row["raw_sql"], "rewritten lock input")
            upstream.append(row["sql"])
    require(len(upstream) == 47 and len(generated) == 22, "changed control population")
    return generated + upstream + [q for q, _ in QUALIFIED]


def namespace(db):
    schemas = [r[0] for r in db.execute("SELECT nspname FROM pg_namespace ORDER BY 1")]
    path = db.execute("SELECT current_schemas(true)").fetchone()[0]
    def objects(sql):
        return [list(pair) for pair in db.execute(sql)]
    return dict(creationSchema="public", namespaces=schemas, searchPath=path, createSchemas=schemas,
                relations=objects("SELECT nspname, relname FROM pg_class JOIN pg_namespace ON relnamespace = pg_namespace.oid ORDER BY 1,2"),
                types=objects("SELECT nspname, typname FROM pg_type JOIN pg_namespace ON typnamespace = pg_namespace.oid ORDER BY 1,2"))


def expect(q, phase):
    if phase == "failed":
        return "25P02"
    lock = q.upper().startswith("LOCK")
    if phase == "idle" and lock:
        return "25P01"
    if q in dict(QUALIFIED):
        return dict(QUALIFIED)[q]
    if lock:
        return "42P01"
    if q.rstrip(";") == ALL or (q.rstrip(";") == NOW and phase == "idle"):
        return "00000"
    if q.lower().startswith("set constraints fkpart3."):
        return "3F000"
    return None


def run_native(db, q, phase, notices, dangling=False):
    import psycopg
    if phase != "idle":
        db.execute("BEGIN")
    try:
        if phase == "failed":
            try:
                db.execute("SELECT 1/0")
            except psycopg.errors.DivisionByZero:
                pass
        if dangling:
            db.execute(ALL)
            db.execute("INSERT INTO child VALUES (91)")
        notices.clear()
        try:
            tag = db.execute(q).statusmessage
        except psycopg.Error as exc:
            return exc.sqlstate
        require(tag == "SET CONSTRAINTS" and notices == ([WARNING] if phase == "idle" else []),
                (q, phase, tag, notices))
        return "00000"
    finally:
        if phase != "idle":
            db.execute("ROLLBACK")


def check(args, path, env, queries, expected, phase):
    a = typed(args.binary, path, queries, env)
    pairs = [(i, q, x["canonical"]) for i, (q, x) in enumerate(zip(queries, a, strict=True))]
    b = typed(args.binary, path, [c for _, _, c in pairs], env)
    sample = {}
    for (i, q, c), left, right, code in zip(pairs, a, b, expected, strict=True):
        row = left["static"]
        require(left["ast"] == right["ast"] and row == right["static"] and right["canonical"] == c,
                ("unstable transaction command", q, phase))
        sample.setdefault(code, i)
        if not args.baseline and q == NOW and env == dict(tables=[]):
            # The compact lookup assumes there are no pending events. The
            # dangling-key counterexample below exercises that condition.
            from check_transaction_lookup_cli import inspect
            require(row["status"] == "valid" and row["externalConditions"], row)
            inspect(row, dict(state="00000", phase="active"))
            continue
        if args.baseline or code is None:
            require(row["status"] == "unsupported", (q, phase, row))
            continue
        r = row["staticContract"]
        success = code == "00000"
        status = "valid" if success else "invalid"
        require(row["status"] == r["status"] == status and r["resolution"] == "transaction-action"
                and r["phase"] == phase and r["obligations"] == [] and r["conditions"]
                and r["operation"] == ("lock" if q.upper().startswith("LOCK") else "constraints")
                and "outputTransactionControl" not in row, (q, phase, row))
        if success:
            require(r["action"] == dict(kind="setAll", deferred=q.rstrip(";") == ALL)
                    and r["all"] and r["targets"] == [] and row["commandTag"] == "SET CONSTRAINTS"
                    and row["resultRows"] == [] and row.get("warnings") ==
                    {"active": [], "idle": [WARNING]}.get(phase), (phase, q, row))
        else:
            require(row["diagnostic"]["code"] == "postgresql." + code and
                    r["action"] == dict(kind="refuse", sqlState=code) and "commandTag" not in row,
                    (phase, q, row))
    direct(args.binary, path, [pairs[i] for i in sample.values()], [a[i]["static"] for i in sample.values()])
    return pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    queries = sources()
    counts = Counter()
    guards = 0
    notices = []
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        path = Path(root) / "input.json"
        state = snapshot(db, args.local_bin)
        db.add_notice_handler(lambda msg: notices.append(msg.message_primary))
        names = namespace(db)
        for phase in ["failed", "idle", "active"]:
            env = dict(tables=[], sessionSettings=dict(state, phase=phase), currentDatabase=db.info.dbname,
                       tableNamespace=names)
            expected = [expect(q, phase) for q in queries]
            pairs = check(args, path, env, queries, expected, phase)
            require(digest(pairs) == REVIEWED, ("unreviewed control inputs", digest(pairs)))
            for (_, q, c), code in zip(pairs, expected, strict=True):
                if code is None:
                    guards += 1
                    continue
                for form in [q, c]:
                    actual = run_native(db, form, phase, notices)
                    require(actual == code, (phase, q, form, actual, code))
                counts[code] += 1
        db.execute(SETUP)
        live = [ALL, QUALIFIED[1][0]]
        pairs = check(args, path, dict(tables=[], currentDatabase=db.info.dbname), live,
                      ["00000", "0A000"], "live")
        for i, q, c in pairs:
            code = ["00000", "0A000"][i]
            for phase in ["idle", "active"]:
                for form in [q, c]:
                    require(run_native(db, form, phase, notices) == code, ("live action", q))
            counts[code] += 1
        env = dict(tables=[], sessionSettings=dict(state, phase="active"), tableNamespace=namespace(db))
        for q in ["LOCK witness_1, missing.t", "LOCK pg_temp.missing", NOW,
                  "SET CONSTRAINTS witness_1, missing.c DEFERRED"]:
            check(args, path, env, [q], [None], "active")
            guards += 1
        for extra in [dict(sessionSettings=dict(state, phase="unknown")),
                      dict(sessionSettings=dict(state, recovery=True)),
                      dict(sessionSettings=dict(state, phase="idle", snapshotTaken=True)),
                      dict(tableNamespace=dict(names, searchPath=["missing"])), dict(currentDatabase=""),
                      dict(rawModeVariables=["unregistered"])]:
            check(args, path, dict(tables=[], **extra), [ALL], [None], "live")
            guards += 1
        for _, q, c in check(args, path, dict(tables=[]), [ALL, NOW], ["00000", None], "live"):
            for form in [q, c]:
                require(run_native(db, form, "active", notices) == "00000", ("empty events", q))
                require(run_native(db, form, "active", notices, dangling=True) ==
                        ("00000" if q == ALL else "23503"), ("retroactive check", form))
        counts["00000"] += 1
        guards += 1
    print("Transaction actions", dict(sorted(counts.items())), "guards", guards, REVIEWED)


if __name__ == "__main__":
    main()
