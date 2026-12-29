#!/usr/bin/env python3
"""Compare running-mode changes, ordered errors and savepoint state with PostgreSQL 16.15."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_transaction_cli import BASE
from check_transaction_mode_actions_cli import MODES
from check_vendored_postgresql_cli import collect

OBSERVED = "a3b1474918cbe1760bb46c61e9347266b7a08b08172fa6f9fbd3e75d9693594a"
PROFILE = "sqlean-pg16-running-modes-v0.1"
LABELS = dict(zip(["read uncommitted", "read committed", "repeatable read", "serializable"],
                  ["readUncommitted", "readCommitted", "repeatableRead", "serializable"], strict=True))
UPSTREAM = ["SET TRANSACTION " + q + ";" for q in (
    "ISOLATION LEVEL READ COMMITTED", "ISOLATION LEVEL REPEATABLE READ",
    "ISOLATION LEVEL SERIALIZABLE", "ISOLATION LEVEL SERIALIZABLE, READ ONLY, DEFERRABLE",
    "READ WRITE", "READ ONLY")]
GENERATED = {585: "SET TRANSACTION DEFERRABLE", 587: "SET LOCAL TRANSACTION DEFERRABLE",
             589: "SET SESSION TRANSACTION DEFERRABLE", 591: "SET TRANSACTION DEFERRABLE , DEFERRABLE",
             592: "SET TRANSACTION DEFERRABLE DEFERRABLE"}
SPECIAL = dict(BASE, isolation="serializable", readOnly=True, deferrable=True)
GUARDS = ["SET TRANSACTION DEFERRABLE", "SET TRANSACTION READ WRITE", "SET LOCAL TRANSACTION NOT DEFERRABLE",
          "SET SESSION TRANSACTION ISOLATION LEVEL SERIALIZABLE", "SET TRANSACTION READ ONLY, READ WRITE",
          "SET transaction_deferrable = on", "SET transaction_isolation FROM CURRENT"]


def cases():
    src = probes()
    require(all(src[k]["sql"] == v and src[k]["mode"] == "default" for k, v in GENERATED.items()),
            "reviewed generated commands changed")
    require(set(UPSTREAM) <= set(collect()[2]), "upstream transaction commands changed")
    # Keep the original spellings when an ordered mode vector occurs in both sets.
    result = {}
    for q in UPSTREAM + list(GENERATED.values()):
        rest = q.removesuffix(";").split("TRANSACTION ")[1]
        result[q.removesuffix(";")] = tuple(x.strip() for x in rest.replace("DEFERRABLE DEFERRABLE",
                                                                           "DEFERRABLE, DEFERRABLE").split(","))
    for scope in ("", "SESSION ", "LOCAL "):
        for n in (1, 2):
            for modes in product(MODES, repeat=n):
                if n == 2 and modes == ("DEFERRABLE", "DEFERRABLE") and not scope:
                    continue
                result.setdefault("SET " + scope + "TRANSACTION " + ", ".join(modes), modes)
        for modes in [("ISOLATION LEVEL READ COMMITTED", "READ ONLY", "READ WRITE"),
                      ("READ WRITE", "READ ONLY", "DEFERRABLE"), ("READ ONLY", "READ WRITE", "NOT DEFERRABLE")]:
            result["SET " + scope + "TRANSACTION " + ", ".join(modes)] = modes
        for name in ("transaction_isolation", "transaction_read_only", "transaction_deferrable"):
            choices = ["'" + v.upper() + "'" for v in LABELS] if name == "transaction_isolation" else ["'Ye'", "'of'", "0", "1"]
            for value in choices + ["'bad'", "DEFAULT", "on,off"]:
                result[f"SET {scope}{name} = {value}"] = None
            result[f"SET {scope}{name} FROM CURRENT"] = None
            result["RESET " + name] = None
    return result


def contexts():
    yield dict(phase="idle", defaults=BASE), []
    for current, start in [(BASE, "BEGIN"), (SPECIAL, "BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY DEFERRABLE")]:
        for snapshot, points in [(False, []), (True, []), (False, ["s"]), (True, ["s", "s"])]:
            stack = [dict(name=n, entry=current) for n in reversed(points)]
            state = dict(phase="active", defaults=BASE, current=current, snapshotTaken=snapshot, savepoints=stack)
            yield state, [start] + (["SELECT 1"] if snapshot else []) + ["SAVEPOINT " + p for p in points]
    # The inner name shadows the outer one. The two saved images differ.
    read = dict(BASE, readOnly=True)
    marks = [dict(name="s", entry=read), dict(name="s", entry=BASE)]
    yield dict(phase="active", defaults=BASE, current=read, snapshotTaken=False, savepoints=marks), [
        "BEGIN", "SAVEPOINT s", "SET TRANSACTION READ ONLY", "SAVEPOINT s"]
    yield dict(phase="failed", defaults=BASE, current=BASE, snapshotTaken=True, savepoints=[]), ["BEGIN", "SELECT 1/0"]


def settings(db):
    def show(name):
        return db.execute("SHOW transaction_" + name).fetchone()[0]
    return dict(isolation=LABELS[show("isolation")], readOnly=show("read_only") == "on",
                deferrable=show("deferrable") == "on")


def observe(db, before, setup, q):
    import psycopg
    try:
        for stage in setup:
            try:
                db.execute(stage)
            except psycopg.Error as exc:
                require(stage == "SELECT 1/0" and exc.sqlstate == "22012", (setup, exc))
        try:
            tag = db.execute(q).statusmessage
        except psycopg.Error as exc:
            return exc.sqlstate, None
        require(tag == "SET", (q, tag))
        actual = settings(db)
        if before["phase"] == "idle":
            require(actual == BASE, (q, actual))
            return "00000", before
        for sp in before["savepoints"]:
            db.execute("ROLLBACK TO " + sp["name"])
            require(settings(db) == sp["entry"], (q, sp))
            db.execute("RELEASE " + sp["name"])
        return "00000", dict(before, current=actual)
    finally:
        if before["phase"] != "idle":
            db.execute("ROLLBACK")


def first_failure(db, before, setup, modes):
    # Re-run prefixes in separate transactions. A failed SET aborts its block.
    for i in range(len(modes)):
        code, _ = observe(db, before, setup, "SET TRANSACTION " + ", ".join(modes[:i+1]))
        if code == "25001":
            return i
        require(code == "00000", (modes, i, code))
    raise AssertionError(modes)


def compare(before, sql, modes, row, state, after, index):
    require(row["profile"] == PROFILE and row["externalConditions"] and row["inputTransactionState"] == before,
            (sql, row))
    if state != "00000":
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + state
                and row["refutation"] == "running-transaction-modes" and "outputTransactionState" not in row
                and "commandTag" not in row and "outputColumns" not in row, (sql, before, state, row))
    else:
        require(row["status"] == "valid" and row["evidence"] == "declarative-derivation"
                and row["outputTransactionState"] == after and row["outputColumns"] == row["outputCollations"] == []
                and row["commandTag"] == "SET", (sql, before, after, row))
    require(row.get("failedModeIndex") == index, (sql, index, row))
    if modes and state != "25P02":
        require(row["transactionModes"] == list(modes), (sql, row))


def handoff(args, db, path):
    # Use the public transaction checker to roll back and release both
    # savepoints after a mode change. No post-state is synthesized here.
    state = dict(phase="idle", defaults=BASE)
    try:
        for sql in ["BEGIN", "SAVEPOINT s", "SAVEPOINT s", "SET LOCAL TRANSACTION READ ONLY",
                    "ROLLBACK TO s", "RELEASE s", "SET TRANSACTION READ ONLY", "RELEASE s",
                    "COMMIT AND CHAIN", "ROLLBACK"]:
            path.write_text(json.dumps(state))
            result = subprocess.run([args.binary, "--assurance", "contract", "--transaction-state", path, sql],
                                    capture_output=True, text=True, timeout=40, check=True)
            report = json.loads(result.stdout)
            state = report["outputTransactionState"]
            observed = db.execute(sql)
            require(report["commandTag"] == observed.statusmessage and
                    settings(db) == state.get("current", state["defaults"]), (sql, report))
        require(state == dict(phase="idle", defaults=BASE), state)
    finally:
        if state["phase"] != "idle":
            db.execute("ROLLBACK")


def run(args, db, root):
    path = root / "schema.json"
    state_path = root / "transaction.json"
    queries = cases()
    observations = []
    states = Counter()
    failures = Counter()
    db.prepare_threshold = None
    require(settings(db) == BASE, "unexpected backend defaults")
    for before, setup in contexts():
        schema = dict(tables=[], transactionState=before)
        state_path.write_text(json.dumps(before))
        docs = typed(args.binary, path, list(queries), schema)
        replay = typed(args.binary, path, [d["canonical"] for d in docs], schema)
        for j, ((sql, modes), doc, again) in enumerate(zip(queries.items(), docs, replay, strict=True)):
            row = doc["static"]
            require(doc["ast"] == again["ast"] and row == again["static"] and doc["canonical"] == again["canonical"],
                    (sql, doc, again))
            code, after = observe(db, before, setup, sql)
            require((code, after) == observe(db, before, setup, doc["canonical"]), (sql, before, code))
            index = None
            if code == "25001":
                index = first_failure(db, before, setup, modes) if modes else 0
                failures[index] += 1
            observations.append((before, sql, doc["canonical"], code, after, index))
            states[code] += 1
            if args.baseline:
                require(row["status"] == "unsupported" and row["diagnostic"]["code"] in ("guc_catalog", "guc_name"),
                        (sql, row))
                continue
            compare(before, sql, modes, row, code, after, index)
            if j < 11 or j % 53 == 0:
                checked = checked_report(args.binary, path, sql, row)
                for tier, expected in [("contract", row), ("checked", checked)]:
                    answer = subprocess.run([args.binary, "--assurance", tier, "--transaction-state", state_path, sql],
                                            capture_output=True, text=True, timeout=40)
                    require(answer.returncode == int(code != "00000") and json.loads(answer.stdout) == expected,
                            (sql, tier, answer.stdout, expected))
    require(len(queries) == 302 and len(observations) == 3322 and digest(observations) == OBSERVED,
            ("changed transaction inputs or observations", digest(observations)))
    require(states == {"00000": 1110, "22023": 180, "0A000": 120, "25001": 1610, "25P02": 302}
            and failures == {0: 1277, 1: 309, 2: 24}, (states, failures))
    from check_setting_prerequisites_cli import idle_lookup
    for q, d in zip(GUARDS, typed(args.binary, path, GUARDS, dict(tables=[])), strict=True):
        row = d["static"]
        if not args.baseline:
            row = idle_lookup(db, q, d["canonical"], row)
        require(row["status"] == "unsupported", d)
    if not args.baseline:
        handoff(args, db, state_path)
        for env in [dict(transactionState={}), dict(transactionState=dict(phase="idle", snapshotTaken=True)),
                    dict(transactionState=dict(phase="active"), sessionSettings={}),
                    dict(transactionState=dict(phase="active", savepoints=[dict(name="", entry=BASE)]))]:
            r = typed(args.binary, path, [GUARDS[0]], dict(tables=[], **env))[0]["static"]
            require(r["status"] == "invalid" and r["diagnostic"]["code"] == "environment.transaction-state", r)
    print("Running transaction modes", len(queries), len(observations), dict(states), dict(failures), digest(observations))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db:
        run(args, db, Path(root))


if __name__ == "__main__":
    main()
