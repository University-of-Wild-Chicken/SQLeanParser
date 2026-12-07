#!/usr/bin/env python3
"""Check one-phase transaction contracts against PostgreSQL in a disposable session."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_postgresql_cli import connection

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / ".lake/build/bin/sqlean"
PROFILE = "sqlean-pg16-transaction-v0.1"
BASE = {"isolation": "readCommitted", "readOnly": False, "deferrable": False}
ACTIVE = {"phase": "active"}
IDLE = {"phase": "idle"}


def structured(sql, *args, status=0):
    process = subprocess.run([str(EXE), *args, sql], capture_output=True, text=True, timeout=30)
    if process.returncode != status:
        raise AssertionError((sql, args, status, process.returncode, process.stderr, process.stdout))
    return json.loads(process.stdout)


class Client:
    def __init__(self, tmp):
        self.path = Path(tmp) / "state.json"

    def check(self, state, sql, success=True, tier="contract"):
        self.path.write_text(json.dumps(state))
        result = structured(sql, "--transaction-state", str(self.path), "--assurance", tier,
                            status=0 if success else 1)
        if result["profile"] != PROFILE:
            raise AssertionError(result)
        if success:
            if (result["status"] != ("valid" if tier == "contract" else "checked")
                    or result["outputColumns"] or result["outputCollations"]
                    or "catalogUnchanged" in result or not result["externalConditions"]):
                raise AssertionError(result)
        elif "outputTransactionState" in result:
            raise AssertionError(("rejection claims a completed transition", result))
        return result

    def registry(self):
        counts = Counter()
        stack = [{"name": name, "entry": BASE} for name in
                 ["q", "s", "two", "f", "x", "a", "s1", "sp", "one"]]
        for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines():
            row = json.loads(line)
            family, sql = row["grammar_family"], row["sql"]
            if family not in ("TransactionStmt", "TransactionStmtLegacy"):
                continue
            if row["raw_sql"] != sql or row["transformations"]:
                raise AssertionError(row["id"])
            if sql.upper().startswith(("PREPARE TRANSACTION", "COMMIT PREPARED", "ROLLBACK PREPARED")):
                counts["two-phase"] += 1
                continue
            upper = sql.lstrip().upper()
            state = IDLE if upper.startswith(("BEGIN", "START")) else {"phase": "active", "savepoints": stack}
            original = self.check(state, sql)
            rendered = structured(sql, "--render-assurance", "postgres")
            identity = structured(sql, "--render-assurance", "identity")
            if (rendered["sql"] != identity["sql"] or rendered["parameterMap"] or
                    rendered["profile"] != "sqlean-pg16-transaction-render-v0.1"):
                raise AssertionError(rendered)
            canonical = self.check(state, rendered["sql"], tier="checked")
            for key in ["outputTransactionState", "commandTag"]:
                if canonical[key] != original[key]:
                    raise AssertionError((sql, key, canonical, original))
            counts[family] += 1
        if counts != {"TransactionStmt": 47, "TransactionStmtLegacy": 12, "two-phase": 3}:
            raise AssertionError(counts)


def native_checks(client, psql):
    def observe(sqls):
        return subprocess.run([*psql, "-X", "-At", *[arg for sql in sqls for arg in ("-c", sql)]],
                              capture_output=True, text=True, timeout=30)

    version = observe(["SHOW server_version_num"])
    if int(version.stdout.strip()) // 10000 != 16:
        raise AssertionError(version.stdout)

    cases = [
        ["BEGIN WORK", "END WORK AND NO CHAIN"],
        ["START TRANSACTION ISOLATION LEVEL READ UNCOMMITTED, READ ONLY DEFERRABLE",
         "COMMIT TRANSACTION AND CHAIN"],
        ["BEGIN READ ONLY, READ WRITE ISOLATION LEVEL REPEATABLE READ NOT DEFERRABLE",
         "BEGIN ISOLATION LEVEL SERIALIZABLE", "ABORT WORK AND CHAIN"],
        ["BEGIN", "SAVEPOINT s", "BEGIN READ ONLY", "RELEASE s"],
        ["BEGIN", "SAVEPOINT s", "BEGIN READ ONLY", "COMMIT AND CHAIN"],
        ["BEGIN", "SAVEPOINT s", "BEGIN READ ONLY", "ROLLBACK AND CHAIN"],
        ["BEGIN", "SAVEPOINT a", "SAVEPOINT b", "SAVEPOINT a", "SAVEPOINT c", "ROLLBACK TO a",
         "RELEASE a", "ROLLBACK TO b", "RELEASE a"],
        ["BEGIN", 'SAVEPOINT U&"t!0042" UESCAPE \'!\'', 'ROLLBACK WORK TO SAVEPOINT "tB"'],
        ["BEGIN", "SAVEPOINT savepoint", "ROLLBACK TO SAVEPOINT", "RELEASE SAVEPOINT"],
        ["COMMIT"], ["ROLLBACK"],
    ]
    isolation = {"readCommitted": "read committed", "readUncommitted": "read uncommitted",
                 "serializable": "serializable", "repeatableRead": "repeatable read"}
    for sqls in cases:
        state = IDLE
        tags, rendered = [], []
        for sql in sqls:
            accepted = client.check(state, sql)
            tags.append(accepted["commandTag"])
            state = accepted["outputTransactionState"]
            rendered.append(structured(sql, "--render-assurance", "postgres")["sql"])
        current = state.get("current", BASE)
        expected = [*tags, isolation[current["isolation"]], "on" if current["readOnly"] else "off",
                    "on" if current["deferrable"] else "off"]
        for spelling in (sqls, rendered):
            observed = observe([*spelling, "SHOW transaction_isolation", "SHOW transaction_read_only",
                                "SHOW transaction_deferrable"])
            if observed.returncode or "ERROR:" in observed.stderr or observed.stdout.splitlines() != expected:
                raise AssertionError((sqls, spelling, expected, observed.stdout, observed.stderr))

    for prefix, state, command, error in [
        ([], IDLE, "COMMIT AND CHAIN", "transaction blocks"),
        ([], IDLE, "SAVEPOINT x", "transaction blocks"),
        (["BEGIN"], ACTIVE, "RELEASE x", "does not exist"),
        (["BEGIN", "SELECT 1"], {**ACTIVE, "snapshotTaken": True}, "BEGIN DEFERRABLE", "before any query"),
        (["BEGIN READ ONLY", "SELECT 1"], {**ACTIVE, "current": {**BASE, "readOnly": True}, "snapshotTaken": True},
         "BEGIN READ WRITE", "before any query"),
        (["BEGIN", "SAVEPOINT s"], {**ACTIVE, "savepoints": [{"name": "s", "entry": BASE}]},
         "BEGIN ISOLATION LEVEL SERIALIZABLE", "subtransaction"),
        (["BEGIN", "SELECT 1/0"], {"phase": "failed"}, "SAVEPOINT x", "transaction is aborted"),
    ]:
        client.check(state, command, success=False)
        observed = observe([*prefix, command])
        if not observed.returncode or error not in observed.stderr:
            raise AssertionError((prefix, command, observed.stderr))

    for command, preamble, state, tag, value in [
        ("COMMIT AND CHAIN", ["BEGIN READ ONLY", "SELECT 1/0"], {"phase": "failed"}, "ROLLBACK", "off"),
        ("ROLLBACK TO x", ["BEGIN", "SAVEPOINT x", "SELECT 1/0"],
         {"phase": "failed", "savepoints": [{"name": "x", "entry": BASE}]}, "ROLLBACK", "off"),
    ]:
        result = client.check(state, command)
        observed = observe([*preamble, command, "SHOW transaction_read_only"])
        if result["commandTag"] != tag or result["outputTransactionState"]["phase"] != "active":
            raise AssertionError(result)
        if observed.returncode or observed.stdout.splitlines()[-2:] != [tag, value] or "division by zero" not in observed.stderr:
            raise AssertionError((command, observed.stdout, observed.stderr))
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        client = Client(tmp)
        client.registry()
        if structured("BEGIN", "--assurance", "contract")["inputTransactionState"]["phase"] != "idle":
            raise AssertionError("default state must be disclosed as idle")
        for state in [{}, {"phase": "idle", "savepoints": []}, {"phase": "active", "snapshotTaken": "true"},
                      {"phase": "active", "current": {"read_only": True}},
                      {"phase": "failed", "savepoints": [{"name": "a", "entry": {}}]}]:
            if client.check(state, "BEGIN", success=False)["diagnostic"]["code"] != "environment.transaction-state":
                raise AssertionError(state)
        with connection(args) as psql:
            count = native_checks(client, psql)
    print(f"Passed 59 unchanged transaction sources, {count} original/canonical native sequences, "
          "7 native rejection cases and 2 aborted-transaction recovery cases.")


if __name__ == "__main__":
    main()
