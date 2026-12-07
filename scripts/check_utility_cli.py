#!/usr/bin/env python3
"""Check typed PostgreSQL utility statements and authored native controls."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

from check_postgresql_cli import connection, run

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / ".lake/build/bin/sqlean"
PROFILE = "sqlean-pg16-utility-v0.1"
SOURCE_COUNTS = {"CheckPointStmt": 1, "DiscardStmt": 3, "ListenStmt": 3,
                 "NotifyStmt": 3, "UnlistenStmt": 2}


def report(sql, *args, code=0):
    result = subprocess.run([str(EXE), *args, sql], capture_output=True, text=True, timeout=30)
    if result.returncode != code:
        raise AssertionError((sql[:100], args, result.returncode, result.stderr))
    return json.loads(result.stdout)


def certificate(sql):
    result = report(sql, "--assurance", "contract")
    if (result["status"], result["profile"], result["evidence"], result["outputColumns"],
        result["outputCollations"]) != ("valid", PROFILE, "declarative-derivation", [], []):
        raise AssertionError((sql, result))
    if not result.get("externalConditions") or "catalogUnchanged" in result:
        raise AssertionError(("unexpected execution or catalog claim", result))
    checked = report(sql, "--assurance", "checked")
    if checked["status"] != "checked" or checked["outputColumns"] != []:
        raise AssertionError(checked)
    postgres = report(sql, "--render-assurance", "postgres")
    identity = report(sql, "--render-assurance", "identity")
    if postgres["sql"] != identity["sql"] or postgres["parameterMap"] or postgres["status"] != "rendered":
        raise AssertionError(postgres)
    return postgres["sql"]


def check_sources():
    counts = Counter()
    for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines():
        row = json.loads(line)
        family = row["grammar_family"]
        if family in SOURCE_COUNTS:
            if row["sql"] != row["raw_sql"] or row["transformations"]:
                raise AssertionError(("transformed source", row["id"]))
            certificate(row["sql"])
            counts[family] += 1
    if counts != SOURCE_COUNTS:
        raise AssertionError(counts)
    return counts.total()


def native_checks(psql):
    def execute(sql, success=True):
        result = subprocess.run([*psql, "-X", "-Atq", "-v", "ON_ERROR_STOP=1", "-c", sql],
                                capture_output=True, text=True, timeout=30)
        if (result.returncode == 0) != success:
            raise AssertionError((sql[:110], result.stderr))
        return result.stdout.rstrip("\n"), result.stderr

    version, _ = execute("SHOW server_version_num")
    if int(version) // 10000 != 16 or execute("SHOW block_size")[0] != "8192":
        raise AssertionError(("expected PostgreSQL 16 with 8 KiB pages", version))
    forms = ["LISTEN MiXeD", 'UNLISTEN "Mixed"', "UNLISTEN *", "NOTIFY channel",
             "NOTIFY channel, ''", "NOTIFY channel, $data$a'b$data$", "CHECKPOINT",
             "DISCARD ALL", "DISCARD TEMP", "DISCARD TEMPORARY", "DISCARD PLANS", "DISCARD SEQUENCES"]
    for sql in forms:
        canonical = certificate(sql)
        for spelling in (sql, canonical):
            if execute(spelling)[0]:
                raise AssertionError(("utility unexpectedly returned rows", sql))
    for spelling in ["LISTEN U&\"!0061B\" UESCAPE '!'", "LISTEN " + "a" * 62 + "é"]:
        canonical = certificate(spelling)
        expected = "aB" if "UESCAPE" in spelling else "a" * 62
        for listened in [spelling, canonical]:
            # LISTEN takes effect at commit. Use separate top-level commands in one session.
            result = run([*psql, "-X", "-Atq", "-v", "ON_ERROR_STOP=1",
                          "-c", listened, "-c", "SELECT pg_listening_channels()"])
            if result.stdout.strip() != expected:
                raise AssertionError((listened, result.stdout))
    notifications = [("NOTIFY test, $data$a'b$data$", "a'b"),
                     ("NOTIFY test, U&'!D83D' -- continue\n'!DE00' UESCAPE '!'", "😀"),
                     ("NOTIFY test, E'\\xC3\\xA9'", "é")]
    for original, payload_text in notifications:
        for spelling in [original, certificate(original)]:
            result = run([*psql, "-X", "-At", "-v", "ON_ERROR_STOP=1", "-c", "LISTEN test",
                          "-c", spelling, "-c", "SELECT 1"])
            expected = f'Asynchronous notification "test" with payload "{payload_text}" received'
            if expected not in result.stdout:
                raise AssertionError((spelling, result.stdout))
    payload = "é" * 3999 + "x"
    sql = "NOTIFY c, '" + payload + "'"
    execute(certificate(sql))
    too_long = sql[:-1] + "x'"
    invalid = report(too_long, "--assurance", "contract", code=1)
    if invalid["status"] != "invalid" or invalid["diagnostic"]["code"] != "utility.operands":
        raise AssertionError(("oversize payload", invalid))
    if "payload string too long" not in execute(too_long, False)[1]:
        raise AssertionError("native NOTIFY payload boundary changed")
    if "transaction block" not in execute("BEGIN; DISCARD ALL; COMMIT", False)[1]:
        raise AssertionError("DISCARD ALL native transaction boundary changed")
    execute("CREATE ROLE utility_unprivileged")
    if "permission denied" not in execute("SET ROLE utility_unprivileged; CHECKPOINT", False)[1]:
        raise AssertionError("CHECKPOINT native privilege boundary changed")
    return len(forms)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, help="PostgreSQL 16 bin directory")
    args = parser.parse_args()
    sources = check_sources()
    # Every executed statement below is authored here and confined to a disposable cluster.
    with connection(args) as psql:
        forms = native_checks(psql)
    print(f"Passed {sources} unchanged source reports, {forms} original/canonical native forms, "
          "channel identities, payload, transaction and privilege boundaries.")


if __name__ == "__main__":
    main()
