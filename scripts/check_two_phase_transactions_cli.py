#!/usr/bin/env python3
"""Compare two-phase transaction commands, tags and cluster-wide GIDs with PostgreSQL 16."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection, sql_literal

INVENTORY = """SELECT coalesce(json_agg(json_build_object('gid',gid,'database',database,'owner',owner)
              ORDER BY gid),'[]') FROM pg_prepared_xacts"""


def command(pg, sql, expected):
    # Separate frontend commands preserve the transaction state even after an intentional error.
    p = subprocess.run([*pg, "-XAt", "-v", "VERBOSITY=verbose"], input=sql,
                       text=True, capture_output=True, timeout=30)
    states = re.findall(r"^ERROR:\s+([0-9A-Z]{5}):", p.stderr, re.M)
    if expected:
        assert states and states[-1] == expected, (sql, states, p.stdout, p.stderr)
    else:
        assert all(s == "22012" for s in states), (sql, p.stderr)
    return p.stdout.splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    original = [json.loads(r) for r in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    generated = json.loads((ROOT / "fixtures/postgresql_grammar/synthetic.json").read_text())
    syntax = [r["sql"] for r in original + generated if r["grammar_family"] == "TransactionStmt" and
              re.match(r"(?:PREPARE TRANSACTION|COMMIT PREPARED|ROLLBACK PREPARED) ", r["sql"], re.I)]
    assert len(syntax) == 6
    for sql in syntax:
        rendered = canonical(sql)
        assert canonical(rendered) == rendered, sql
        for mode in ("postgres","identity"):
            result = invoke(["--render-assurance",mode], stdin=sql)
            report = json.loads(result.stdout)
            assert result.returncode == 0 and report["sql"].rstrip(";") == rendered.rstrip(";"), (sql,report)
            assert "SQLean.TransactionRendering.TwoPhase.Certificate.roundTrip" in report["theorems"], report

    count = 0
    with TemporaryDirectory() as directory:
        tx = Path(directory) / "session.json"
        inventory = Path(directory) / "cluster.json"

        def compare(pg, sql, phase, tag=None, sqlstate=None, role=None, pre="", flags=()):
            nonlocal count
            user = role or "sqlean_test"
            db = native(pg, "SELECT current_database()")
            before = json.loads(native(pg, INVENTORY))
            site = {"entries": before, "role": user, "database": db,
                    "superuser": native(pg, f"SELECT rolsuper FROM pg_roles WHERE rolname={sql_literal(user)}") == "t",
                    "maxPrepared": int(native(pg, "SHOW max_prepared_transactions"))}
            for flag in ("accessedTemporary", "exportedSnapshot", "pendingNotify"):
                site[flag] = flag in flags
            tx.write_text(json.dumps({"phase": phase}))
            inventory.write_text(json.dumps({"tables": [], "twoPhaseTransactions": site}))
            args = ["--schema", str(inventory), "--transaction-state", str(tx)]
            for text in (sql, canonical(sql)):
                for tier, wanted in (("contract", "invalid" if sqlstate else "valid"),
                                     ("checked", "rejected" if sqlstate else "checked")):
                    result = invoke(["--assurance", tier, *args], stdin=text)
                    out = json.loads(result.stdout)
                    assert out["status"] == wanted and result.returncode == EXIT_CODES[wanted], (sql, out)
                    assert out["profile"] == "sqlean-pg16-two-phase-transaction-v0.1", out
                    if sqlstate:
                        assert out["diagnostic"]["code"] == "postgresql." + sqlstate, (sql, out)
                    else:
                        assert out["commandTag"] == tag and out["outputTransactionState"]["phase"] == "idle", out
            prefix = (f"SET ROLE {user};" if role else "") + ("" if phase == "idle" else "BEGIN;")
            if phase == "failed":
                prefix += "SELECT 1/0;"
            observed = command(pg, prefix + pre + sql.rstrip().rstrip(";") + ";", sqlstate)
            after = json.loads(native(pg, INVENTORY))
            if sqlstate:
                assert before == after, sql
            else:
                assert observed[-1] == tag and sorted(out["outputPreparedTransactions"], key=lambda e: e["gid"]) == after, (sql, observed, out, after)
            count += 1

        inventory.write_text(json.dumps({"tables": [], "twoPhaseTransactions": {
            "entries": [], "database": "", "role": "sqlean_test", "superuser": True, "maxPrepared": 2,
            "accessedTemporary": False, "exportedSnapshot": False, "pendingNotify": False}}))
        for phase in ("idle", "failed"):
            tx.write_text(json.dumps({"phase": phase}))
            for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                proc = invoke(["--assurance", tier, "--schema", str(inventory), "--transaction-state", str(tx)],
                              stdin="PREPARE TRANSACTION 'idle'")
                out = json.loads(proc.stdout)
                assert proc.returncode == EXIT_CODES[status] and out["diagnostic"]["code"] == "two_phase.inventory", out

        for spelling in (lambda s: s, canonical):
            with connection(args, max_prepared_transactions=2) as pg:
                assert native(pg, "SHOW server_version_num") == "160015"
                native(pg, "CREATE ROLE owner_a;CREATE ROLE other_user;CREATE TABLE evidence(n int);GRANT INSERT ON evidence TO owner_a")
                otherdb = list(pg)
                otherdb[otherdb.index("-d") + 1] = "template1"
                for sql in syntax:
                    compare(pg, spelling(sql), "idle", "ROLLBACK" if sql.startswith("PREPARE") else None,
                            None if sql.startswith("PREPARE") else "42704")
                prepare = lambda gid: spelling("PREPARE TRANSACTION " + sql_literal(gid))
                finish = lambda gid, commit: spelling(("COMMIT" if commit else "ROLLBACK") + " PREPARED " + sql_literal(gid))
                compare(pg, prepare("failed"), "failed", "ROLLBACK")
                compare(pg, finish("missing", True), "failed", sqlstate="25P02")
                compare(pg, finish("missing", False), "active", sqlstate="25001")
                compare(pg, prepare("a" * 200), "active", sqlstate="22023")
                compare(pg, prepare("λ" * 100), "active", sqlstate="22023")
                compare(pg, prepare("temporary"), "active", sqlstate="0A000", pre="CREATE TEMP TABLE t(n int);", flags=["accessedTemporary"])
                compare(pg, prepare("exported"), "active", sqlstate="0A000", pre="SELECT pg_export_snapshot();", flags=["exportedSnapshot"])
                for stmt in ("NOTIFY notice", "LISTEN notice"):
                    compare(pg, prepare("pending"), "active", sqlstate="0A000", pre=stmt+";", flags=["pendingNotify"])
                gid = "λ' / one"
                compare(pg, prepare(gid), "active", "PREPARE TRANSACTION", role="owner_a", pre="INSERT INTO evidence VALUES (11);SAVEPOINT s;")
                assert native(pg, "SELECT count(*) FROM evidence") == "0"
                compare(pg, prepare(gid), "active", sqlstate="42710")
                compare(pg, finish(gid, False), "idle", sqlstate="42501", role="other_user")
                compare(otherdb, finish(gid, True), "idle", sqlstate="0A000")
                compare(pg, prepare(""), "active", "PREPARE TRANSACTION", pre="INSERT INTO evidence VALUES (22);")
                compare(pg, prepare("full"), "active", sqlstate="53200")
                compare(pg, finish(gid, True), "idle", "COMMIT PREPARED", role="owner_a")
                compare(pg, finish("", False), "idle", "ROLLBACK PREPARED")
                assert native(pg, "SELECT n FROM evidence") == "11"
            with connection(args, max_prepared_transactions=0) as pg:
                compare(pg, spelling("PREPARE TRANSACTION 'disabled'"), "active", sqlstate="55000")
    print(f"Checked {count} native two-phase transaction outcomes, all six fixed witnesses, both assurance tiers, "
          "GID ownership and capacity, UTF-8 length, transaction restrictions, and committed or rolled-back data.")


if __name__ == "__main__":
    main()
