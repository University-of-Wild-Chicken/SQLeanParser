#!/usr/bin/env python3
"""Compare the fresh and installed DO sites in plpgsql-toast.spec on PG16.15.

Only the disposable Unix-socket cluster receives the pinned setup and DO.
Use the second backend to VACUUM after the committed deletion, waiting for
the observed advisory lock conflict before allowing the notice to run.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import time

from audit_postgresql_isolation_statements import inventory
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

# Global setup, teardown, assign4, lock, vacuum and unlock, in file order.
ORDINALS = (1, 2, 3, 4, 5, 6, 11, 16, 17, 18)
REVIEWED = "f7fae52c3ad03e84ba23a5ba90d3768f4785442157e0233c10f2c7fa1e454e57"


def pairs(binary, path):
    selected = {r["ordinal"]: r["sql"] for r in inventory()[1] if r["source"] == "plpgsql-toast.spec"}
    source = [selected[n] for n in ORDINALS]
    first = typed(binary, path, source, None)
    rendered = [r["canonical"] for r in first]
    second = typed(binary, path, rendered, None)
    require(all(a["canonical"] == b["canonical"] and a["ast"] == b["ast"]
                for a, b in zip(first, second, strict=True)), "toast AST changed")
    reviewed = list(zip(source, rendered, strict=True))
    require(fingerprint(reviewed) == REVIEWED, ("review isolation SQL", fingerprint(reviewed)))
    return reviewed


def expect_error(db, sql, state):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
    except psycopg.Error as error:
        require(error.sqlstate == state, (state, error))
        return error.sqlstate
    raise AssertionError(("expected failure", sql, state))


def observe(db, commands):
    import psycopg
    table, storage, insert, composite, drop_table, drop_type, block, lock, vacuum, unlock = commands
    missing = expect_error(db, block, "42704")
    for sql in (table, storage, insert, composite):
        db.execute(sql)
    require(db.execute("""SELECT c.relname,c.relkind,a.attname,a.atttypid
        FROM pg_class c JOIN pg_attribute a ON a.attrelid=c.oid
        WHERE c.relnamespace='public'::regnamespace AND c.relname IN ('test1','test2')
        AND a.attnum>0 ORDER BY c.relname,a.attnum""").fetchall() == [
        ("test1", "r", "a", 23), ("test1", "r", "b", 25),
        ("test2", "c", "a", 20), ("test2", "c", "b", 25)], "installed descriptors")
    require(db.execute("""SELECT 'public.test2'::regtype::oid=typoid
        AND typoutput::oid=2291 FROM (SELECT oid AS typoid,typoutput FROM pg_type
        WHERE typname='test2' AND typnamespace='public'::regnamespace) t""").fetchone() == (True,),
            "wrong composite output function")
    require(db.execute("""SELECT 'int8(integer)'::regprocedure::oid=481
        AND 'textin(cstring)'::regprocedure::oid=46 AND 'length(text)'::regprocedure::oid=1317
        AND 'pg_advisory_lock(bigint)'::regprocedure::oid=2880
        AND 'pg_advisory_lock(integer,integer)'::regprocedure::oid=2886""").fetchone() == (True,),
            "unexpected call signatures")
    atomic = expect_error(db, block, "2D000")
    require(db.execute("SELECT a,length(b) FROM test1").fetchall() == [(1, 6000)], "setup row lost")
    notices = []
    # Autocommit is essential, as the DO itself commits after copying the row.
    with psycopg.connect(host=db.info.host, port=db.info.port, dbname=db.info.dbname, user=db.info.user,
                         autocommit=True, prepare_threshold=None) as worker:
        worker.execute("SET statement_timeout='12s'")
        worker.add_notice_handler(lambda d: notices.append(d.message_primary))
        pid = worker.info.backend_pid
        db.execute(lock)
        with ThreadPoolExecutor(max_workers=1) as pool:
            job = pool.submit(worker.execute, block)
            try:
                deadline = time.monotonic() + 8
                while not db.execute("""SELECT EXISTS (SELECT FROM pg_locks WHERE pid=%s
                        AND locktype='advisory' AND classid=0 AND objid=1 AND objsubid=1 AND NOT granted)
                        AND pg_backend_pid()=ANY(pg_blocking_pids(%s))""", (pid, pid)).fetchone()[0]:
                    if job.done():
                        job.result()
                        raise AssertionError("DO did not wait for the held lock")
                    require(time.monotonic() < deadline, "waiting for DO after COMMIT")
                    time.sleep(0.02)
                require(db.execute("SELECT count(*) FROM test1").fetchone() == (0,), "delete not committed")
                db.execute(vacuum)
            finally:
                require(db.execute(unlock).fetchone() == (True,), "session lock not released")
            job.result(timeout=12)
        require(worker.execute(unlock).fetchone() == (True,), "DO did not acquire its lock")
    require(notices == ["length(r) = 6004"], notices)
    for sql in (drop_table, drop_type):
        db.execute(sql)
    return dict(fresh=missing, atomic=atomic, installed="00000", vacuumWhileBlocked=True, notice=notices[0])


def compare(doc, native, tier="contract"):
    outer, inner = ("invalid", "valid") if tier == "contract" else ("rejected", "checked")
    require(doc["status"] == outer and doc["diagnostic"]["code"] == "postgresql." + native["fresh"],
            ("uninstalled declaration", doc))
    body = doc["bodyAssurance"]
    require(body["status"] == inner and body["externalConditions"] and
            body["priorDiagnostic"]["code"] == "plpgsql_local_type", body)
    proof = body["isolationToast"]
    require(proof["stage"] == "plpgsql-conditional-entry" and proof["compiled"]
            and proof["table"] == dict(schema="public", name="test1", columns=["a", "b"], types=[23, 25])
            and proof["composite"] == dict(schema="public", name="test2", columns=["a", "b"], types=[20, 25])
            and proof["variable"] == "r" and proof["assignment"] == "positional"
            and proof["wideningOid"] == 481 and proof["deleteAll"] and proof["commit"] and proof["nonAtomic"]
            and proof["advisoryLock"] == {"oid": 2880, "key": 1}, proof)
    notice = proof["notice"]
    require((notice["recordOut"], notice["textIn"], notice["length"], notice["resultOid"]) ==
            (2291, 46, 1317, 23) and notice["format"].replace("%", str(1 + 6000 + 3)) == native["notice"], proof)


def check(binary, bins, path):
    reviewed = pairs(binary, path)
    with local_cluster(bins) as db:
        observations = [observe(db, commands) for commands in zip(*reviewed, strict=True)]
    require(observations[0] == observations[1], observations)
    for schema in (None, {"tables": []}):
        views = typed(binary, path, reviewed[6], schema)
        for sql, view, observed in zip(reviewed[6], views, observations, strict=True):
            compare(view["static"], observed)
            for tier in ("contract", "checked"):
                compare(assurance(binary, sql, tier, path if schema else None), observed, tier)
    custom = {"tables": [{"name": "occupied", "columns": [{"name": "id", "type": "int"}]}]}
    for view in typed(binary, path, reviewed[6], custom):
        require("isolationToast" not in view["static"].get("bodyAssurance", {}), "custom catalog used")
    return dict(postgresql="16.15", binarySha256=digest(binary), reviewedSha256=REVIEWED,
                source="plpgsql-toast.spec", step="assign4", forms=2, typedChecks=4,
                assuranceChecks=8, customInventoryChecks=2, observations=observations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        report = check(args.binary, args.local_bin, Path(directory) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("Isolation toast passed", json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
