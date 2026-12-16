#!/usr/bin/env python3
"""Replay VACUUM and ANALYZE syntax and check option/target legality on a private cluster."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection

PROFILE = "sqlean-pg16-vacuum-analyze-v0.1"
# A separate psql connection executes each command as a top-level statement.
CASES = [
    ("VACUUM sample", "valid", None),
    ("ANALYSE VERBOSE public.sample(id)", "valid", None),
    ("VACUUM FULL FREEZE VERBOSE ANALYZE public.sample(id, v)", "valid", None),
    ("ANALYZE (VERBOSE FALSE, SKIP_LOCKED true, BUFFER_USAGE_LIMIT '128kB') sample", "valid", None),
    ("VACUUM (FULL OFF, FULL true, ANALYZE, BUFFER_USAGE_LIMIT 128) sample", "valid", None),
    ("VACUUM (PARALLEL 0, PROCESS_MAIN false, PROCESS_TOAST true) sample", "valid", None),
    ("VACUUM (FREEZE 1, TRUNCATE 0, INDEX_CLEANUP AUTO, DISABLE_PAGE_SKIPPING true) sample", "valid", None),
    ("VACUUM (INDEX_CLEANUP OFF, PROCESS_TOAST false, SKIP_DATABASE_STATS true) sample", "valid", None),
    ("VACUUM (ONLY_DATABASE_STATS, PARALLEL 0, INDEX_CLEANUP auto, TRUNCATE false)", "valid", None),
    ("ANALYZE sample(v), public.sample(id)", "valid", None),
    ("ANALYZE (BUFFER_USAGE_LIMIT '1MB') sample", "valid", None),
    ("ANALYZE (BUFFER_USAGE_LIMIT 0) sample", "valid", None),
    ("VACUUM sample(id)", "invalid", "0A000"),
    ("VACUUM (FULL, DISABLE_PAGE_SKIPPING) sample", "invalid", "0A000"),
    ("VACUUM (FULL, PARALLEL 1) sample", "invalid", "0A000"),
    ("VACUUM (FULL, PROCESS_TOAST false) sample", "invalid", "0A000"),
    ("VACUUM (FULL, BUFFER_USAGE_LIMIT 128) sample", "invalid", "0A000"),
    ("VACUUM (ONLY_DATABASE_STATS) sample", "invalid", "0A000"),
    ("VACUUM (ONLY_DATABASE_STATS, FREEZE)", "invalid", "0A000"),
    ("VACUUM (PARALLEL) sample", "invalid", "42601"),
    ("VACUUM (PARALLEL 1025) sample", "invalid", "42601"),
    ("VACUUM (PARALLEL '1') sample", "invalid", "42601"),
    ("VACUUM (VERBOSE 2) sample", "invalid", "42601"),
    ("VACUUM (INDEX_CLEANUP 'yes') sample", "invalid", "42601"),
    ("ANALYZE (BUFFER_USAGE_LIMIT 127) sample", "invalid", "22023"),
    ("ANALYZE (BUFFER_USAGE_LIMIT '17GB') sample", "invalid", "22023"),
    ("ANALYZE (PARALLEL 0) sample", "invalid", "42601"),
    ("ANALYZE (bogus 'on') sample", "invalid", "42601"),
    ("ANALYZE (FORMAT JSON) sample", "invalid", "42601"),
    ("ANALYZE sample(missing)", "unsupported", "42703"),
    ("ANALYZE sample(id,id)", "unsupported", "42701"),
    ("VACUUM public.missing_target", "unsupported", "42P01"),
]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    corpus = [json.loads(l) for l in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()]
    sqls = [r["sql"] for r in corpus if r["grammar_family"] in {"AnalyzeStmt","VacuumStmt"}]
    for sql in sqls:
        rendered = canonical(sql)
        if canonical(rendered) != rendered:
            raise AssertionError((sql, rendered))
    obj = {"kind":"table","schema":"public","name":"sample"}
    comparisons = 0
    with TemporaryDirectory() as d, connection(args) as psql:
        native(psql, "CREATE TABLE sample(id integer, v text); INSERT INTO sample SELECT i,'x' FROM generate_series(1,40) i")
        path = Path(d) / "schema.json"
        path.write_text(json.dumps({"tables":[],"privilegeState":{"database":"postgres","currentUser":"sqlean_test",
            "sessionUser":"sqlean_test","roles":["sqlean_test"],"namespaces":["pg_catalog","public"],
            "searchPath":["pg_catalog","public"],"usableSchemas":["pg_catalog","public"],
            "objects":[{"id":obj,"owner":"sqlean_test","columns":["id","v"]}],"acl":[]}}))
        for sql,status,state in CASES:
            for text in (sql,canonical(sql)):
                result = invoke(["--assurance","contract","--schema",str(path)],stdin=text)
                report = json.loads(result.stdout)
                if (result.returncode,report["status"],report["profile"]) != (EXIT_CODES[status],status,PROFILE):
                    raise AssertionError((text,status,report))
                if status == "invalid" and report["diagnostic"]["code"] != "postgresql."+state:
                    raise AssertionError((text,report))
                if status == "valid" and "sample" in text and report["maintenanceWork"][0]["relation"] != obj:
                    raise AssertionError((text,report))
                native(psql,text,state)
                comparisons += 1
        if native(psql,"SELECT count(*) FROM pg_stats WHERE tablename='sample' AND schemaname='public'") != "2":
            raise AssertionError("PostgreSQL did not collect both column statistics")
        tx = Path(d) / "session.json"
        tx.write_text(json.dumps({"phase":"active"}))
        for sql,status,state in [("VACUUM sample","invalid","25001"),("ANALYZE sample","valid",None)]:
            report = invoke(["--assurance","contract","--schema",str(path),"--transaction-state",str(tx)],stdin=sql)
            if json.loads(report.stdout)["status"] != status:
                raise AssertionError((sql,report))
            native(psql,"BEGIN; "+sql+"; ROLLBACK",state)
            comparisons += 1
    print(f"PASS: {len(sqls)} original maintenance syntax round trips, {comparisons} PostgreSQL option, target and transaction comparisons")


if __name__ == "__main__":
    main()
