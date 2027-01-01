#!/usr/bin/env python3
"""Check conditional Parse/Describe contracts and inline SET transitions on PostgreSQL 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE
from check_fresh_static_replay import snapshot
from check_initial_database_transitions_cli import local_cluster
from check_initial_describe_cli import BOUNDARIES, compare
from check_postgresql_grammar_cli import require
from check_typed_production_incidence_cli import EMPTY, digest
from check_typed_raw_modes_cli import typed
from raw_obligations import deferred

CODES = ("system_catalog_snapshot", "system_view_snapshot", "backend_arguments", "function_signature",
         "named_function_signature", "aggregate_query", "call_environment", "set_returning_select", "guc.catalog")
SYNTAX = "33094958db7074de44fe062c63b35a555820a4ddcbd5d6d2c75bf9ffe895b77c"
# r8168 and r8204 retain their comma joins in both the AST and canonical SQL.
LIST_SYNTAX = "7fcf2964b37ffed9af1e4040e235c4f15a42492dea406fb9ec2e81a75edc4bc2"
PREVIOUS = "288377be31ac5475c0118a17fdcaa4490c9e211856b74680b44342e2a99e7861"
PROFILE = "sqlean-pg16-supplied-describe-v0.1"
VARIANTS = [
    # Whichever operand is encountered in the projection fixes the shared
    # parameter type, even if a different column appears in WHERE.
    "SELECT relkind = $1 FROM pg_class WHERE relname = $1",
    "SELECT relname = $1 FROM pg_class WHERE relkind = $1",
    "SELECT relname = $1 FROM pg_class WHERE relpersistence = $1",
    "SELECT relname = $1 FROM pg_class WHERE relreplident = $1",
    "SELECT relpersistence = $1 FROM pg_class WHERE relname = $1",
    "SELECT pg_advisory_xact_lock($1) AS acquired",
    "SELECT count(*) AS objects FROM pg_class WHERE relname = $1",
    "SELECT table_name AS label FROM information_schema.columns WHERE column_name LIKE $1",
    "SELECT nonexistent_application_routine(x => 12, abc => true)",
    "CALL absent_proc_p(right_arg => $2, left_arg => $1)",
    "WITH RECURSIVE seq(n) AS (SELECT 10 UNION ALL SELECT n+2 FROM seq WHERE n<18) SELECT min(n) FROM seq",
]
# Only these fixed controls and the pinned DO block are executed. No query or CALL is ever bound.
SETTINGS = [
    "DO $$BEGIN SET effective_io_concurrency = 7; END$$",
    "DO $$BEGIN SET LOCAL effective_io_concurrency = 17; END$$",
    "DO $$BEGIN SET effective_io_concurrency = 1001; END$$",
    "DO $$BEGIN SET effective_io_concurrency = 1001; EXCEPTION WHEN invalid_parameter_value THEN END$$",
]


def lookup(row):
    return row.get("describeLookup", row.get("bodyLookup", {}))


def item(binary, path, sql):
    record, = typed(binary, "default", sql, "--schema", path)["statements"]
    return record


def direct(binary, path, sql, tier, expected):
    run = subprocess.run([binary, "--assurance", tier, "--schema", path], input=sql, text=True,
                         capture_output=True, timeout=30)
    require(run.returncode == expected and not run.stderr, (sql, run))
    return json.loads(run.stdout)


def setting(db, sql):
    """Observe statement effects, including subtransaction recovery and SET LOCAL."""
    import psycopg
    show = lambda: db.execute("SHOW effective_io_concurrency").fetchone()[0]
    require(show() == "1", "expected prefetch support and stock settings")
    with db.transaction(force_rollback=True):
        try:
            with db.transaction():
                db.execute(sql)
        except psycopg.Error as exc:
            return {"state": exc.sqlstate, "current": show()}
        current = show()
    require(show() == "1", "SET escaped the rollback")
    with db.transaction():
        db.execute(sql)
    committed = show()
    db.execute("RESET effective_io_concurrency")
    return {"state": "00000", "current": current, "committed": committed}


def verify(row, sql, native, tier, is_setting):
    info = lookup(row)
    require(row["externalConditions"] and info["priorDiagnostic"]["code"] in CODES, (sql, row))
    if not is_setting:
        require(row["profile"] == PROFILE and info["stage"] == "parse-describe", row)
        compare(sql, native, row, tier)
        if native["status"] == "described":
            require("inferredParameterTypes" in row and row["catalogUnchanged"], row)
        return
    success = native["state"] == "00000"
    require(info["rule"] == "io-setting" and info["before"] == info["onRollback"] == "1"
            and info["current"] == native["current"] and row["stage"] == "plpgsql-first-use", row)
    if success:
        require(row["status"] == ("checked" if tier == "checked" else "valid")
                and info["onCommit"] == native["committed"], row)
    else:
        require(row["status"] == ("rejected" if tier == "checked" else "invalid")
                and row["diagnostic"]["code"] == "postgresql." + native["state"], row)


def run(args, db, path):
    inputs = deferred(*CODES)
    path.write_text(json.dumps(EMPTY))
    rows = [(label, sql, item(args.binary, path, sql)) for label, sql in inputs]
    syntax = [(i, q, r["canonical"], r["ast"]) for i, q, r in rows]
    require(len(rows) == 35 and snapshot(syntax) == (SYNTAX if args.baseline else LIST_SYNTAX),
            "unreviewed source, canonical form or AST")
    if not args.baseline:
        # Reproduce the prior pin through the explicit CROSS JOIN spelling.
        # Preserve the original source in the comparison and check that both
        # syntactic forms still describe exactly the same recursive SELECT.
        previous = []
        for label, sql, record in rows:
            if label in ("r8168", "r8204"):
                cross = item(args.binary, path, sql.replace("t a1, t a2", "t a1 CROSS JOIN t a2"))
                require(cross["ast"] != record["ast"] and cross["static"] == record["static"]
                        and observe(db, cross["canonical"], {}) == observe(db, sql, {}), label)
                record = cross
            previous.append((label, sql, record["canonical"], record["ast"]))
        require(snapshot(previous) == SYNTAX, "changed prior CROSS JOIN rendering or AST")
    original = [(i, r["static"]["diagnostic"] if args.baseline else lookup(r["static"])["priorDiagnostic"],
                 r["static"].get("staticContract")) for i, _, r in rows]
    require(snapshot(original) == PREVIOUS, "lost an earlier diagnostic or binding requirement")
    records = []
    types = {}
    for variant, sql in enumerate(VARIANTS + SETTINGS):
        rows.append((f"c{variant}", sql, item(args.binary, path, sql)))
    for label, sql, record in rows:
        is_setting = label == "r11250" or sql in SETTINGS
        native = setting(db, sql) if is_setting else observe(db, sql, types)
        state = native.get("state", native.get("sqlstate", "00000"))
        spellings = [sql, record["canonical"]]
        replay = item(args.binary, path, spellings[1])
        require(record["ast"] == replay["ast"] and replay["canonical"] == spellings[1], label)
        if not is_setting:
            require(native == observe(db, spellings[1], types), (label, native))
        elif label == "r11250":
            require(native == setting(db, spellings[1]), (label, native))
        for text, model in zip(spellings, (record["static"], replay["static"]), strict=True):
            if args.baseline:
                if label.startswith("r"):
                    require(model["status"] == "unsupported", (label, model))
                continue
            verify(model, text, native, "contract", is_setting)
            if is_setting:
                require(lookup(model)["caught"] == (sql == SETTINGS[-1]), (label, model))
            for tier in ("contract", "checked"):
                checked = direct(args.binary, path, text, tier, int(state != "00000"))
                verify(checked, text, native, tier, is_setting)
                require(lookup(checked) == lookup(model) and checked.get("staticContract") ==
                        model.get("staticContract"), (text, checked, model))
        records.append(dict(id=label, sql=sql, canonical=spellings[1], state=state, native=native))
    for sql in BOUNDARIES:
        native = observe(db, sql, types)
        row = item(args.binary, path, sql)["static"]
        require(native["status"] == "prepare_error" and row["status"] in ("invalid", "unsupported"), (sql, row))
        if lookup(row):
            compare(sql, native, row, "contract")
    for schema in ({"tables": [], "typeNamespaces": ["public"]}, {"tables": [], "rawModeVariables": ["app"]},
                   {"tables": [{"name": "sample", "columns": [{"name": "a", "type": "int"}]}]}):
        path.write_text(json.dumps(schema))
        for _, sql, _ in rows:
            row = item(args.binary, path, sql)["static"]
            require(row.get("profile") != PROFILE and lookup(row).get("rule") != "io-setting", (schema, sql, row))
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary = digest(args.binary)
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        records = run(args, db, Path(tmp) / "context.json")
    require(digest(args.binary) == binary, "binary changed")
    counts = Counter(r["state"] for r in records[:35])
    require(counts == {"00000": 24, "42883": 8, "3F000": 1, "42704": 1, "42P01": 1}, counts)
    if args.report_json:
        args.report_json.write_text(json.dumps(dict(parserSha256=binary, postgres=160015, baseline=args.baseline,
            syntaxSha256=SYNTAX if args.baseline else LIST_SYNTAX, priorSha256=PREVIOUS,
            records=records[:35], controls=records[35:]),
            sort_keys=True, indent=2) + "\n")
    print("Supplied Parse/Describe and inline SET", counts, "plus", len(records)-35, "controls")


if __name__ == "__main__":
    main()
