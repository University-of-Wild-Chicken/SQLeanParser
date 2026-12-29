#!/usr/bin/env python3
"""Verify persistent numeric inputs against all stock PostgreSQL 16.15 USERSET numbers."""
import argparse
from collections import Counter
from decimal import Decimal
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_database_role_actions_cli import FULL, owners
from check_initial_database_transitions_cli import local_cluster
from check_partial_privileges_cli import images, issue
from check_postgresql_grammar_cli import require
from check_role_attribute_actions_cli import SEED
from check_role_boolean_settings_cli import check
from check_role_prerequisites_cli import paired
from check_session_actions_cli import native
from check_session_role_resolution_cli import observe, settings


def population(db):
    # Form a lower boundary and a rejection for each key. Also check both
    # ends of every finite integer range and each bounded real range.
    rows = db.execute("""SELECT name, vartype, coalesce(unit, ''), min_val, max_val FROM pg_settings
                         WHERE context = 'user' AND vartype IN ('integer', 'real')
                         AND strpos(name, '.') = 0 ORDER BY name COLLATE "C" """).fetchall()
    require(len(rows) == 64, rows)
    cases = []
    for key, kind, unit, low, high in rows:
        lo, hi = Decimal(low), Decimal(high)
        cases += [f"ALTER ROLE CURRENT_ROLE SET {key} TO '{lo:f}'",
                  f'ALTER USER CURRENT_USER SET "{key.upper()}" = \'{lo - 1:f}\'']
        if hi <= 2147483647:
            cases += [f"ALTER ROLE CURRENT_USER SET {key} TO '{hi:f}'",
                      f"ALTER USER CURRENT_ROLE SET {key} TO '{hi + 1:f}'"]
        else:
            require(kind == "real" and unit == "" and hi == Decimal('1.79769e+308'), key)
            cases += [f"ALTER ROLE CURRENT_ROLE SET {key} TO 3.25",
                      f"ALTER USER CURRENT_USER SET {key} TO 'NaN'"]
    extra = {
        "work_mem": ("10MB", "1 MB", "010e1", "64 kB", "63kB", "0.0625MB", "1TB", "2TB", "65KB", "1e", ".5MB", "+.5MB", " .5MB", "-.5kB"),
        "logical_decoding_work_mem": ("65535B", "65024B", "65023B"),
        "effective_cache_size": ("4kB", "12kB", "20484kB"),
        "backend_flush_after": ("2052kB", "2053kB", "-1B"),
        "vacuum_buffer_usage_limit": ("1", "127kB", "128kB", "16GB", "17GB"),
        "vacuum_cost_delay": ("100us", "0.1s", "0.101s", "101ms"),
        "statement_timeout": ("1.250s", "010s", "08s", "25d", "24d", "0.003s", "1e-3s", "2e11ms", "3.5min", "1h", "700us"),
        "tcp_keepalives_interval": ("2min", "30000d"),
        "temp_buffers": ("99", "796kB", "512", "2MB"),
        "log_parameter_max_length_on_error": ("1kB", "-1B", "-1kB", "1GB"),
        "geqo_selection_bias": ("1.499999", "1.500001"),
        "recursive_worktable_factor": ("0.000999", "0.001001"),
        "random_page_cost": ("-0.000001", "0.125", "1.2e3", "1.24e-3", "3.14159"),
        "join_collapse_limit": ("0.5", "1.5", "2.5", "010", "08"),
        "sort_mem": ("1MB", "2kB"),
        "vacuum_mem": ("1MB", "2kB"),
    }
    for key, values in extra.items():
        cases += [f"ALTER ROLE CURRENT_ROLE SET {key} TO '{v}'" for v in values]
    cases += ["ALTER USER CURRENT_USER RESET sort_mem", "ALTER ROLE CURRENT_ROLE RESET vacuum_mem",
              "ALTER ROLE CURRENT_ROLE SET extra_float_digits TO -10",
              "ALTER ROLE CURRENT_USER SET work_mem TO 64"]
    require(len(cases) == len(set(cases)), "duplicate input")
    return cases


def boundaries(args, db, path, inventory):
    bad = [f"ALTER ROLE {scope} SET work_mem TO '1kB'" for scope in
           ("ALL", "ALL IN DATABASE postgres", "CURRENT_USER IN DATABASE missing_db")]
    forms, docs = paired(args.binary, path, dict(tables=[], objectOwners=inventory), bad)
    for q, form, doc, code in zip(bad, forms, docs, ("42501", "42501", "3D000"), strict=True):
        require(native(db, q) == native(db, form) == (code, None) and issue(doc) == code, (q, doc))
    open_edits = ["ALTER ROLE CURRENT_USER SET work_mem FROM CURRENT",
                  "ALTER ROLE CURRENT_ROLE SET work_mem TO '0x800'",
                  "ALTER ROLE CURRENT_USER SET random_page_cost TO '1.2e300'",
                  "ALTER USER CURRENT_USER SET extra_float_digits TO '0.0000001'",
                  "ALTER ROLE missing_actor SET work_mem TO '1MB'"]
    _, docs = paired(args.binary, path, dict(tables=[]), open_edits)
    if not args.baseline:
        from check_stock_role_settings_cli import stock_controls, stored
        expected = [stored("work_mem", "4MB"), stored("work_mem", "0x800"),
                    stored("random_page_cost", "1.2e300"), stored("extra_float_digits", "0.0000001"),
                    "7e813b203477a93dffb1c143d2f4301e8d4ccdd6a58b4c526b040c38ea94cf3a"]
        require(issue(docs[-1]) == "42704", "missing target role")
        docs = stock_controls(args.binary, path, open_edits, docs, expected)
    require(all(issue(d) == "deferred" and "roleAction" not in d for d in docs), "missing evidence")
    if not args.baseline:
        queries = ["ALTER ROLE CURRENT_ROLE SET work_mem TO '10MB'",
                   "ALTER USER CURRENT_USER SET work_mem TO '0'"]
        _, docs = paired(args.binary, path, dict(tables=[]), queries)
        require([issue(d) for d in docs] == ["00000", "22023"] and
                all(any("8 kB blocks" in c for c in d["externalConditions"]) for d in docs), docs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    records, counts = [], Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "roles.json"
        require(db.info.server_version == 160015, db.info.server_version)
        db.execute(SEED)
        db.execute("CREATE DATABASE witness_1 OWNER pw_client")
        login = observe(db)
        commands = population(db)
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL ROLE pw_client")
            # Local buffers have already been used. Test-mode writes may
            # still set a different limit for subsequent sessions.
            db.execute("CREATE TEMPORARY TABLE probe_numeric AS SELECT 1")
            db.execute("ALTER ROLE CURRENT_USER SET work_mem TO '10MB'")
            db.execute("ALTER USER CURRENT_USER SET maintenance_work_mem TO '16MB'")
            inventory = owners(db)
            boundaries(args, db, path, inventory)
            snapshots = [("implicit", dict(tables=[])), ("session", dict(tables=[], sessionSettings=settings(db, login))),
                         *images(inventory, direct=True), ("full", db.execute(FULL).fetchone()[0])]
            before = list(db.execute("SELECT name, setting FROM pg_settings ORDER BY name"))
            for key, env in snapshots:
                check(args, db, path, key, env, commands, records, counts)
            owned = [f"ALTER ROLE ALL IN DATABASE witness_1 SET {name} TO '{value}'"
                     for name, values in [("work_mem", ("1kB", "32MB")), ("geqo_seed", ("0.6", "1.1")),
                                          ("statement_timeout", ("1min", "-2s"))] for value in values]
            check(args, db, path, "owned", dict(tables=[], objectOwners=inventory), owned, records, counts)
            require(before == list(db.execute("SELECT name, setting FROM pg_settings ORDER BY name")),
                    "a persistent write changed the active session")
    require(len(commands) == 331 and len(records) == 1992 and counts == {"00000": 1047, "22023": 945, "changed": 1041}
            and digest(records) == "4d510ef3ae344c063a3b60cabfbb9966941ee1873e81844fafff27ffa1ee31ee",
            (counts, digest(records)))
    print("Role numeric settings", len(commands), len(records), dict(sorted(counts.items())), digest(records))


if __name__ == "__main__":
    main()
