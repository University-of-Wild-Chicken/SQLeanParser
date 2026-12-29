#!/usr/bin/env python3
"""Replay stock USERSET values and partial changes with PG16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_stock_settings_cli import current, observe

NUMBERS = """
work_mem logical_decoding_work_mem gin_pending_list_limit maintenance_work_mem wal_skip_threshold
min_parallel_table_scan_size min_parallel_index_scan_size effective_cache_size backend_flush_after
max_parallel_workers max_parallel_maintenance_workers max_parallel_workers_per_gather extra_float_digits
from_collapse_limit join_collapse_limit scram_iterations gin_fuzzy_search_limit geqo_generations
geqo_pool_size geqo_threshold geqo_effort default_statistics_target vacuum_cost_limit
vacuum_cost_page_dirty vacuum_cost_page_hit vacuum_cost_page_miss commit_siblings vacuum_failsafe_age
vacuum_multixact_failsafe_age vacuum_freeze_min_age vacuum_multixact_freeze_min_age
vacuum_freeze_table_age vacuum_multixact_freeze_table_age lock_timeout statement_timeout
idle_session_timeout idle_in_transaction_session_timeout wal_sender_timeout client_connection_check_interval
vacuum_cost_delay hash_mem_multiplier cursor_tuple_fraction geqo_seed jit_above_cost jit_inline_above_cost
jit_optimize_above_cost parallel_setup_cost parallel_tuple_cost seq_page_cost random_page_cost
cpu_index_tuple_cost cpu_operator_cost cpu_tuple_cost
""".split()
ENUMS = """
client_min_messages icu_validation_level constraint_exclusion debug_parallel_query
debug_logical_replication_streaming synchronous_commit default_toast_compression intervalstyle
""".split()
OPEN = [
    "SET work_mem TO '0100'", "SET work_mem FROM CURRENT", "SET work_mem TO '1.5MB'",
    "SET seq_page_cost TO 0.00001", "SET cpu_tuple_cost TO 1000000", "SET geqo_seed TO '1e-3'",
    "SET datestyle TO 'default, ISO'", "SET datestyle TO 'euro'", "SET search_path TO 1, two",
    "SET vacuum_cost_delay TO '40.0001ms'", "SET statement_timeout TO '0.1min'",
    "SET temp_buffers TO 100", "SET max_stack_depth TO '128kB'", "SET effective_io_concurrency TO 1",
    "SET TRANSACTION ISOLATION LEVEL READ COMMITTED", "SET session_replication_role TO replica",
]


SWITCHES = ["enable_async_append", "enable_gathermerge"]


def samples(db):
    for key in SWITCHES:
        for v in ["on", "'Ye'", "'of'", "0", "'o'", "'invalid'", "on, off", "DEFAULT"]:
            yield key, f"SET {key} TO {v}"
        yield key, f"RESET {key}"
    for key in NUMBERS + ENUMS:
        kind, lo, hi, unit, labels = db.execute(
            "SELECT vartype, min_val, max_val, unit, enumvals FROM pg_settings "
            "WHERE lower(name)=%s AND context='user'", (key,)).fetchone()
        if key in ENUMS:
            values = [f"'{s.upper()}'" for s in labels + ["invalid", "debug", "info", "true", "no"]]
            values += ["0", "1", "'on', 'off'"]
        elif kind == "integer":
            values = [str(n) for n in (int(lo)-1, int(lo), int(hi), int(hi)+1, 0)]
            if unit in ("kB", "8kB"):
                values += [f"'{n}kB'" for n in (1, 4, 5, 11, 12, 20, 28, 63, 64, 1024)]
                values += ["'1 kB'", "'2 MB'", "'3GB'", "'1TB'", "'9TB'"]
            if unit == "ms":
                values += ["'0ms'", "'1.125s'", "'4 min'", "'12h'", "'3d'", "'25d'", "'017s'"]
            values += ["0, 1"]
        elif key == "vacuum_cost_delay":
            values = ["0", "100", "101", "80.1", "'1.001ms'", "'900us'", "'0.001ms'", "'1s'", "1, 2"]
        else:
            values = ["-2", "-1", "0", "1.0", "2", "1000", "1001", "999999", "'NaN'", "0, 1"]
        for v in dict.fromkeys(values + ["DEFAULT"]):
            yield key, f"SET {key} TO {v}"
        yield key, f'RESET "{key.upper()}"'
    for v in ["ISO, MDY", "'iso, dmy'", "SQL", "'Postgres'", "German", "German, MDY", "YMD, German",
              "MDY", "European", "US", "ISO, ISO", "us, european", "'ISO, SQL'", "DEFAULT"]:
        yield "datestyle", f"SET DateStyle TO {v}"
    for v in ["one, two", "'a,b', 'Case'", "public, '$user', pg_temp", "'a.b', 'select'", "''",
              "'x', 'x'", """'a"b', 'c d'""", "'', public", "'é', '🦊'"]:
        yield "search_path", f"SET search_path TO {v}"


def compare(db, key, sql, result, reset, row, commit=False, quote_all=False):
    code, tag, effective, before, after, _ = result
    plan = row["staticContract"]
    require(plan["resolution"] == "stock-setting" and plan["key"] == key and not plan["obligations"]
            and row["externalConditions"] == plan["conditions"] and row["status"] == plan["status"]
            and "outputSessionSettings" not in row, (sql, row))
    act = plan["action"]
    if code != "00000":
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code
                and row["refutation"] == "stock-setting" and act == dict(kind="refuse", sqlState=code)
                and "outputColumns" not in row, (sql, result, row))
        return
    require(row["status"] == "valid" and row["commandTag"] == tag and row["evidence"] == "declarative-derivation"
            and row["outputColumns"] == row["resultRows"] == [], (sql, result, row))
    if act["kind"] == "restore":
        expected = reset
    elif key == "datestyle":
        style, order = before.split(", ")
        require(act["kind"] == "dateStyle", (sql, act))
        expected = (act["style"] or style) + ", " + (act["order"] or order)
    elif key == "search_path":
        names = act["names"] if act["kind"] == "searchPath" else [act["name"]]
        expected = ", ".join('"' + n.replace('"', '""') + '"' if quote_all else
                             db.execute("SELECT quote_ident(%s)", (n,)).fetchone()[0] for n in names)
    else:
        require(act["kind"] == "display", (sql, act))
        expected = act["value"]
    saved = commit and plan["scope"] != "localScope"
    require((effective, after) == (expected, expected if saved else before), (sql, result, act, expected))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--local-bin", required=True, type=Path)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    results = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        cases = [(k, q, "") for k, q in samples(db)]
        cases += [
            ("work_mem", "RESET work_mem", "SET work_mem TO '16MB'"),
            ("work_mem", "SET LOCAL work_mem TO '128kB'", "SET work_mem TO '8MB'"),
            ("datestyle", "SET DateStyle TO SQL", "SET datestyle TO 'ISO, YMD'"),
            ("datestyle", "SET DateStyle TO US", "SET datestyle TO 'German, DMY'"),
            ("datestyle", "SET LOCAL DateStyle TO DMY", "SET datestyle TO 'Postgres, YMD'"),
            ("search_path", "SET search_path TO one, two", "SET quote_all_identifiers TO on"),
            ("search_path", "SET LOCAL search_path TO 'a,b', public", "SET quote_all_identifiers TO on"),
        ]
        require(len(cases) == len(set(cases)), "stock test collision")
        sql = [q for _, q, _ in cases]
        left = typed(args.binary, path, sql, dict(tables=[]))
        right = typed(args.binary, path, [x["canonical"] for x in left], dict(tables=[], rawModeVariables=[]))
        indices = range(0, len(cases), 29)
        direct(args.binary, path, [(i, sql[i], left[i]["canonical"]) for i in indices],
               [left[i]["static"] for i in indices])
        db.execute("BEGIN")
        db.execute("RESET ALL")
        defaults = {key: current(db, key) for key in SWITCHES + NUMBERS + ENUMS + ["datestyle", "search_path"]}
        db.execute("ROLLBACK")
        for (key, q, setup), x, y in zip(cases, left, right, strict=True):
            c = x["canonical"]
            require((x["ast"], x["static"], c) == (y["ast"], y["static"], y["canonical"]), (q, c))
            reset = defaults[key]
            opts = ([setup], "COMMIT") if setup else ([], "ROLLBACK")
            observed = observe(db, key, q, *opts)
            require(observed == observe(db, key, c, *opts), (q, c, observed))
            if args.baseline:
                require(x["static"]["status"] == "unsupported", (q, x["static"]))
            else:
                compare(db, key, q, observed, reset, x["static"], bool(setup), "quote_all_identifiers" in setup)
            results.append((key, q, c, setup, observed[:3]))
        for q, x in zip(OPEN, typed(args.binary, path, OPEN, dict(tables=[])), strict=True):
            if not args.baseline and q in {OPEN[i] for i in (1, 8, 11, 12, 13, 14)}:
                from check_session_lookup_cli import TRACKED, inspect, observe as observe_session
                tracked = (*TRACKED, "work_mem", "search_path")
                native = observe_session(db, x["ast"], q, tracked)
                require(x["static"]["status"] == "valid" and x["static"]["externalConditions"] and
                        native == observe_session(db, x["ast"], x["canonical"], tracked), (q, x))
                inspect(x["static"], native)
            elif not args.baseline and q in {OPEN[i] for i in (3, 4, 10)}:
                key = q.split()[1]
                compare(db, key, q, observe(db, key, q), current(db, key), x["static"], False, False)
            elif not args.baseline and q in {OPEN[i] for i in (0, 2, 5, 6, 7, 9)}:
                from check_initial_control_settings_cli import compact_control
                compact_control(db, q.split()[1], q, x["canonical"], x["static"])
            elif not args.baseline and q == "SET session_replication_role TO replica":
                key = "session_replication_role"
                compare(db, key, q, observe(db, key, q), current(db, key), x["static"], False, False)
                require(any("SUSET" in t for t in x["static"]["externalConditions"]), (q, x))
            else:
                require(x["static"]["status"] == "unsupported", (q, x["static"]))
    counts = dict(sorted(Counter(row[-1][0] for row in results).items()))
    require(len(results) == 789 and counts == {"00000": 492, "22023": 297}
            and digest(results) == "ea45380785e4398433e5bbd4c76b9bf7350035d366496f4d951959d6393ae455",
            ("stock values drift", counts, digest(results)))
    print("Stock values", len(results), counts, digest(results))


if __name__ == "__main__":
    main()
