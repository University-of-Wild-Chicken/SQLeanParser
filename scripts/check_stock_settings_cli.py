#!/usr/bin/env python3
"""Compare symbolic USERSET effects with an isolated PostgreSQL 16.15 backend."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_named_identity_effects_cli import check_plan
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_setting_prerequisites_cli import STOCK, field

SWITCHES = """
enable_bitmapscan enable_hashagg enable_incremental_sort enable_indexonlyscan
enable_material enable_memoize enable_mergejoin enable_nestloop enable_parallel_append
enable_parallel_hash enable_partition_pruning enable_partitionwise_aggregate enable_partitionwise_join
enable_presorted_aggregate enable_sort enable_tidscan escape_string_warning check_function_bodies
geqo jit parallel_leader_participation quote_all_identifiers row_security standard_conforming_strings
default_with_oids
""".split()
ENUMS = {
    "bytea_output": ["escape", "hex"],
    "xmloption": ["content", "document"],
    "xmlbinary": ["base64", "hex"],
    "plan_cache_mode": ["auto", "force_generic_plan", "force_custom_plan"],
    "stats_fetch_consistency": ["none", "cache", "snapshot"],
    "password_encryption": ["md5", "scram-sha-256"],
}
GUARDS = [
    "SET TIME ZONE 'unknown_zone'", "SET TIME ZONE 0.33", "SET NAMES 'latin1'",
    "SET TRANSACTION DEFERRABLE", "SET TRANSACTION READ WRITE",
    "SET ROLE unknown_actor", "SET SESSION AUTHORIZATION unknown_actor", "SET enable_made_up = on",
    "SET application_name FROM CURRENT", "SET search_path TO 1, two", "SHOW not_an_option", "RESET ALL",
]


def cases():
    generated = probes()
    for i in sorted(STOCK):
        yield field(i), generated[i]["sql"]
    for key in SWITCHES:
        for value in ["on", "'Ye'", "'of'", "0", "'o'", "'invalid'", "on, off", "DEFAULT"]:
            yield key, f"SET {key} TO {value}"
        yield key, f'RESET "{key.upper()}"'
    for key, values in ENUMS.items():
        for value in values + ["bad"]:
            yield key, f"SET LOCAL {key} = '{value.upper()}'"
        yield key, f"SET {key} TO 'a', 'b'"
        yield key, f"RESET {key}"
    for v in ["0", "-0.5", "1.75", "-4", "15.75", "-15.75"]:
        yield "timezone", f"SET LOCAL TIME ZONE {v}"
    for v in ["public", "select", "Case,Pair", 'a"b', "a.b", "$user"]:
        yield "search_path", f"SET SCHEMA '{v}'"
    for key in ["application_name", "search_path", "client_encoding"]:
        yield key, f"RESET {key}"
    yield "application_name", "SET application_name = '1234'"
    yield "application_name", "SET LOCAL application_name = ''"


def current(db, key):
    return db.execute("SELECT current_setting(%s)", (key,)).fetchone()[0]


def observe(db, key, sql, setup=(), finish="ROLLBACK"):
    import psycopg

    before = current(db, key)
    for stmt in setup:
        db.execute(stmt)
    initial = current(db, key)
    reset = db.execute("SELECT reset_val FROM pg_settings WHERE lower(name)=%s", (key,)).fetchone()
    db.execute("BEGIN")
    try:
        cursor = db.execute(sql)
        require(cursor.description is None, ("descriptor", sql))
        effective = current(db, key)
        db.execute(finish)
        return "00000", cursor.statusmessage, effective, initial, current(db, key), reset
    except psycopg.Error as exc:
        db.execute("ROLLBACK")
        require(current(db, key) == initial, ("failure changed setting", sql))
        return exc.sqlstate, None, None, initial, initial, reset
    finally:
        if setup or finish == "COMMIT":
            # Restore the stock defaults between commit controls.
            db.execute("RESET ALL")
            require(current(db, key) == before, ("reset", key, before, current(db, key)))


def compare(args, db, key, q, row, result, finish):
    code, tag, effective, before, after, reset = result
    if args.baseline:
        require(row["status"] == "unsupported", (q, row))
        return
    require("outputSessionSettings" not in row and row["externalConditions"], (q, row))
    r = row["staticContract"]
    require(r["resolution"] == "stock-setting" and r["key"] == key and r["status"] == row["status"]
            and not r["obligations"] and r["operation"] == q.split()[0], (q, row))
    action = r["action"]
    if code != "00000":
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code
                and row["refutation"] == "stock-setting" and action == dict(kind="refuse", sqlState=code)
                and "outputColumns" not in row, (q, result, row))
        return
    require(row["status"] == "valid" and row["commandTag"] == tag and row["evidence"] == "declarative-derivation"
            and row["outputColumns"] == row["resultRows"] == [], (q, result, row))
    if action["kind"] == "restore":
        expected = reset[0] if reset else "off"
        require(reset or key == "default_with_oids", (key, reset))
    elif action["kind"] == "identifier":
        require(key == "search_path", (q, action))
        expected = db.execute("SELECT quote_ident(%s)", (action["name"],)).fetchone()[0]
        if finish == "COMMIT":
            expected = '"public"'  # quote_all_identifiers in the commit control
    else:
        require(action["kind"] == "display", (q, action))
        expected = action["value"]
    committed = finish == "COMMIT" and r["scope"] != "localScope"
    require((effective, after) == (expected, expected if committed else before), (q, result, action))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    samples = list(cases())
    sql = [q for _, q in samples]
    require(len(sql) == len(set(sql)), "duplicate settings")
    results = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "compact.json"
        schema = dict(tables=[])
        left = typed(args.binary, path, sql, schema)
        right = typed(args.binary, path, [a["canonical"] for a in left], dict(schema, rawModeVariables=[]))
        direct(args.binary, path, [(i, sql[i], left[i]["canonical"]) for i in range(0, len(sql), 29)],
               [r["static"] for r in left[::29]])
        for (key, q), x, y in zip(samples, left, right, strict=True):
            c = x["canonical"]
            require((x["ast"], x["static"], c) == (y["ast"], y["static"], y["canonical"]), (q, c))
            result = observe(db, key, q)
            require(result == observe(db, key, c), ("rendering", q, c))
            compare(args, db, key, q, x["static"], result, "ROLLBACK")
            results.append((key, q, c, result[:3]))
        for key, q, setup in [
            ("timezone", "RESET TIME ZONE", "SET TIME ZONE 3"),
            ("search_path", "SET SCHEMA 'public'", "SET quote_all_identifiers TO on"),
            ("application_name", "SET LOCAL application_name = 'local'", "SET application_name = 'before'"),
            ("application_name", "RESET application_name", "SET application_name = 'before'"),
            ("xmloption", "SET XML OPTION DOCUMENT", "SET xmloption TO content"),
        ]:
            x, = typed(args.binary, path, [q], schema)
            for text in (q, x["canonical"]):
                result = observe(db, key, text, [setup], "COMMIT")
                require(result[0] == "00000", (q, result))
                compare(args, db, key, q, x["static"], result, "COMMIT")
        for q, x in zip(GUARDS, typed(args.binary, path, GUARDS, schema), strict=True):
            if q == "SET TIME ZONE 0.33":
                compare(args, db, "timezone", q, x["static"], observe(db, "timezone", q), "ROLLBACK")
            elif q.startswith("SET NAMES "):
                compare(args, db, "client_encoding", q, x["static"], observe(db, "client_encoding", q), "ROLLBACK")
            elif not args.baseline and q in {"SET TRANSACTION DEFERRABLE", "SET TRANSACTION READ WRITE",
                                              "SET enable_made_up = on", "SET search_path TO 1, two",
                                              "SHOW not_an_option"}:
                from check_setting_prerequisites_cli import idle_lookup
                idle_lookup(db, q, x["canonical"], x["static"])
            elif not args.baseline and q == "RESET ALL":
                from check_role_routine_lookup_cli import inspect, observe as observe_reset
                require(x["canonical"] == "RESET ALL;", x["canonical"])
                for form in (q, x["canonical"]):
                    observed = observe_reset(db, x["ast"], form)
                    require(observed["state"] == "00000", observed)
                    inspect(x["static"], observed)
                require(x["static"]["roleRoutineLookup"]["priorDiagnostic"]["code"] == "guc_all", q)
            elif q in {"SET ROLE unknown_actor", "SET SESSION AUTHORIZATION unknown_actor"}:
                check_plan(x["static"], q, "AUTHORIZATION" in q, "unknown_actor", "implicit", baseline=False)
            elif not args.baseline and q in {GUARDS[0], GUARDS[8]}:
                from check_initial_control_settings_cli import compact_control
                key = "timezone" if q == GUARDS[0] else "application_name"
                compact_control(db, key, q, x["canonical"], x["static"])
            else:
                require(x["static"]["status"] == "unsupported", (q, x["static"]))
    counts = dict(sorted(Counter(row[-1][0] for row in results).items()))
    require(len(results) == 290 and counts == {"00000": 201, "0A000": 2, "22023": 87}
            and digest(results) == "95f903f275c400e5e616ef4cefcc2a52de1af00afda5d02e2a072f75a5bfa488",
            ("stock action drift", counts, digest(results)))
    print("Stock settings", len(results), counts, digest(results))


if __name__ == "__main__":
    main()
