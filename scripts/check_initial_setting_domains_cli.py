#!/usr/bin/env python3
"""Initial PostgreSQL 16.15 setting descriptors and value domains.

No ALTER SYSTEM command is executed. Parse/Describe checks the source and
canonical SQL. Read-only catalog queries and transaction-local equivalents
check each reviewed domain. Auto-conf entries are an abstract projection.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe
from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_initial_expressions_cli import typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require, strict_json

# SQL, parameter spelling, isolated input and expected SQLSTATE.
CASES = [
    ("SET LOCAL statement_timeout = '10s';", "statement_timeout", "10s", "00000"),
    ("SHOW server_version;", "server_version", None, "00000"),
    ("SHOW server_version_num", "server_version_num", None, "00000"),
    ("SET LOCAL statement_timeout='5s';", "statement_timeout", "5s", "00000"),
    ("SET LOCAL statement_timeout = '5s';", "statement_timeout", "5s", "00000"),
    ("SHOW server_version_num;", "server_version_num", None, "00000"),
    ("SHOW server_version", "server_version", None, "00000"),
    ("SET statement_timeout='3s'", "statement_timeout", "3s", "00000"),
    ("ALTER SYSTEM SET max_stack_depth='10MB'", "max_stack_depth", "10MB", "22023"),
    ("SET statement_timeout = '30s'", "statement_timeout", "30s", "00000"),
    ("SHOW dynamic_library_path", "dynamic_library_path", None, "00000"),
    ("SET TIME ZONE INTERVAL 'year_5'", "TimeZone", "year_5", "00000"),
    ("SET NAMES 'latin_1'", "client_encoding", "latin_1", "00000"),
    ("SET NAMES 'win_1252'", "client_encoding", "win_1252", "00000"),
    ("SET LOCAL statement_timeout = '3s'", "statement_timeout", "3s", "00000"),
    ("SHOW server_encoding", "server_encoding", None, "00000"),
    ("SHOW wal_level", "wal_level", None, "00000"),
    ("SHOW listen_addresses", "listen_addresses", None, "00000"),
    ("SET LOCAL statement_timeout='3s'", "statement_timeout", "3s", "00000"),
    ("SHOW lc_monetary", "lc_monetary", None, "00000"),
    ("SET LOCAL statement_timeout='2s'", "statement_timeout", "2s", "00000"),
    ("SET LOCAL statement_timeout = '2s';", "statement_timeout", "2s", "00000"),
    ("SET LOCAL lock_timeout = 0;", "lock_timeout", "0", "00000"),
    ("ALTER SYSTEM SET enable_seqscan TO off", "enable_seqscan", "off", "00000"),
    ("SET server_version TO '16'", "server_version", "16", "55P02"),
    ("SHOW data_directory", "data_directory", None, "00000"),
    ("SET timezone_abbreviations TO 'Default'", "timezone_abbreviations", "Default", "00000"),
    ("SET LOCAL statement_timeout = '5s'", "statement_timeout", "5s", "00000"),
    ("ALTER SYSTEM SET enable_seqscan TO 'OfF'", "enable_seqscan", "OfF", "00000"),
    ("ALTER SYSTEM SET \"Enable_SeqScan\" = true", "Enable_SeqScan", "true", "00000"),
    ("ALTER SYSTEM SET enable_indexscan = false", "enable_indexscan", "false", "00000"),
    ("ALTER SYSTEM SET log_min_messages TO debug2", "log_min_messages", "debug2", "00000"),
    ("ALTER SYSTEM SET enable_seqscan = no", "enable_seqscan", "no", "00000"),
    ("ALTER SYSTEM SET enable_seqscan = DEFAULT", "enable_seqscan", None, "00000"),
    ("ALTER SYSTEM RESET application_name", "application_name", None, "00000"),
    ("ALTER SYSTEM SET enable_seqscan = 'maybe'", "enable_seqscan", "maybe", "22023"),
    ("ALTER SYSTEM SET enable_seqscan = ON, OFF", "enable_seqscan", "ON, OFF", "22023"),
    ("ALTER SYSTEM SET log_min_messages TO absent", "log_min_messages", "absent", "22023"),
    ("ALTER SYSTEM RESET enable_seqscan", "enable_seqscan", None, "00000"),
    ("ALTER SYSTEM SET enable_indexscan TO on", "enable_indexscan", "on", "00000"),
    ("SHOW max_prepared_transactions", "max_prepared_transactions", None, "00000"),
    ("SET max_stack_depth TO '100 kB'", "max_stack_depth", "100 kB", "00000"),
    ("SET max_stack_depth TO '99kB'", "max_stack_depth", "99kB", "22023"),
    ("SET debug_discard_caches TO '1kB'", "debug_discard_caches", "1kB", "22023"),
    ("SET wal_skip_threshold TO -1", "wal_skip_threshold", "-1", "22023"),
    ("SET session_preload_libraries TO 'a,b'", "session_preload_libraries", "a,b", "00000"),
    ("SET restrict_nonsystem_relation_kind TO 'table'", "restrict_nonsystem_relation_kind", "table", "22023"),
    ("SET createrole_self_grant TO 'Set, INHERIT'", "createrole_self_grant", "Set, INHERIT", "00000"),
    ("SET createrole_self_grant TO 'admin'", "createrole_self_grant", "admin", "22023"),
    # Additional unit, qualifier, hook and boundary controls.
    ("SHOW timezone_abbreviations", "timezone_abbreviations", None, "00000"),
    ("SHOW lock_timeout", "lock_timeout", None, "00000"),
    ("SHOW data_checksums", "data_checksums", None, "00000"),
    ("SHOW \"WAL_LEVEL\"", "wal_level", None, "00000"),
    ("SET statement_timeout=1001", "statement_timeout", "1001", "00000"),
    ("SET statement_timeout='2d'", "statement_timeout", "2d", "00000"),
    ("SET lock_timeout='1 min'", "lock_timeout", "1 min", "00000"),
    ("SET lock_timeout='3600000ms'", "lock_timeout", "3600000ms", "00000"),
    ("SET statement_timeout='2147483647ms'", "statement_timeout", "2147483647ms", "00000"),
    ("SET statement_timeout='2147483648ms'", "statement_timeout", "2147483648ms", "22023"),
    ("SET statement_timeout='-1s'", "statement_timeout", "-1s", "22023"),
    ("SET lock_timeout='-1'", "lock_timeout", "-1", "22023"),
    ("SET lock_timeout='1.5s'", "lock_timeout", "1.5s", "00000"),
    ("SET statement_timeout='017'", "statement_timeout", "017", "00000"),
    ("SET lock_timeout='010s'", "lock_timeout", "010s", "00000"),
    ("SET lock_timeout='09s'", "lock_timeout", "09s", "22023"),
    ("SET lock_timeout='017.1s'", "lock_timeout", "017.1s", "00000"),
    ("SET lock_timeout='08.1s'", "lock_timeout", "08.1s", "22023"),
    ("SET statement_timeout='0.001s'", "statement_timeout", "0.001s", "00000"),
    ("SET statement_timeout='2147483.647s'", "statement_timeout", "2147483.647s", "00000"),
    ("SET statement_timeout='2147483.648s'", "statement_timeout", "2147483.648s", "22023"),
    ("SET TIME ZONE INTERVAL 'day_01'", "TimeZone", "day_01", "00000"),
    ("SET TIME ZONE INTERVAL 'month_2'", "TimeZone", "month_2", "00000"),
    ("SET TIME ZONE INTERVAL 'year_0'", "TimeZone", "year_0", "00000"),
    ("SET TIME ZONE INTERVAL 'second_59'", "TimeZone", "second_59", "00000"),
    ("SET NAMES 'latin-1'", "client_encoding", "latin-1", "00000"),
    ("SET NAMES 'win1252'", "client_encoding", "win1252", "00000"),
    ("ALTER SYSTEM SET log_min_messages TO debug", "log_min_messages", "debug", "00000"),
    ("ALTER SYSTEM SET log_min_messages TO PANIC", "log_min_messages", "panic", "00000"),
    ("ALTER SYSTEM RESET enable_indexscan", "enable_indexscan", None, "00000"),
    ("ALTER SYSTEM SET application_name TO 'external'", "application_name", "external", "00000"),
    ("SET max_stack_depth='1MB'", "max_stack_depth", "1MB", "00000"),
    ("SET timezone_abbreviations='not_a_real_file'", "timezone_abbreviations", "not_a_real_file", "22023"),
]


def domain(db, spelling, raw):
    """Only typed session values enter set_config, always with is_local."""
    import psycopg
    if spelling == "client_encoding":
        oid, name = db.execute("""
            SELECT pg_char_to_encoding(s), pg_encoding_to_char(pg_char_to_encoding(s))
              FROM (VALUES (%s::text)) arg(s)
        """, (raw,)).fetchone()
        require(oid in (8, 24), (raw, oid))
        count, = db.execute("""
            SELECT count(*) FROM pg_conversion
             WHERE condefault AND ((conforencoding=6 AND contoencoding=%s)
                                  OR (conforencoding=%s AND contoencoding=6))
        """, (oid, oid)).fetchone()
        require(count == 2, (raw, count))
        return "00000", name
    if spelling == "session_preload_libraries":
        # No load or preload operation. GUC_LIST_QUOTE quotes each identifier.
        return "00000", db.execute("SELECT quote_ident(%s)", (raw,)).fetchone()[0]
    try:
        with db.transaction(force_rollback=True):
            if spelling == "TimeZone":
                value, = db.execute("""
                    SELECT set_config('TimeZone', 'INTERVAL ' || quote_literal(%s::interval::text), true)
                """, (raw,)).fetchone()
            elif raw == "ON, OFF":
                db.execute("SET LOCAL enable_seqscan = ON, OFF")
                raise AssertionError("Expected a scalar-only setting")
            else:
                require(spelling.lower() in {
                    "enable_seqscan", "enable_indexscan", "log_min_messages", "application_name",
                    "statement_timeout", "lock_timeout", "server_version", "timezone_abbreviations",
                    "max_stack_depth", "wal_skip_threshold", "debug_discard_caches",
                    "restrict_nonsystem_relation_kind", "createrole_self_grant"
                }, spelling)
                value, = db.execute("SELECT set_config(%s,%s,true)", (spelling, raw)).fetchone()
        return "00000", value
    except psycopg.Error as exc:
        return exc.sqlstate, None


def direct(binary, tier, sql, schema=None):
    args = [binary, "--assurance", tier]
    if schema:
        args.extend(["--schema", schema])
    p = subprocess.run(args, input=sql, text=True, capture_output=True, timeout=30)
    r = strict_json(p.stdout)
    require(not p.stderr and EXIT_CODES[r["status"]] == p.returncode, (sql, p))
    return r


def stock_action(binary, schema, text, name, raw, supplied, outcome):
    """Check the immediate value or refusal before any LOCAL change expires."""
    state, display = outcome
    action = (dict(kind="display", value=display) if state == "00000"
              else dict(kind="refuse", sqlState=state))
    if name == "session_preload_libraries":
        # The compact plan retains one identifier. PostgreSQL's quote_ident
        # supplies the display for this fixture without loading a library.
        require((raw, state, display) == ("a,b", "00000", '"a,b"'), (text, raw, outcome))
        action = dict(kind="identifier", name=raw)
    for tier, expected in (("contract", "valid" if state == "00000" else "invalid"),
                           ("checked", "checked" if state == "00000" else "rejected")):
        answer = direct(binary, tier, text, schema)
        if tier == "contract":
            require(answer == supplied, (text, supplied))
        plan = answer["staticContract"]
        require(answer["status"] == expected and plan["resolution"] == "stock-setting"
                and plan["key"] == name and plan["action"] == action and not plan["obligations"]
                and (plan["scope"] == "localScope") == text.startswith("SET LOCAL")
                and "outputSessionSettings" not in answer, (text, tier, action, answer))
        if name == "session_preload_libraries":
            require(plan["input"] == dict(arity=1, kind="values") and plan["settings"] == [name]
                    and plan["operation"] == answer["commandTag"] == "SET" and plan["scope"] == "implicit"
                    and plan["conditions"] == answer["externalConditions"]
                    and any("quote_all_identifiers" in c for c in plan["conditions"])
                    and any("SET on this parameter" in c for c in plan["conditions"]), (text, tier, answer))
        if state != "00000":
            require(answer["diagnostic"]["code"] == "postgresql." + state, (text, tier, answer))


def compare(sql, r, name, raw, state, display, tier):
    checked = tier == "checked"
    valid = state == "00000"
    expected = ("checked" if checked else "valid") if valid else ("rejected" if checked else "invalid")
    require(r["status"] == expected and r["externalConditions"], (sql, r))
    if not valid:
        require(r["diagnostic"]["code"] == "postgresql." + state, (sql, r))
    elif sql.startswith("ALTER SYSTEM"):
        entries = [] if raw is None else [[name, raw]]
        require(r["initialAdministration"] == {"configuration": {"entries": entries}}, (sql, r))
    elif sql.startswith("SHOW"):
        col, = r["outputColumns"]
        require(col["name"] == name and col["type"] == "text" and r["commandTag"] == "SHOW", (sql, r))
        if "resultRows" in r:
            require(r["resultRows"] == [[display]], (sql, display, r))
    else:
        local = sql.startswith("SET LOCAL")
        entry, = [item for item in r["outputSessionSettings"]["entries"] if item["name"] == name]
        image = {"display": "0" if local else display, "overridden": not local}
        require(r["commandTag"] == "SET" and all(entry[k] == image for k in
                ("current", "onCommit", "onRollback")), (sql, image, entry))
        require(r["warnings"] == (["SET LOCAL can only be used in transaction blocks"] if local else []), sql)


def descriptor(item, name, status):
    # Three planner switches already have a table-independent declarative
    # setting judgment. Preserve it when probing the global descriptor set.
    require(item["status"] == status and item["commandTag"] == "SHOW" and item["catalogUnchanged"]
            and item["outputColumns"] == [{"name": name, "type": "text", "nullable": False}], (name, item))
    if name not in {"enable_hashjoin", "enable_indexscan", "enable_seqscan"}:
        require(item["profile"] == "sqlean-pg16-utility-options-v0.1" and
                item["externalConditions"] and "resultRows" not in item and
                "outputSessionSettings" not in item, (name, item))


def registry(db, cache, binary, explicit):
    """Read-only SHOW descriptors for all build-independent stock names."""
    source = (ROOT / "SQLean/InitialCatalog/ParameterNames.lean").read_text()
    names = set(re.findall(r'"(\w+)"', source.split("private def optional")[0]))
    require(len(names) == 368, len(names))
    mixed = {"timezone": "TimeZone", "datestyle": "DateStyle", "intervalstyle": "IntervalStyle"}
    for name in sorted(names):
        native = observe(db, 'SHOW "' + name + '"', cache)
        require(native == dict(status="described", parameters=[],
                               columns=[[mixed.get(name, name), "text"]]), (name, native))
    ordered = sorted(names) + ["sort_mem", "vacuum_mem"]
    mixed.update({"sort_mem": "work_mem", "vacuum_mem": "maintenance_work_mem"})
    forms = ['SHOW "' + name + '"' for name in ordered]
    # Batch SQL over the public typed script interface with one shared
    # table snapshot. The server cannot supply setting values to SQLean.
    for canonical in (False, True):
        p = subprocess.run([binary, "--postgres-typed", "--schema", explicit],
                           input=";".join(s.removesuffix(";") for s in forms),
                           text=True, capture_output=True, timeout=30, check=True)
        rows = strict_json(p.stdout)["statements"]
        for raw, sql, row in zip(ordered, forms, rows, strict=True):
            column = mixed.get(raw, raw)
            descriptor(row["static"], column, "valid")
            require(observe(db, sql, cache) == dict(status="described", parameters=[],
                    columns=[[column, "text"]]), (sql, column))
            if canonical:
                require(row["canonical"] == sql, sql)
        forms = [row["canonical"] for row in rows]
    return len(names)


def check(db, binary, explicit):
    require(db.info.server_version == 160015, db.info.server_version)
    explicit.write_text('{"tables":[]}')
    cache = {}
    records = []
    counts = Counter()
    stock = Counter()
    for index, (sql, name, raw, state) in enumerate(CASES):
        first, canonical = typed(binary, sql)
        compact = sql.startswith("SET ") and name in {
            "statement_timeout", "lock_timeout", "wal_skip_threshold", "server_version", "client_encoding",
            "restrict_nonsystem_relation_kind", "createrole_self_grant", "session_preload_libraries",
        }
        outcome = None
        for text in (sql, canonical):
            fact = observe(db, text, cache)
            cols = [[name, "text"]] if sql.startswith("SHOW") else []
            require(fact == dict(status="described", parameters=[], columns=cols), (text, fact))
            result, again = typed(binary, text)
            require(first == result and canonical == again, (sql, text, first, result))
            supplied = typed(binary, text, explicit)[0]
            from check_initial_standalone_ddl_cli import previous as before_ddl
            supplied = before_ddl(supplied, result, text)
            if sql.startswith("SHOW"):
                descriptor(supplied, name, "valid")
                require(direct(binary, "contract", text, explicit) == supplied, (text, supplied))
                descriptor(direct(binary, "checked", text, explicit), name, "checked")
            elif sql.startswith("ALTER SYSTEM ") and name.lower() in {
                    "enable_seqscan", "enable_indexscan", "log_min_messages", "application_name"}:
                # Compare the proposed edit against the isolated input.
                # These checks never modify the cluster configuration.
                write = dict(clearAll=False, remove=[name], append=[] if raw is None else [[name, raw]])
                require(supplied["externalConditions"] and
                        supplied["status"] == ("valid" if state == "00000" else "invalid") and
                        supplied["fileAction"]["write"] == (write if state == "00000" else None) and
                        (state == "00000" or supplied["diagnostic"]["code"] == "postgresql." + state),
                        (text, supplied))
            elif index in {11, 26, 41, 42, 43, 70, 71, 72, 73, 80}:
                from check_setting_prerequisites_cli import idle_lookup
                require(sql.startswith("SET ") and
                        (supplied["sessionLookup"]["sqlstate"] or "00000") == state, (text, supplied))
                idle_lookup(db, sql, canonical, supplied)
            elif not compact:
                require(supplied["status"] == "unsupported", (text, "explicit"))
            if outcome is None:
                if sql.startswith("SHOW"):
                    value = None
                    if "resultRows" in first:
                        value, = db.execute("SELECT current_setting(%s)", (name,)).fetchone()
                    outcome = "00000", value
                else:
                    if sql.startswith("ALTER SYSTEM"):
                        writable, = db.execute("""
                            SELECT context <> 'internal' AND has_parameter_privilege(name, 'ALTER SYSTEM')
                              FROM pg_settings WHERE name=lower(%s)
                        """, (name,)).fetchone()
                        require(writable, name)
                    outcome = domain(db, name, raw)
                require(outcome[0] == state, (sql, outcome, state))
            if compact:
                stock_action(binary, explicit, text, name, raw, supplied, outcome)
            for tier in ("contract", "checked"):
                answer = direct(binary, tier, text)
                if tier == "contract":
                    require(answer == first, (text, answer, first))
                compare(sql, answer, name, raw, state, outcome[1], tier)
        records.append((sql, canonical, name, raw, outcome))
        counts[first["status"]] += 1
        if compact:
            stock[supplied["status"]] += 1
    digest = hashlib.sha256(json.dumps(records).encode()).hexdigest()
    require(stock == {"valid": 28, "invalid": 10}, ("compact setting actions", stock))
    require(counts == {"valid": 65, "invalid": 17} and
            digest == "177378aa4dbd37920b698b9d803f694be1e3a26d3deaa14734dfa102fa457376", (counts, digest))
    return dict(counts=dict(counts), spellings=2 * len(records), observed_sha256=digest,
                stock_descriptors=registry(db, cache, binary, explicit))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=EXE, type=Path)
    parser.add_argument("--local-bin", required=True, type=Path)
    args = parser.parse_args()
    binary_sha = hashlib.sha256(args.binary.read_bytes()).hexdigest()
    with TemporaryDirectory() as tmp, connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h") + 1], user=pg[pg.index("-U") + 1], dbname="postgres",
            autocommit=True, options="-c default_transaction_read_only=on") as db:
        report = check(db, args.binary, Path(tmp) / "empty.json")
    require(binary_sha == hashlib.sha256(args.binary.read_bytes()).hexdigest(), "Binary changed")
    print(json.dumps(dict(binary_sha256=binary_sha, **report), sort_keys=True))


if __name__ == "__main__":
    main()
