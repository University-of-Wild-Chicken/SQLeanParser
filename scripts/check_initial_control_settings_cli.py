#!/usr/bin/env python3
"""Check standalone session-setting judgments against isolated PostgreSQL 16.15."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_extension_opclass_cli import arguments, report
from check_initial_routine_options_cli import assurance
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_stock_settings_cli import current, observe

# Distinct texts from the open guc_catalog cohort. Pin original and rendered
# SQL before running either spelling, including the additional boundary cases.
CASES = [
    "SET SESSION TIME ZONE INTERVAL 'bogus_8' HOUR",
    "SET TIME ZONE '.'",
    "SET TIME ZONE '0xAp0'",
    "SET TIME ZONE '1.5 '",
    "SET TIME ZONE '1e-'",
    "SET TIME ZONE '1e-101'",
    "SET TIME ZONE '1e9999999999'",
    "SET TIME ZONE 'Invalid/City'",
    "SET TIME ZONE 'UTC+2'",
    "SET TIME ZONE 'unknown_zone'",
    "SET application_name FROM CURRENT",
    "SET application_name TO 'db=test'",
    "SET datestyle TO 'default, ISO'",
    "SET datestyle TO 'euro'",
    "SET default_text_search_config=missing_test_config",
    "SET geqo_seed TO '1e-3'",
    "SET idle_in_transaction_session_timeout TO '.25d'",
    "SET idle_in_transaction_session_timeout TO '1h'",
    "SET idle_session_timeout TO '1.5h'",
    "SET idle_session_timeout TO '2d'",
    "SET lc_numeric = 'C.UTF-8'",
    "SET lock_timeout TO '+.1ms'",
    "SET lock_timeout TO 'oops'",
    "SET plpgsql.extra_warnings TO 'stricter'",
    "SET restrict_nonsystem_relation_kind = 'vïew'",
    "SET statement_timeout TO '1m'",
    "SET vacuum_cost_delay TO '40.0001ms'",
    "SET work_mem TO '  2MB  '",
    "SET work_mem TO '+.1MB'",
    "SET work_mem TO '-1MB'",
    "SET work_mem TO '0.1MB'",
    "SET work_mem TO '0100'",
    "SET work_mem TO '1.234GB'",
    "SET work_mem TO '1.5MB'",
    "SET work_mem TO '1M'",
    "SET work_mem TO '1e2'",
    "SET work_mem TO '2 MB'",
    "SET work_mem TO '2mb'",
    "SET work_mem TO '63.5kB'",
    "SET work_mem TO '65023B'",
    "SET work_mem TO '65024B'",
    "SET work_mem TO 'wrong'",
    "SET work_mem TO 1.25e3",
]
CONTROLS = [
    "SET LOCAL work_mem TO '64.5kB'",
    "SET SESSION work_mem TO '65.5kB'",
    "SET work_mem TO '2.0TB'",
    "SET work_mem TO '1.5005GB'",
    "SET geqo_seed TO '1.0001'",
    "SET LOCAL geqo_seed TO '3e-4'",
    "SET vacuum_cost_delay TO '100.0006ms'",
    "SET LOCAL vacuum_cost_delay TO '8.0001ms'",
    "SET TIME ZONE '0x1.8p1'",
    "SET TIME ZONE '1e+'",
    "SET LOCAL TIME ZONE 'UTC+7'",
    "SET datestyle TO 'ISO, DEFAULT'",
    "SET plpgsql.extra_errors TO 'stricter'",
    "SET default_text_search_config TO 'other_config'",
]
PAIRS = ("8d89eb5cc2d97fd4f13dd7d1ba7f561b4e60aa6087dd1a726bb494f1629ecc19",
         "a2d050883ee0ec2ba5479f3eac4bbd6aa646b57746d0fe5a10b3cc24f4cd02b8")
NATIVE = ("3717307e0611f9f09bf72644d130f4cba5fc0a8eb98a40b470fd200159f54ef9",
          "fba68e3950ca7b725de8ff111a93bb7c19d028471ab36833d30f659a3a9a59c3")
PRIOR = {
    "default": ("e306c384d9c50dcddac7bd28cc30380daeb4182f1982725d9bcdb7b604f18646",
                "6c57bc45b6c53de7b8be0e7168a25991c5ee48ce54d5d0ed898185e227f6cd83"),
    "compact": ("154a97a0572e2fc763c0a57e9c4ad9e42ed7507991353c5aae450c4893265a4d",
                "138ec944ac749b1f630ce0693be8b79e85cccff53e8dd1aaa8672226f8e867c0"),
}
RETAINED = {0, 11, 16, 17, 18, 19, 36}
EARLIER = "8692c1d6deb1eee3ef43f51cde99ce0b48712bacb79ac31d112ac36b761161b7"
RICH = "916c4a69f2d809e92396a066bc80c11bbb757ea431aa8a45449fee3ebfd10565"


def rule(key, sql):
    if key == "timezone":
        return "interval-input" if "INTERVAL" in sql else "time-zone"
    if key == "application_name":
        return "current-application" if "FROM CURRENT" in sql else "application-name"
    if key.endswith("_timeout"):
        return "integer-timeout"
    return {"datestyle": "legacy-date-style", "default_text_search_config": "missing-text-configuration",
            "geqo_seed": "unit-real", "lc_numeric": "numeric-locale",
            "plpgsql.extra_errors": "unknown-plpgsql-check", "plpgsql.extra_warnings": "unknown-plpgsql-check",
            "restrict_nonsystem_relation_kind": "unknown-relation-kind",
            "vacuum_cost_delay": "real-milliseconds", "work_mem": "integer-memory"}[key]


def inspect(row, key, sql, observed):
    code, tag, display, before, restored, _ = observed
    local = sql.startswith("SET LOCAL ")
    scope = "local" if local else ("session" if sql.startswith("SET SESSION ") else "implicit")
    base = dict(display=before, overridden=False)
    final = base if local or code != "00000" else dict(display=display, overridden=True)
    expected = dict(key=key, scope=scope, rule=rule(key, sql), sqlstate=code, display=display,
                    before=base, current=final, reset=base, onCommit=final, onRollback=final)
    require(before == restored and row["controlSetting"] == expected and row["externalConditions"]
            and row["priorDiagnostic"]["code"] == "guc_catalog" and "outputSessionSettings" not in row,
            (sql, row, expected))
    if code == "00000":
        warnings = ["SET LOCAL can only be used in transaction blocks"] if local else []
        require(row["status"] == "valid" and row["commandTag"] == tag == "SET"
                and row["resultRows"] == row["outputColumns"] == [] and row["warnings"] == warnings, (sql, row))
    else:
        require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code and
                "commandTag" not in row and "outputColumns" not in row, (sql, row))
    return expected


def compact_control(db, key, sql, canonical, row):
    rendered = sql if key == "timezone" else sql.replace(key, f'"{key}"', 1).replace(" = ", " TO ")
    require(sql in CASES and canonical == rendered + ";", ("setting control rendering", sql, canonical))
    observed = observe(db, key, sql)
    require(observed == observe(db, key, canonical), (sql, canonical))
    plan = row["staticContract"]
    require(plan["status"] == "unsupported" and plan["resolution"] == "registration" and
            plan["obligations"] == [dict(field="sessionSettings", type="SessionGucContract.State")], row)
    return inspect(row, key, sql, observed)


def idle(db, key, sql, observed):
    """Check persistence separately from the rollback-only value observation."""
    import psycopg
    code, tag, display, before, _, _ = observed
    notices = []

    def record(diagnostic):
        if diagnostic.severity_nonlocalized == "WARNING":
            notices.append(diagnostic.message_primary)

    def source():
        return db.execute("SELECT source FROM pg_settings WHERE lower(name)=%s", (key,)).fetchone()[0]

    initial = source()
    require(initial != "session", ("non-default source", sql, initial))
    db.add_notice_handler(record)
    try:
        try:
            cursor = db.execute(sql)
        except psycopg.Error as exc:
            require(exc.sqlstate == code and current(db, key) == before and source() == initial,
                    (sql, code, exc.sqlstate))
        else:
            local = sql.startswith("SET LOCAL ")
            require(code == "00000" and cursor.statusmessage == tag and
                    current(db, key) == (before if local else display) and
                    source() == (initial if local else "session"), (sql, observed))
            require(notices == (["SET LOCAL can only be used in transaction blocks"] if local else []),
                    (sql, notices))
    finally:
        db.remove_notice_handler(record)
        db.execute("RESET ALL")
        require(current(db, key) == before and source() == initial, ("reset", sql))


def verify_assurance(binary, sql, path, row):
    require(assurance(binary, sql, "contract", path) == row, ("direct contract", sql))
    ok = row["status"] == "valid"
    expected = dict(row, assurance="executable", status="checked" if ok else "rejected")
    if ok:
        expected.update(evidence="checker-acceptance", typePrecision="family")
    require(assurance(binary, sql, "checked", path) == expected, ("checked assurance", sql, row))


def pins(items):
    return fingerprint(items[:len(CASES)]), fingerprint(items[len(CASES):])


def main():
    args = arguments()
    texts = CASES + CONTROLS
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "empty.json"
        default = typed(args.binary, path, texts, None)
        forms = [r["canonical"] for r in default]
        pairs = list(zip(texts, forms, strict=True))
        require(len(set(texts)) == 57 and pins(pairs) == PAIRS, "reviewed SQL drift")
        rich = typed(args.binary, path, texts, dict(tables=[], rawModeVariables=["witness"]))
        require(fingerprint([r["static"] for r in rich]) == RICH, "nonempty context changed")
        compact = typed(args.binary, path, texts, dict(tables=[]))
        modes = [("default", default, None), ("compact", compact, path)]
        for mode, rows, schema in modes:
            printed = typed(args.binary, path, forms, None if schema is None else dict(tables=[]))
            for q, x, y, z in zip(texts, rows, printed, default, strict=True):
                require(x["ast"] == y["ast"] == z["ast"] and x["canonical"] == y["canonical"] == z["canonical"]
                        and x["static"] == y["static"], ("round trip", q))
            prior = [(r["static"].get("staticContract"), r["static"]["priorDiagnostic"])
                     for i, r in enumerate(rows) if mode == "default" or i not in RETAINED]
            cut = len(CASES) - (0 if mode == "default" else len(RETAINED))
            require((fingerprint(prior[:cut]), fingerprint(prior[cut:])) == PRIOR[mode], (mode, "prior obligations"))
        require(fingerprint([compact[i]["static"] for i in sorted(RETAINED)]) == EARLIER, "earlier judgments")
        records, native = [], []
        with local_cluster(args.local_bin) as db:
            db.execute("LOAD 'plpgsql'")
            db.execute("RESET ALL")
            for i, (q, form) in enumerate(pairs):
                start = 2 if q.startswith(("SET LOCAL ", "SET SESSION ")) else 1
                key = "timezone" if "TIME ZONE" in q else q.split()[start].split("=")[0]
                observed = observe(db, key, q)
                require(observed == observe(db, key, form), ("native rendering", q, form))
                code, _, display, before, _, _ = observed
                for sql in (q, form):
                    idle(db, key, sql, observed)
                native.append((key, code, display, before))
                record = dict(sql=q, canonical=form, sqlstate=code, key=key, display=display, before=before)
                for mode, rows, schema in modes:
                    row = rows[i]["static"]
                    if mode == "compact" and i in RETAINED:
                        require("controlSetting" not in row and row["status"] ==
                                ("valid" if code == "00000" else "invalid"), (q, row))
                        record[mode] = None
                    else:
                        record[mode] = inspect(row, key, q, observed)
                    for sql in (q, form):
                        verify_assurance(args.binary, sql, schema, row)
                records.append(record)
        require(pins(native) == NATIVE, "PostgreSQL settings observations changed")
    report(args, __file__, records, len(CASES))


if __name__ == "__main__":
    main()
