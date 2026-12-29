#!/usr/bin/env python3
"""Verify SQL creation and first invocation separately on the initial PG16.15 catalog."""
import hashlib
import re
import subprocess


# Exact reviewed source and canonical SHA-256 pairs. The queries run only in a
# fresh, rollback-isolated native backend. Names and line numbers are provenance.
PROBES = {
    # contrib/citext/sql/create_index_acl.sql:29
    "c6f2ded95b3e25f7aeaa4e9a90dea9b34699d14b2db3903a5fa843cec1d3d49e":
        ("c2330a731269a332e75e6c75e2b4905c1798b46db1849e2b362981c25b75e8c5",
         "SELECT public.setter(); SHOW search_path", "00000", ["t", "s"]),
    # contrib/pg_stat_statements/sql/level_tracking.sql:37
    "4784057ac87ada12ad8c4c4e835e6189063af6f689407351610228a634e987dc":
        ("f73d3c2ecc4ee39f7fdadada3ec31152fbe67d15a6da2024738c92461e3ae3e3",
         "CALL proc_with_utility_stmt()", "42704", 'unrecognized configuration parameter "pg_stat_statements.track"'),
    # src/test/regress/sql/privileges.sql:1275,1324
    "874f63ba7abc845af8275df6a25553a349681e4c3b0154ec7b20a412684a48a7":
        ("e3dc4e041210e378d1a355dc74861658127e2d9f8c7418e504ccd2479d51904e",
         "SELECT unwanted_grant()", "42704", 'role "regress_sro_user" does not exist'),
    "9e144df445c90609bbcb35e64bfcd08a49bab20384b9413d07ada06cbe6c62d5":
        ("ef70ce26d9e8e66815b183989fdd54e27a15d56eaf3cc76c4e6937991b631d7a",
         "SELECT dogrant_ok()", "42704", 'role "regress_priv_user5" does not exist'),
    # src/test/regress/sql/subscription.sql:243
    "3f497cd952979689c0cd22f67113479aa21fffb8ecc996cfb5bd78a8c5b8cd8b":
        ("15c1c1a4fa61328dce5d892cefd8cb08aff80e8ef24eaa7c01c480ecc9cf03e1",
         "SELECT func()", "42704", 'subscription "regress_testsub" does not exist'),
    # src/test/regress/sql/vacuum.sql:49
    "b28bdd4b41bbba6d462a9d9f7e6d735282672a5e6c04032f4fbb234a8f4c975a":
        ("a47e5d601f212f77bfd58ea4a5d00112ba07e0e9f3cc89bfbff3c7567c3a3e83",
         "SELECT do_analyze(), 'completed'", "00000", ["|completed"]),
    # src/test/regress/sql/window.sql:1890
    "3b7a94e0425a48fec5fd6b35c00b685fca16c4d0ecb7d6116aa7e40d71df3080":
        ("7a9f6757c3515584c2eeb3d6ea75d834a6dbee377745be18a0529811aebd59fa",
         "SELECT * FROM pg_temp.f(1) ORDER BY 1", "00000", ["{1,2}", "{2,3}", "{3,4}", "{4,5}", "{5}"]),
}


def digest(sql):
    return hashlib.sha256(sql.encode()).hexdigest()


def invocation_receipt(key, canonical_hash, expected):
    if key not in PROBES:
        return None
    rendered, query, code, outcome = PROBES[key]
    if (canonical_hash, expected) != (rendered, code):
        raise AssertionError(("unreviewed SQL invocation", key, canonical_hash, expected))
    return {"creationSqlstate": "00000", "query": query, "invocationSqlstate": code,
            **({"rows": list(outcome)} if code == "00000" else {"message": outcome})}


def run(pg, sql):
    p = subprocess.run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose", "-c", sql],
                       text=True, capture_output=True, timeout=45)
    if not p.returncode:
        return "00000", p.stdout.splitlines(), ""
    error = re.search(r"ERROR:  ([0-9A-Z]{5}): ([^\n]+)", p.stderr)
    if not error:
        raise AssertionError((sql, p.stderr))
    return error.group(1), p.stdout.splitlines(), error.group(2)


def invoke(pg, text, key, canonical_hash, expected):
    receipt = invocation_receipt(key, canonical_hash, expected)
    if not receipt or digest(text) not in (key, canonical_hash):
        raise AssertionError(("unreviewed routine text", key))
    ddl = "BEGIN;" + text.rstrip(";") + ";"
    creation = run(pg, ddl + "ROLLBACK")
    if creation != ("00000", [], ""):
        raise AssertionError((text, "creation", creation))
    # Check that this backend reached the call before attributing any
    # subsequent error to invocation. Roll back all session/catalog effects.
    code, lines, message = run(pg, ddl + "SELECT 'registered';" + receipt["query"] + ";ROLLBACK")
    if (code, lines, message) != (expected, ["registered", *receipt.get("rows", [])], receipt.get("message", "")):
        raise AssertionError((text, receipt, code, lines, message))
    return receipt


def sources():
    from check_vendored_postgresql_cli import source_spans, vendored_sources
    matches = {}
    files = {"create_index_acl", "level_tracking", "privileges", "subscription", "vacuum", "window"}
    for _, path, _ in vendored_sources():
        if path.stem not in files:
            continue
        text = path.read_text()
        for kind, start, end in source_spans(text):
            if kind == "sql":
                sql = text[start:end]
                key = digest(sql)
                if key in PROBES:
                    assert key not in matches, key
                    matches[key] = sql
    assert matches.keys() == PROBES.keys()
    return matches


def stock(pg):
    from check_create_schema_cli import native
    assert native(pg, "SHOW server_version_num") == "160015"
    assert native(pg, "SHOW check_function_bodies") == "on"
    assert native(pg, "SELECT current_user,current_database(),current_schemas(true)") == "sqlean_test|postgres|{pg_catalog,public}"
    assert native(pg, "SELECT count(*) FROM pg_subscription") == "0"
    assert native(pg, "SELECT count(*) FROM pg_settings WHERE name LIKE 'pg_stat_statements.%'") == "0"
    assert native(pg, """SELECT pg_get_userbyid(relowner),relkind,relacl::text,
        ARRAY(SELECT attname FROM pg_attribute a WHERE a.attrelid=c.oid AND attnum>0 ORDER BY attnum)
        FROM pg_class c WHERE oid='pg_catalog.pg_am'::regclass""") == (
            "sqlean_test|r|{sqlean_test=arwdDxt/sqlean_test,=r/sqlean_test}|{oid,amname,amhandler,amtype}")


def compare(pg, path):
    from check_initial_creation_cli import direct, typed
    path.write_text('{"tables":[]}')
    for key, source in sources().items():
        canonical_hash, query, expected, _ = PROBES[key]
        rendered = typed(source)["canonical"]
        assert digest(rendered) == canonical_hash
        assert invocation_receipt(digest(source + " "), canonical_hash, expected) is None
        receipts = []
        for sql in (source, rendered):
            receipts.append(invoke(pg, sql, key, canonical_hash, expected))
            status = "valid" if expected == "00000" else "invalid"
            doc = typed(sql)["static"]
            assert doc == direct(sql), doc
            assert doc["stage"] == "sql-body" and doc["status"] == status, (sql, doc)
            assert doc["profile"] == "sqlean-pg16-routine-body-v0.1"
            checked = direct(sql, level="checked")
            assert checked["stage"] == "sql-body", checked
            assert checked["status"] == ("checked" if status == "valid" else "rejected")
            if status == "invalid":
                for result in (doc, checked):
                    assert result["diagnostic"]["code"] == "postgresql." + expected
            # Open catalogs cannot inherit absent extension, role, or subscription facts.
            # The framed projection has a separate derivation under stock overloads.
            for extra in (["--schema", str(path)], ["--max-depth", "1024"]):
                prior = direct(sql, extra)
                assert typed(sql, extra)["static"] == prior
                if extra[0] == "--schema" and "public.setter()" in query:
                    assert prior["status"] == "valid" and prior["stage"] == "sql-body" and prior["externalConditions"]
                    assert prior["sqlInstallation"]["rule"] == "set-search-path"
                    assert prior["settingPlan"][0]["action"] == dict(kind="identifier", name="s")
                    assert "changedSettings" not in prior and "sessionCommands" not in prior
                    verified = direct(sql, extra, level="checked")
                    assert verified["status"] == "checked" and verified["settingPlan"] == prior["settingPlan"]
                    continue
                if extra[0] == "--schema" and "pg_temp.f(" in query:
                    assert prior["status"] == "valid" and prior["stage"] == "sql-body", (sql, prior)
                    assert prior["windowProjection"] is True and prior["externalConditions"]
                    verified = direct(sql, extra, level="checked")
                    assert verified["status"] == "checked" and verified["windowProjection"] is True
                    continue
                if extra[0] == "--schema" and "do_analyze()" in query:
                    from check_catalog_maintenance_cli import body_request
                    body_request(prior)
                    verified = direct(sql, extra, level="checked")
                    assert verified["status"] == "checked" and verified["catalogMaintenance"] == prior["catalogMaintenance"]
                    continue
                if extra[0] == "--schema" and "bodyLookup" in prior:
                    assert prior["status"] == "invalid" and prior["diagnostic"]["code"] == "postgresql." + expected
                    assert prior["stage"] == "sql-invocation" and prior["externalConditions"]
                    assert prior["bodyLookup"]["registration"]["status"] == "valid"
                    assert prior["staticContract"]["kind"] == "sql-installation"
                    verified = direct(sql, extra, level="checked")
                    assert verified["status"] == "rejected" and verified["bodyLookup"] == prior["bodyLookup"]
                    continue
                assert prior["status"] == "unsupported", (sql, prior)
                assert prior["diagnostic"]["code"] in (
                    "routine_utility_execution", "maintenance.catalog", "window.declarations")
                if extra[0] == "--schema":
                    assert prior["staticContract"]["kind"] == "sql-installation", prior
            if "pg_temp.f(" in query:
                # The descriptor and frame expression are statically valid.
                # A negative offset or NULL fails only for that invocation.
                for arg, state, rows in (("0", "00000", ["{1}", "{2}", "{3}", "{4}", "{5}"]),
                                         ("-1", "22013", []), ("NULL", "22004", [])):
                    call = query.replace("f(1)", f"f({arg})")
                    code, actual, _ = run(pg, "BEGIN;" + sql.rstrip(";") + ";" + call + ";ROLLBACK")
                    assert (code, actual) == (state, rows), (sql, call, code, actual)
        assert receipts[0] == receipts[1]


def body_result(sql, code):
    from check_initial_creation_cli import direct, typed
    from tempfile import TemporaryDirectory
    from pathlib import Path
    for tier in ("contract", "checked"):
        doc = direct(sql, level=tier)
        success, failure = ("valid", "invalid") if tier == "contract" else ("checked", "rejected")
        assert doc["status"] == (success if code == "00000" else failure), (sql, code, doc)
        assert doc.get("externalConditions") and doc["stage"] == "sql-body", (sql, doc)
        if code != "00000":
            assert doc["diagnostic"]["code"] == "postgresql." + code, (sql, code, doc)
        if tier == "contract":
            assert typed(sql)["static"] == doc, (sql, doc)
    with TemporaryDirectory() as dirname:
        explicit = Path(dirname) / "empty.json"
        explicit.write_text('{"tables":[]}')
        prior = direct(sql, ["--schema", str(explicit)])
        if "CURRENT_USER" in sql.upper() and "SEARCH_PATH" in sql.upper():
            assert prior["status"] == "valid" and prior["stage"] == "sql-body" and prior["externalConditions"]
            assert prior["settingPlan"][0]["action"] == dict(kind="identifier", name="s")
            assert "sessionCommands" not in prior and "changedSettings" not in prior
        elif "ANALYZE " in sql.upper():
            from check_catalog_maintenance_cli import catalog_request
            catalog_request(prior, ("valid", None))
            assert prior["stage"] == "sql-body" and prior["staticContract"]["rule"] == "analyze"
            assert prior["catalogMaintenance"]["heap"]["oid"] == 1259
            assert typed(sql, ["--schema", str(explicit)])["static"] == prior
        elif code == "42P13":
            # Untyped NULL projects as text even outside the initial catalog.
            assert prior["status"] == "invalid" and prior["stage"] == "sql-body", (sql, prior)
            assert prior["diagnostic"]["code"] == "postgresql.42P13", prior
            assert (prior["projectedType"], prior["destinationType"]) == ("text", "integer"), prior
            assert typed(sql, ["--schema", str(explicit)])["static"] == prior
        elif "bodyLookup" in prior:
            assert prior["stage"] == "sql-invocation" and prior["externalConditions"]
            assert prior["bodyLookup"]["registration"]["status"] == "valid"
            assert prior["status"] == "invalid" and prior["diagnostic"]["code"] == "postgresql." + code
        elif "snapshotObligation" in prior or "sessionCommands" in prior:
            args = ["--schema", str(explicit)]
            script = typed(sql, args)["static"]
            rich = Path(dirname) / "variables.json"
            rich.write_text('{"tables":[],"rawModeVariables":["v"]}')
            before = direct(sql, ["--schema", str(rich)])
            assert before["status"] == "unsupported" and before["evidence"] == "none", (sql, before)
            if "sessionCommands" in prior:
                assert before["diagnostic"]["code"] == "routine_utility_execution"
                assert code == "42704" and prior["failedStatement"] == 2
                assert prior["sessionCommands"] == [dict(command="SHOW", rows=[["4MB"]])]
                assert script["status"] == "valid" and script["stage"] == "sql-creation"
                assert script["registration"] == "stock-sql-validator"
                invocation = script.pop("bodyAssurance")
                assert prior == dict(invocation, creationAssurance=script)
            else:
                assert prior["snapshotObligation"] == before["diagnostic"]
                assert prior == script
            for tier, ok, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
                result = direct(sql, args, level=tier)
                assert result["stage"] == "sql-body" and result["externalConditions"]
                assert result["status"] == (ok if code == "00000" else bad)
                if code != "00000":
                    assert result["diagnostic"]["code"] == "postgresql." + code
        else:
            assert prior["status"] == "unsupported", (sql, prior)


def controls(pg):
    from check_create_schema_cli import canonical
    # Definition and invocation have different obligations. A successful
    # leading SHOW cannot authorize the next SHOW. A Boolean context value
    # is independent of a change to search_path.
    cases = [
        ("CREATE FUNCTION f() RETURNS bool LANGUAGE SQL AS $$SET search_path=s; SELECT current_user IS NOT NULL$$",
         "SELECT f()", "00000"),
        ("CREATE PROCEDURE p() LANGUAGE SQL AS $$SHOW work_mem; SHOW no_such.extension_setting$$",
         "CALL p()", "42704"),
        ("CREATE FUNCTION f() RETURNS void LANGUAGE SQL AS $$GRANT absent_role TO sqlean_test$$",
         "SELECT f()", "42704"),
        ("CREATE FUNCTION f() RETURNS void LANGUAGE SQL AS $$ANALYZE pg_class$$",
         "SELECT f()", "00000"),
    ]
    for source, call, expected in cases:
        for sql in (source, canonical(source)):
            body_result(sql, expected)
            pre = "BEGIN;" + sql.rstrip(";") + ";"
            assert run(pg, pre + "ROLLBACK")[0] == "00000"
            assert run(pg, pre + call + ";ROLLBACK")[0] == expected
    # Check the validator alone. In particular, never invoke the recursive
    # self-call or use the relation OID as a sequence at execution.
    for source, expected in [
        ('CREATE FUNCTION f() RETURNS int LANGUAGE sql RETURN NULL', "42P13"),
        ('CREATE FUNCTION caller(n int) RETURNS int LANGUAGE SQL RETURN earlier.dest(n)', "3F000"),
        ('CREATE PROCEDURE caller(n int) LANGUAGE SQL BEGIN ATOMIC CALL proc(n); END', "42883"),
        ("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT f()'", "00000"),
        ("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS $$SELECT int4('1')$$", "00000"),
        ("CREATE FUNCTION f() RETURNS int LANGUAGE sql RETURN nextval('pg_class')", "00000"),
        ("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT 1' SET role=sqlean_test", "00000"),
        ("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT 1' SET default_text_search_config=english", "00000"),
    ]:
        for sql in (source, canonical(source)):
            actual = run(pg, "BEGIN;" + sql.rstrip(";") + ";ROLLBACK")[0]
            assert actual == expected, (sql, actual, expected)
            body_result(sql, actual)
            declaration, _, setting = source.partition(" SET ")
            if declaration.endswith(" AS 'SELECT 1'") and setting in {"role=sqlean_test", "default_text_search_config=english"}:
                # These two literal bodies are safe to invoke. An explicit
                # closed inventory also checks their installed configuration.
                from check_routine_settings_cli import catalog, installed, snapshot
                from check_assurance_cli import EXE
                from pathlib import Path
                from tempfile import TemporaryDirectory
                state = catalog(pg)
                state["closedRoutines"] = ["f"]
                with TemporaryDirectory() as dirname:
                    evidence = Path(dirname) / "registration.json"
                    snapshot(evidence, state)
                    installed(EXE, evidence, sql, [setting], "1", None)
                assert run(pg, "BEGIN;" + sql.rstrip(";") + ";SELECT f();ROLLBACK")[:2] == ("00000", ["1"])
    # Changing the stored setting before invocation defeats the absent-name premise.
    source = next(sql for sql in sources().values() if "proc_with_utility_stmt" in sql)
    for sql in (source, canonical(source)):
        query = ("BEGIN; SET pg_stat_statements.track = 'all'; SET pg_stat_statements.track_utility = 'on';"
                 + sql.rstrip(";") + "; CALL proc_with_utility_stmt(); ROLLBACK")
        assert run(pg, query)[0] == "00000"


def main():
    import argparse
    from pathlib import Path
    from tempfile import TemporaryDirectory
    from check_postgresql_cli import connection
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as tmp:
        stock(pg)
        compare(pg, Path(tmp) / "catalog.json")
        controls(pg)
    print("Seven SQL definitions on both spellings registered. Invocation matched three result probes and four 42704 diagnostics.")


if __name__ == "__main__":
    main()
