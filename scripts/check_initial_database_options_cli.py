#!/usr/bin/env python3
"""Check fresh PG16.15 database, tablespace and backend-local options.

Every spelling goes through native Parse and Describe. Two absolute path
examples use controlled absent-path substitutes for the first execution
error. Neither literal path is opened or probed. All other pairs run on a
private postmaster, with reviewed package checks before each new backend.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import resource
from tempfile import TemporaryDirectory
import time

import initial_packages as stock
from audit_application_contracts import observe as describe
from check_assurance_cli import EXE
from check_initial_administration_cli import PROFILE, database
from check_initial_database_transitions_cli import initial, local_cluster, observe as database_step
from check_initial_routine_options_cli import typed, assurance
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_system_config_cli import CATALOG


# Keep the earlier guards as positive or negative checks in their home
# scripts too. Match exact inputs, including the two IS_TEMPLATE spellings.
CASES = [
    ("CREATE EXTENSION pg_prewarm SCHEMA information_schema", "00000"),
    ("LOAD 'pgcrypto'", "00000"),
    ("LOAD '$libdir/pg_trgm'", "00000"),
    ("LOAD '/other/plpgsql.so'", "58P01"),
    ("ALTER SYSTEM SET max_stack_depth='3MB'", "00000"),
    ("CREATE DATABASE d_local TEMPLATE template0 ENCODING 'LATIN1'", "00000"),
    ("CREATE TABLESPACE extra_space LOCATION '/srv/other'", "58P01"),
    ("ALTER TABLESPACE pg_default SET (seq_page_cost=1.5)", "00000"),
    ("ALTER TABLE ALL IN TABLESPACE pg_default OWNED BY sqlean_test SET TABLESPACE pg_default", "00000"),
    ("ALTER TABLE ALL IN TABLESPACE pg_default SET TABLESPACE pg_global", "22023"),
    ("CREATE DATABASE fresh TEMPLATE template0 ENCODING 'LATIN1'", "00000"),
    ("CREATE DATABASE fresh TABLESPACE pg_default", "00000"),
    ("ALTER DATABASE postgres OWNER TO sqlean_test", "00000"),
    ("ALTER DATABASE template1 IS_TEMPLATE TRUE", "00000"),
    ("ALTER DATABASE postgres SET application_name TO demo", "00000"),
    ("ALTER DATABASE postgres REFRESH COLLATION VERSION", "00000"),
    ("CREATE STATISTICS pg_temp.control ON oid,typname FROM pg_catalog.pg_type", "42501"),
    ("ALTER TABLESPACE pg_global SET (random_page_cost=2)", "00000"),
    ("ALTER DATABASE template1 IS_TEMPLATE true", "00000"),
    # Vary the layout, option order, roles, argument names and hook thresholds.
    ("CREATE DATABASE d_test TABLESPACE pg_global", "22023"),
    ("CREATE DATABASE d_other ENCODING 'LATIN9' TEMPLATE template0", "00000"),
    ("CREATE DATABASE d_other ENCODING 'WIN1252' TEMPLATE template0", "00000"),
    ("CREATE DATABASE d_other TEMPLATE template0 ENCODING 'SJIS'", "42704"),
    ("CREATE DATABASE d_other ENCODING 'LATIN1'", "22023"),
    ("ALTER INDEX ALL IN TABLESPACE pg_global SET TABLESPACE pg_default", "22023"),
    ("ALTER TABLE ALL IN TABLESPACE pg_default OWNED BY no_such_user SET TABLESPACE pg_global", "42704"),
    ("ALTER MATERIALIZED VIEW ALL IN TABLESPACE pg_default OWNED BY sqlean_test SET TABLESPACE pg_default NOWAIT", "00000"),
    ("ALTER TABLESPACE pg_default SET (random_page_cost=0.1,seq_page_cost=3.00)", "00000"),
    ("ALTER DATABASE postgres SET application_name TO 'Hello world'", "00000"),
    ("CREATE STATISTICS v_test ON typname,oid FROM pg_type", "42501"),
    ("ALTER SYSTEM SET max_stack_depth='7MB'", "00000"),
    ("ALTER SYSTEM SET max_stack_depth='8MB'", "22023"),
    ("LOAD '$libdir/pgcrypto.so'", "00000"),
    ("LOAD 'pg_trgm.so'", "00000"),
]
EXPECTED = dict(CASES)
REVIEWED = "eae4e8396acb117f66f0deb789a8ea663682631ac3d98501b26dcdc448933880"
NATIVE = "7232e15899fe67568d9483de51a6f5a4ea4fcc6426775fe9b013dbe432a493ea"
CONTEXT = {"databaseDDL": "database.inventory", "extensionDDL": "extension.catalog",
           "loadLibrary": "load.session", "tablespaceDDL": "tablespace.catalog",
           "relationAlteration": "relation_alter.catalog", "systemConfig": "alter_system.catalog",
           "statistics": "statistics.catalog"}


def pairs(binary):
    rows = []
    for source, state in CASES:
        item = typed(binary, source)
        rendered = item["canonical"]
        again = typed(binary, rendered)
        kind, = item["ast"]
        require(kind in CONTEXT and again["ast"] == item["ast"] and again["canonical"] == rendered,
                ("unstable AST", source, rendered))
        rows.append((source, rendered, kind, state))
    return rows


def package(db, text):
    """stock.fresh has verified the pgcrypto and pg_trgm library SHA pins."""
    if text.startswith("LOAD "):
        match = re.fullmatch(r"LOAD '(?:\$libdir/)?(pgcrypto|pg_trgm)(?:\.so)?';?", text)
        require(match, ("unexpected module", text))
        name = match[1]
        query = "SELECT name,setting FROM pg_settings WHERE name LIKE 'pg_trgm.%' ORDER BY 1"
        require(db.execute(query).fetchall() == [], "unexpected GUC before LOAD")
        require(db.execute(text, prepare=False).statusmessage == "LOAD", text)
        settings = db.execute(query).fetchall()
        require(settings == ([] if name == "pgcrypto" else [
            ("pg_trgm.similarity_threshold", "0.3"),
            ("pg_trgm.strict_word_similarity_threshold", "0.5"),
            ("pg_trgm.word_similarity_threshold", "0.6")]), ("changed LOAD effect", settings))
        require(db.execute("SELECT extname FROM pg_extension").fetchall() == [("plpgsql",)], "library installed")
        return {"library": {"identity": name + ".so"}}
    # Reuse the extra pg_prewarm and plpgsql installation pin without
    # touching any host path in the SQL examples.
    dirs = dict(db.execute("SELECT name, setting FROM pg_config WHERE name IN ('SHAREDIR','PKGLIBDIR')").fetchall())
    ext = Path(dirs["SHAREDIR"]) / "extension"
    lib = Path(dirs["PKGLIBDIR"])
    require(not os.path.lexists(lib / "pg_prewarm"), "unexpected prewarm shadow module")
    extra = [lib / "pg_prewarm.so", *ext.glob("pg_prewarm*"), *ext.glob("plpgsql*")]
    require(all(p.is_file() and not p.is_symlink() for p in extra), "changed prewarm files")
    pin = digest(b"".join(p.name.encode() + b"\0" + bytes.fromhex(digest(p.read_bytes())) for p in sorted(extra)))
    require(pin == "4d73ea7b7f8d232812b59cc1d64c318be61945d46aa32b4baa8331b936fce3e7",
            "changed prewarm installer or module")
    require(db.execute(text, prepare=False).statusmessage == "CREATE EXTENSION", text)
    effect, members = stock.installed(db)
    require(members == {"pg_prewarm": (3, "8dcc3ccbc2ba72fc301df067af7f5183477af8821613f71dccccaed3bd55bacd")},
            ("changed extension members", members))
    return effect


def missing_path(conn, text):
    import psycopg
    loading = text.startswith("LOAD ")
    original = "/other/plpgsql.so" if loading else "/srv/other"
    with TemporaryDirectory(dir=Path(conn.info.host).parent) as temp:
        root = Path(temp)
        path = root / ("absent/plpgsql.so" if loading else "other")
        require(root.is_absolute() and (root.stat().st_mode & 0o777) == 0o700 and
                not os.path.lexists(path) and not os.path.lexists(root / "absent") and
                str(path).isascii() and "'" not in str(path) and len(str(path)) < 800 and
                text.count("'" + original + "'") == 1, "private absent path required")
        private = text.replace("'" + original + "'", psycopg.sql.Literal(str(path)).as_string(conn))
        require(original not in private, "unexpected path in surrogate")
        try:
            conn.execute(private, prepare=False)
        except psycopg.Error as exc:
            require(exc.sqlstate == "58P01" and str(path) in exc.diag.message_primary,
                    (text, exc.sqlstate, exc.diag.message_primary))
            return exc.sqlstate, exc.diag.source_function, None
        raise AssertionError("absent path resolved")


def stack_limit(conn, text):
    import psycopg
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    require(soft == 8 * 1024**2,
            ("expected 8 MiB soft stack before starting PostgreSQL", text, {"soft": soft, "hard": hard}))
    require(conn.execute(CATALOG).fetchone() == ([],), ("expected empty postgresql.auto.conf", text))
    try:
        conn.execute(text, prepare=False)
    except psycopg.Error as exc:
        require(conn.execute(CATALOG).fetchone() == ([],), "failed ALTER SYSTEM leaked a setting")
        return exc.sqlstate, exc.diag.source_function, None
    try:
        entries, = conn.execute(CATALOG).fetchone()
        return "00000", None, {"configuration": {"entries": entries}}
    finally:
        conn.execute("ALTER SYSTEM RESET max_stack_depth", prepare=False)
        require(conn.execute(CATALOG).fetchone() == ([],), "failed to restore disposable auto.conf")


def rollback(conn, text, kind):
    """Classify effects from catalog observations, independently of the CLI."""
    import psycopg
    try:
        with conn.transaction(force_rollback=True):
            if kind == "databaseDDL":
                name = text.split()[2].strip('"')
                sql = "SELECT datname,xmin,ctid FROM pg_database ORDER BY datname"
                before = conn.execute(sql).fetchall()
                conn.execute(text)
                same = conn.execute(sql).fetchall() == before
                require(same == ("IS_TEMPLATE" not in text), ("unexpected tuple change", text))
                return "00000", None, {"database": database(conn, name)}
            if kind == "tablespaceDDL":
                conn.execute(text)
                row, = conn.execute("SELECT spcname,spcoptions FROM pg_tablespace WHERE spcoptions IS NOT NULL")
                return "00000", None, {"tablespaceSettings": {
                    "name": row[0], "entries": [s.split("=", 1) for s in row[1]]}}
            if kind == "relationAlteration":
                sql = "SELECT oid,reltablespace,relfilenode FROM pg_class ORDER BY oid"
                before = conn.execute(sql).fetchall()
                conn.execute(text)
                require(before == conn.execute(sql).fetchall(), "relation moved")
                return "00000", None, {"maintenance": {"action": "move all (same tablespace)", "target": "pg_default"}}
            require(kind == "statistics", kind)
            conn.execute(text)
            raise AssertionError("created statistics on a system catalog")
    except psycopg.Error as exc:
        return exc.sqlstate, exc.diag.source_function, None


def wait_for_disconnect(conn, pid):
    """Wait for our private package backend to leave the activity view."""
    deadline = time.monotonic() + 2
    while conn.execute("SELECT 1 FROM pg_stat_activity WHERE pid=%s", (pid,)).fetchone() is not None:
        require(time.monotonic() < deadline, ("package backend still active", pid))
        time.sleep(0.005)


def observe(conn, text, kind):
    initial(conn)
    require(describe(conn, text, {}) == {"status": "described", "columns": [], "parameters": []},
            ("unexpected descriptor", text))
    if "/other/plpgsql.so" in text or "/srv/other" in text:
        return missing_path(conn, text)
    if kind in {"loadLibrary", "extensionDDL"}:
        with stock.fresh(conn) as db, db.transaction(force_rollback=True):
            pid = db.info.backend_pid
            effect = package(db, text)
        # Closing the client socket can precede server-side process cleanup.
        # The next statement still checks the complete inventory, including other backends.
        wait_for_disconnect(conn, pid)
        return "00000", None, effect
    if kind == "systemConfig":
        return stack_limit(conn, text)
    if kind == "databaseDDL" and (text.startswith("CREATE DATABASE ") or " SET " in text):
        return database_step(conn, text)
    return rollback(conn, text, kind)


def replay(bins, rows):
    require(len(rows) == len(EXPECTED) == 34 and digest(encoded(rows)) == REVIEWED,
            ("changed SQL pair or SQLSTATE", digest(encoded(rows))))
    results = []
    with local_cluster(bins) as conn:
        for source, canonical, kind, expected in rows:
            first, second = (observe(conn, text, kind) for text in (source, canonical))
            require(first == second and first[0] == expected, (source, first, second, expected))
            results.append(first)
        initial(conn)
    require(digest(encoded(results)) == NATIVE, ("changed PostgreSQL effects or first errors", digest(encoded(results))))
    return results


def compare(result, text, kind, observed, checked):
    code, _, effect = observed
    profile = "sqlean-pg16-initial-objects-v0.1" if kind == "statistics" else PROFILE
    ok = code == "00000"
    status = ("checked" if checked else "valid") if ok else ("rejected" if checked else "invalid")
    require(result.get("profile") == profile and result["status"] == status, (text, result, observed))
    conditions = " ".join(result.get("externalConditions", []))
    require(conditions, ("missing initial premises", text))
    for marker, clause in [("/srv/other", "/srv/other is absent"), ("/other/plpgsql.so", "/other is absent"),
                           ("max_stack_depth", "8 MiB"), ("template0", "pristine initdb template0"),
                           ("application_name", "future sessions"), ("REFRESH COLLATION", "collation versions are NULL")]:
        if marker in text:
            require(clause.lower() in conditions.lower(), (text, clause, result))
    if not ok:
        require(result["diagnostic"]["code"] == "postgresql." + code and "initialAdministration" not in result,
                (text, observed, result))
        return
    unchanged = kind == "relationAlteration" or " OWNER TO " in text or " REFRESH COLLATION VERSION" in text
    require(result["evidence"] == ("checker-acceptance" if checked else "declarative-derivation")
            and result.get("catalogUnchanged", False) is unchanged and result["outputColumns"] == []
            and encoded(result["initialAdministration"]) == encoded(effect), (text, effect, result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    rows = pairs(args.binary)
    results = replay(args.local_bin, rows)
    with TemporaryDirectory() as temp:
        empty = Path(temp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for (source, canonical, kind, _), observed in zip(rows, results, strict=True):
            for text in (source, canonical):
                compare(typed(args.binary, text)["static"], text, kind, observed, False)
                for tier in ("contract", "checked"):
                    result = assurance(args.binary, text, tier)
                    compare(result, text, kind, observed, tier == "checked")
                    explicit = assurance(args.binary, text, tier, empty)
                    from check_initial_standalone_ddl_cli import previous as before_ddl
                    explicit = before_ddl(explicit, result, text)
                    require("initialAdministration" not in explicit, ("implicit projection", text, explicit))
                    if kind == "extensionDDL":
                        require(explicit["status"] == ("valid" if tier == "contract" else "checked") and
                                explicit["packageAction"]["before"] == [] and
                                explicit["packageAction"]["after"] == observed[2]["extension"]["installed"],
                                (text, explicit, observed))
                    elif kind == "systemConfig" and observed[0] == "00000":
                        require(explicit["status"] == ("valid" if tier == "contract" else "checked") and
                                explicit["fileAction"]["write"] == dict(clearAll=False, remove=["max_stack_depth"],
                                    append=observed[2]["configuration"]["entries"]), (text, explicit, observed))
                    elif kind == "statistics":
                        from check_initial_standalone_objects_cli import restore as prior_object
                        old = prior_object(explicit, observed[0], checked=tier == "checked")
                        require(old["diagnostic"]["code"] == CONTEXT[kind], (text, old))
                    elif kind == "relationAlteration":
                        success = observed[0] == "00000"
                        proof = explicit["utilityNamespace" if success else "maintenanceLookup"]
                        require(explicit["externalConditions"] and proof["kind"] == "tablespace"
                                and proof["priorDiagnostic"]["code"] == CONTEXT[kind]
                                and explicit["staticContract"]["kind"] == "relation-alter-prerequisites"
                                and (proof["sqlstate"] or "00000") == observed[0], (text, explicit, observed))
                        if success:
                            require(explicit["status"] == ("valid" if tier == "contract" else "checked")
                                    and explicit["catalogUnchanged"] and proof["moved"] == 0
                                    and proof["source"] == proof["target"] == "pg_default"
                                    and proof["ownerCount"] == 1 and proof["nowait"] == ("NOWAIT" in text),
                                    (text, explicit, observed))
                        else:
                            require(explicit["status"] == ("invalid" if tier == "contract" else "rejected")
                                    and explicit["diagnostic"]["code"] == "postgresql." + observed[0],
                                    (text, explicit, observed))
                    else:
                        if "clusterLookup" in explicit:
                            from check_cluster_lookup_cli import restore
                            require(explicit["clusterLookup"]["effect"] == observed[2], (explicit, observed))
                            explicit = restore(explicit, observed[0])
                        require(explicit["status"] == "unsupported" and explicit["diagnostic"]["code"] == CONTEXT[kind],
                                ("initial facts leaked across supplied context", text, explicit))
    counts = dict(Counter(code for code, _, _ in results))
    require(hashes == [digest(p.read_bytes()) for p in inputs], "changed binary during replay")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "counts": counts, "pairs": rows, "observations": results,
                  "reviewedSha256": REVIEWED, "nativeSha256": NATIVE,
                  "parseDescribeOnlyWithAbsentPathSurrogate": [
                      source for source, _, _, state in rows if state == "58P01"]}
        args.report_json.write_bytes(encoded(report) + b"\n")
    print(f"Passed {len(rows)} PG16.15 pairs including two absent-path surrogates {counts}")


if __name__ == "__main__":
    main()
