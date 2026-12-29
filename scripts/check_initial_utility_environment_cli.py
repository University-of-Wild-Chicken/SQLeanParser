#!/usr/bin/env python3
"""PG16.15 fresh utility contracts, with isolated and non-executing controls.

Only reviewed pairs in LOCAL or PACKAGE execute, each under rollback.
The transfer controls use client streams instead of server destinations.
LOAD, CREATE TABLESPACE and the original COPY statements never execute.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import initial_packages as stock
from audit_application_contracts import observe
from check_assurance_cli import EXE
from check_initial_definitions_cli import fingerprint, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance
from check_postgresql_bootstrap_cli import sha
from check_postgresql_raw_actions_cli import digest


LOCAL = [
    ("CREATE COLLATION x (lc_collate='POSIX',lc_ctype='C',version='test')", '00000'),
    ("CREATE COLLATION x (provider=icu,locale='en',deterministic=false)", '00000'),
    ('CREATE COLLATION x FROM pg_catalog."en-x-icu"', '00000'),
    ('ALTER COLLATION postgres.cv.plain REFRESH VERSION', '3F000'),
    ('ALTER COLLATION pg_catalog."default" REFRESH VERSION', 'XX000'),
    ("ALTER TYPE postgres.app.phase ADD VALUE 'qualified'", '3F000'),
    ("CLUSTER (VERBOSE 'yes') work.a", '42601'),
    ("CREATE COLLATION c_local (provider=icu, locale='unknown-host-locale')", '00000'),
    ('ALTER TABLE ALL IN TABLESPACE extra_space OWNED BY absent_owner SET TABLESPACE pg_default', '42704'),
    ('ALTER TABLE ALL IN TABLESPACE pg_default SET TABLESPACE pg_default', '00000'),
    ('CREATE TYPE t AS (a pg_class)', '00000'),
    ('CREATE SEQUENCE s OWNED BY pg_type.oid', '55000'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=unverified_file)', 'F0000'),
    ('CREATE DOMAIN pg_catalog.box AS text', '42710'),
    ('CREATE DOMAIN pg_catalog.nosuch AS int', '00000'),
    ('EXPLAIN CREATE TABLE sample AS SELECT FROM pg_class', '00000'),
    ('CREATE VIEW app.dep_op AS SELECT 1 OPERATOR(app.===) 2 AS flag', '3F000'),
    ("CREATE USER fresh VALID UNTIL 'localtime'", '22007'),
    ('ALTER ROLE CURRENT_USER SET auto_explain.bogus = 3', '00000'),
    ("ALTER ROLE CURRENT_USER SET auto_explain.bogus = 'granted'", '00000'),
    ('CREATE SEQUENCE seq CACHE 2 CACHE 3', '42601'),
    ('CREATE SEQUENCE fresh START WITH 5 START 6', '42601'),
    ('DROP VIEW pg_temp.subquery_operator_view', '3F000'),
    ('WITH RECURSIVE t AS (DELETE FROM t) SELECT 1', '42P19'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=custom)', 'F0000'),
    ('CREATE TYPE another AS (r pg_catalog.pg_proc, t pg_type)', '00000'),
    ('CREATE SEQUENCE another INCREMENT 3 INCREMENT 7', '42601'),
    ('CREATE SEQUENCE another OWNED BY pg_proc.proname', '55000'),
    ('CREATE DOMAIN pg_catalog.second_code AS bigint', '00000'),
    ("CREATE COLLATION another (locale='en', provider=icu)", '00000'),
    ('ALTER ROLE CURRENT_USER SET auto_explain.test = 7', '00000'),
    ('ALTER COLLATION postgres.pg_catalog."default" REFRESH VERSION', 'XX000'),
    ('WITH RECURSIVE q AS (DELETE FROM q) SELECT 12', '42P19'),
    ('CREATE VIEW public.v AS SELECT 4 OPERATOR(missing_namespace.+) 2 AS f', '3F000'),
]
PACKAGE = [
    ('ALTER EXTENSION plpgsql UPDATE', '00000'),
    ('CREATE EXTENSION pg_prewarm', '00000'),
    ('CREATE EXTENSION cube SCHEMA pg_catalog', '00000'),
    ("CREATE EXTENSION pg_prewarm VERSION '1.1'", '00000'),
]
ABSENT = [
    ("LOAD 'other_module'", '58P01'),
    ("LOAD '$libdir/unreviewed'", '58P01'),
    ("LOAD '/unverified/plpgsql.so'", '58P01'),
    ("CREATE TABLESPACE extra_space LOCATION '/unverified'", '58P01'),
    ("CREATE TABLESPACE pg_control LOCATION '/unverified''quote'", '42602'),
    ("CREATE TABLESPACE t1 LOCATION '/something_else/missing'", '58P01'),
    ("CREATE TABLESPACE t1 LOCATION '/no/../different'", '58P01'),
    ("CREATE TABLESPACE t1 LOCATION '/no/test' WITH (seq_page_cost=1)", '58P01'),
    ("LOAD '$libdir/plugins/subdir/example'", '58P01'),
    ("LOAD '$libdir/plugins/missing_sqlean'", '58P01'),
    ("LOAD 'missing_sqlean'", '58P01'),
    ("LOAD '$bad/missing'", '42602'),
    ("LOAD 'unregistered'", '58P01'),
    ("CREATE TABLESPACE fast LOCATION '/srv/sample'", '58P01'),
    ("CREATE TABLESPACE spelling LOCATION '/tmp/a''b'", '42602'),
    ("LOAD '$other/noload'", '42602'),
    ("LOAD 'missing_sqlean.so'", '58P01'),
    ("CREATE TABLESPACE tmp_space LOCATION '/no/more/../../different'", '58P01'),
]
STREAM = [
    ("COPY items FROM PROGRAM 'true'", '42P01', 'COPY items FROM STDIN'),
    ("COPY (SELECT FOR UPDATE) TO PROGRAM 'unknown'", '00000', 'COPY (SELECT FOR UPDATE) TO STDOUT'),
    ("COPY (SELECT FOR UPDATE) TO '/not_a_destination'", '00000', 'COPY (SELECT FOR UPDATE) TO STDOUT'),
    ('COPY (SELECT ORDER BY DEFAULT) TO STDIN (bad_option)', '42601', 'COPY (SELECT ORDER BY DEFAULT) TO STDIN (bad_option)'),
    ("COPY (SELECT) TO '/no/absolute/path'", '00000', 'COPY (SELECT) TO STDOUT'),
    ("COPY (SELECT) TO PROGRAM 'unknown'", '00000', 'COPY (SELECT) TO STDOUT'),
    ("COPY (SELECT 1 / 0) TO 'relative'", '22012', 'COPY (SELECT 1 / 0) TO STDOUT'),
    ("COPY (SELECT) TO 'relative' (not_an_option)", '42601', 'COPY (SELECT) TO STDOUT (not_an_option)'),
    ("COPY t FROM PROGRAM 'STDIN'", '42P01', 'COPY t FROM STDIN'),
    ("COPY driver_t TO PROGRAM 'true'", '42P01', 'COPY driver_t TO STDOUT'),
]
MISSING = ["/no", "/unverified", "/something_else", "/different", "/srv/sample"]
MODULES = ["other_module", "unreviewed", "missing_sqlean", "unregistered"]
PAIRS = "f6db132b1701fa49eee974b656d7be0c1c57c3800dde652b2c15fab36c0292b4"


def files(conn):
    dirs = dict(conn.execute("SELECT name, setting FROM pg_config WHERE name IN ('SHAREDIR', 'PKGLIBDIR')").fetchall())
    lib = Path(dirs["PKGLIBDIR"])
    ext = Path(dirs["SHAREDIR"]) / "extension"
    extra = [lib / "pg_prewarm.so", *ext.glob("pg_prewarm*"), *ext.glob("plpgsql*")]
    require(all(p.is_file() and not p.is_symlink() for p in extra), "module or control file unavailable")
    digest = hashlib.sha256(b"".join(p.name.encode() + b"\0" + hashlib.sha256(p.read_bytes()).digest()
                                     for p in sorted(extra))).hexdigest()
    require(digest == "4d73ea7b7f8d232812b59cc1d64c318be61945d46aa32b4baa8331b936fce3e7",
            "changed prewarm or plpgsql")
    data = Path(conn.execute("SHOW data_directory").fetchone()[0])
    stops = Path(dirs["SHAREDIR"]) / "tsearch_data"
    require(not any(os.path.lexists(stops / (f + ".stop")) for f in ("unverified_file", "custom")),
            "stop-list inventory changed")
    for path in MISSING:
        require(not os.path.lexists(path), ("missing path assumption", path))
    require(not os.path.lexists(lib / "plugins"), "unexpected plugins")
    for name in MODULES:
        for directory in (data, lib):
            require(not any(os.path.lexists(directory / (name + suffix)) for suffix in ("", ".so")),
                    ("shadowed library", name))


def project(conn, result):
    admin = result.get("initialAdministration", {})
    if "collation" in admin:
        coll = admin["collation"]
        row = conn.execute("""
            SELECT collname,collprovider,collisdeterministic,collcollate,collctype,colliculocale,
                   collicurules,collversion,CASE WHEN collencoding>=0 THEN pg_encoding_to_char(collencoding) END
            FROM pg_collation WHERE collnamespace='public'::regnamespace
        """).fetchone()
        keys = ("provider", "deterministic", "collate", "ctype", "icu", "rules", "version", "encoding")
        require(row == (coll["name"], *(coll["locale"][k] for k in keys)), (row, coll))
    elif "extension" in admin:
        observed, _ = stock.installed(conn)
        require(admin == observed, (admin, observed))
    elif "outputComposite" in result:
        slots = result["outputComposite"]["slots"]
        rows = conn.execute("""
            SELECT a.attname, t.typname, a.atttypmod FROM pg_attribute a JOIN pg_type t ON t.oid=a.atttypid
            JOIN pg_class c ON c.oid=a.attrelid WHERE c.relnamespace='public'::regnamespace AND c.relkind='c'
            AND a.attnum > 0 ORDER BY a.attnum
        """).fetchall()
        require(rows == [(s["name"], s["type"]["name"], s["type"]["modifier"]) for s in slots], (slots, rows))
    elif "outputDomainState" in result:
        domain, = result["outputDomainState"]["domains"]
        row = conn.execute("""
            SELECT b.typname, t.typnotnull FROM pg_type t JOIN pg_type b ON b.oid=t.typbasetype
            WHERE t.typnamespace='pg_catalog'::regnamespace AND t.typname=%s
        """, (domain["id"]["name"],)).fetchone()
        require(row == (domain["base"]["name"], domain["notNull"]), (domain, row))
    elif "outputCatalog" in result:
        settings = result["outputCatalog"]["roleCatalog"]["settings"]
        value, = settings["rows"][0]["values"]
        row, = conn.execute("SELECT setconfig FROM pg_db_role_setting").fetchall()
        require(row == ([value["name"] + "=" + value["value"]],), (settings, row))
    elif result.get("outputColumns"):
        col, = result["outputColumns"]
        require(col["name"] == "QUERY PLAN" and result["catalogUnchanged"], result)
    else:
        require(result["catalogUnchanged"], result)


def native(conn, group, text, code, result, sibling):
    import psycopg
    descriptor = observe(conn, text, {})
    if descriptor["status"] == "prepare_error":
        require(group == "LOCAL" and code == descriptor["sqlstate"] == "42P19", (text, descriptor))
        return
    require(descriptor["status"] == "described" and not descriptor["parameters"], (text, descriptor))
    if group == "ABSENT":
        return
    try:
        with conn.transaction(force_rollback=True):
            if group == "STREAM":
                # The fixed sibling is the only SQL passed to the COPY protocol.
                with conn.cursor().copy(sibling) as stream:
                    data = b"".join(stream)
                require(data == b"\n" and result["copyColumns"] == [] and result["catalogUnchanged"], text)
            else:
                require(group in ("LOCAL", "PACKAGE"), group)
                conn.execute(text)
                project(conn, result)
            actual = "00000"
    except psycopg.Error as exc:
        actual = exc.sqlstate
    require(actual == code, (text, code, actual))


def review(binary):
    pairs = []
    for group, controls in [("LOCAL", LOCAL), ("PACKAGE", PACKAGE), ("ABSENT", ABSENT), ("STREAM", STREAM)]:
        for sql, code, *peer in controls:
            _, rendered = typed(binary, sql)
            pairs.append((group, sql, rendered, code, peer[0] if peer else None))
    require(fingerprint([(kind, q, r) for kind, q, r, _, _ in pairs]) == PAIRS, "changed utility spelling")
    return pairs


def compact_projection(group, sql, code, fresh, supplied):
    """Cross-check specialized empty-table decisions against the fresh projection.

    Each group has its own evidence. The table list alone does not imply
    that the extension, roles or filesystem match the stated conditions.
    """
    if group == "ABSENT" or code in ("42704", "55000"):
        field = {"42704": "maintenanceLookup", "55000": "systemProtection"}.get(code, "clusterLookup")
        require(supplied["status"] == "invalid" and supplied["diagnostic"]["code"] == "postgresql." + code
                and supplied[field]["sqlstate"] == code, (sql, supplied))
    elif sql.startswith("CREATE COLLATION "):
        expected = fresh["initialAdministration"]["collation"]
        require(supplied["collationBinding"]["inserted"] ==
                dict(expected, schema="public", owner="sqlean_test"), (sql, supplied))
    elif sql.startswith("CREATE TYPE "):
        require(supplied["typeTransition"]["composite"] == fresh["outputComposite"], (sql, supplied))
    elif sql.startswith("CREATE EXTENSION "):
        action = supplied["packageAction"]
        require(not action["before"] and action["controlAvailable"] and
                action["after"] == fresh["initialAdministration"]["extension"]["installed"], (sql, supplied))
    elif sql.startswith("ALTER EXTENSION "):
        action = supplied["packageAction"]
        require(action["before"] == action["after"] and len(action["before"]) == 1 and
                action["paths"] == [["plpgsql", ["1.0"]]] and supplied["catalogUnchanged"] and
                fresh["catalogUnchanged"], (sql, supplied))
    elif sql.startswith(("CREATE TEXT SEARCH DICTIONARY ", "CREATE USER ")):
        failure = supplied["utilityState"]
        expected = "missing-stop-list" if code == "F0000" else "invalid-expiration"
        require(failure["kind"] == expected and failure["sqlstate"] == code and
                failure["priorDiagnostic"]["code"].endswith(".catalog"), (sql, supplied))
    elif sql.startswith(("ALTER COLLATION ", "CREATE DOMAIN ", "ALTER TABLE ALL ")):
        resolved = supplied["utilityNamespace"]
        expected = {"ALTER COLLATION": "collation", "CREATE DOMAIN": "domain", "ALTER TABLE": "tablespace"}
        require(resolved["kind"] == expected[" ".join(sql.split()[:2])] and
                resolved["sqlstate"] == (None if code == "00000" else code), (sql, supplied))
        if resolved["kind"] == "tablespace":
            require(supplied["catalogUnchanged"] and resolved["moved"] == 0, supplied)
        elif code == "00000":
            require(resolved["after"] == fresh["outputDomainState"], supplied)
    elif sql.startswith("EXPLAIN "):
        require(supplied["utilityDestination"]["action"] == "explain-create-table" and
                supplied["outputColumns"] == fresh["outputColumns"] and supplied["catalogUnchanged"],
                (sql, supplied))
    elif sql.startswith(("CREATE VIEW ", "DROP VIEW ")):
        require(supplied["utilityDestination"]["action"] == sql.split()[0].lower() + "-view" and
                supplied["utilityDestination"]["sqlstate"] == code and "staticContract" not in supplied,
                (sql, supplied))
    elif sql.startswith("ALTER ROLE CURRENT_USER SET "):
        value, = fresh["outputCatalog"]["roleCatalog"]["settings"]["rows"][0]["values"]
        expected = dict(database=None, role="sqlean_test", values=[[value["name"], value["value"]]])
        require(supplied["roleTransition"]["edits"]["defaults"] == [expected], (sql, supplied))
    else:
        raise AssertionError(("unreviewed utility case", sql))
    require(supplied["status"] == fresh["status"] and supplied["externalConditions"] and
            (code == "00000" or supplied["diagnostic"]["code"] == "postgresql." + code),
            (sql, supplied))
    if not sql.startswith(("CREATE VIEW ", "DROP VIEW ")):
        require(supplied["staticContract"]["kind"], (sql, supplied))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    records = []
    pairs = review(args.binary)
    with connection(args) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
        stock.check_installation(conn)
        files(conn)
        explicit = Path(tmp) / "empty.json"
        explicit.write_text('{"tables":[]}')
        for group, sql, rendered, code, sibling in pairs:
            first, _ = typed(args.binary, sql)
            compact, _ = typed(args.binary, sql, explicit)
            for text in (sql, rendered):
                result, canonical = typed(args.binary, text)
                require(first == result and rendered == canonical, text)
                for tier in ("contract", "checked"):
                    r = assurance(args.binary, text, tier)
                    yes, no = ("valid", "invalid") if tier == "contract" else ("checked", "rejected")
                    require(r["status"] == (yes if code == "00000" else no) and r["externalConditions"], (text, r))
                    if code != "00000":
                        require(r["diagnostic"]["code"] == "postgresql." + code, (text, code, r))
                    if tier == "contract":
                        require(result == r, text)
                supplied, stable = typed(args.binary, text, explicit)
                require(supplied == compact and stable == rendered and supplied["status"] in ("valid", "invalid"),
                        ("compact", text, supplied))
                checked = assurance(args.binary, text, "checked", explicit)
                require(checked["status"] == ("checked" if supplied["status"] == "valid" else "rejected")
                        and checked.get("diagnostic") == supplied.get("diagnostic") and
                        checked.get("staticContract") == supplied.get("staticContract"), (text, checked))
                if sql == "ALTER TYPE postgres.app.phase ADD VALUE 'qualified'":
                    from check_enum_actions_cli import inspect
                    inspect(supplied, dict(database="postgres", schema="app", name="phase",
                                           edit=dict(add=dict(label="qualified", ifNotExists=False,
                                                              placement=None))))
                    require(code == "3F000", (text, code))
                elif sql.startswith(("CREATE SEQUENCE ", "CLUSTER ")) and code == "42601":
                    require(supplied["status"] == "invalid" and
                            supplied["profile"] == "sqlean-pg16-utility-options-v0.1" and
                            supplied["diagnostic"]["code"] == "postgresql.42601", (text, supplied))
                elif code == "42P19":
                    # A recursive CTE name cannot supply the physical
                    # DELETE target. The fresh server reports recursion first.
                    target = sql.split()[2]
                    plan = supplied["staticContract"]
                    require(supplied["status"] == "invalid" and
                            supplied["diagnostic"]["code"] == "select.missing_with_target" and
                            plan["resolution"] == "closed-relations" and plan["binding"] == target and
                            plan["missingRelation"] == [target] and not plan["obligations"], (text, supplied))
                elif group == "STREAM" and code == "42P01":
                    # Lack of a target rules out the command even when the
                    # omitted program grant could fail first.
                    proof = supplied["staticContract"]
                    require(supplied["status"] == "invalid" and
                            supplied["diagnostic"]["code"] == "copy.missing_relation" and
                            supplied["refutation"] == "closed-copy-target" and
                            proof["resolution"] == "closed-tables" and proof["channel"] == "program" and
                            proof["missingRelation"] == [sql.split()[1]] and not proof["obligations"],
                            (text, supplied))
                elif group == "STREAM":
                    # The protocol sibling preserves the native query error.
                    # A relative destination can independently preclude the original transfer.
                    reason = {"42601": "options", "22012": "destination"}.get(code, "lookup")
                    require(supplied["staticContract"]["resolution"] == reason, (text, supplied))
                    if reason == "lookup":
                        transfer = supplied["utilityDestination"]
                        require(supplied["status"] == "valid" and transfer["descriptorOnly"] and
                                transfer["execution"] == "external" and supplied["catalogUnchanged"] and
                                supplied["copyColumns"] == result["copyColumns"] == [] and
                                supplied["copyOptions"] == result["copyOptions"], (text, supplied))
                    else:
                        require(supplied["status"] == "invalid" and
                                supplied["diagnostic"]["code"] == "copy.impossible", (text, supplied))
                else:
                    compact_projection(group, sql, code, result, supplied)
                with stock.fresh(conn) as db:
                    native(db, group, text, code, result, sibling)
            records.append(dict(sqlSha256=sha(sql), canonicalSha256=sha(rendered), group=group,
                                reference=code, fresh=first["status"], compact=compact["status"],
                                diagnostic=compact.get("diagnostic", {}).get("code"),
                                compactSha256=sha(json.dumps(compact, sort_keys=True))))
    if args.report_json:
        report = dict(serverVersion=160015, pairsSha256=PAIRS, binarySha256=digest(args.binary),
                      postgresSha256=digest(args.local_bin / "postgres"), records=records,
                      counts=Counter(r["compact"] for r in records))
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"{len(LOCAL)} local, {len(PACKAGE)} extension, {len(ABSENT)} offline and {len(STREAM)} transfer pairs")


if __name__ == "__main__":
    main()
