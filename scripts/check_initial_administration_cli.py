#!/usr/bin/env python3
"""Compare the initial administration profile on a disposable local PostgreSQL 16.15 cluster."""
import argparse
from collections import Counter
from contextlib import nullcontext
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import initial_packages as stock
from check_assurance_cli import EXE, ROOT
from check_initial_definitions_cli import fingerprint, sha, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_system_config_cli import CATALOG

PROFILE = "sqlean-pg16-initial-administration-v0.1"
COUNTS = {"CreateExtensionStmt": 41, "AlterSystemStmt": 33, "DefineStmt": 52, "CreatedbStmt": 4, "AlterFunctionStmt": 25,
          "ReindexStmt": 21, "CreateRangeStmt": 21, "VacuumStmt": 20, "AlterExtensionStmt": 11,
          "AlterExtensionContentsStmt": 10, "DropdbStmt": 8, "AlterDatabaseStmt": 3, "ClusterStmt": 3,
          "AlterTypeStmt": 3, "AlterOwnerStmt": 2, "RenameStmt": 2, "AlterDatabaseSetStmt": 2,
          "AlterTableStmt": 2, "CompositeTypeStmt": 1}
REVIEWED = "9d1b8c07cf82ce6362e26c5c02ec34ac4543584e6e25d9de65273e6d1a90cfcd"
OBSERVATIONS = "5155053fd893f28396688eeb82a14d870b1680341773d17c0d2717d77d0a4d1d"
SPACE_COUNTS = {"CreateTableSpaceStmt": 7, "DropTableSpaceStmt": 5, "AlterTableSpaceOptionsStmt": 4,
                "AlterOwnerStmt": 1, "RenameStmt": 1, "AlterTableMoveAllStmt": 3}
SPACE_REVIEWED = "c20fd90031fccf8fa0f7315edb2841f2898f78af46116ad03a36b7b31c995475"
SPACE_OBSERVATIONS = "631ab175c49a77cbc638ddd4aff193761848d261c9d8b8bd090228632ea815cb"
TABLESPACES = ["pg_default", "pg_global"]
STANDALONE = {"VacuumStmt", "ClusterStmt", "ReindexStmt", "DropdbStmt", "AlterSystemStmt", "AlterDatabaseStmt",
              "CreatedbStmt", "CreateTableSpaceStmt", "DropTableSpaceStmt"}
EFFECTS = {"CreatedbStmt": "database", "AlterSystemStmt": "configuration", "DefineStmt": "typeCreation", "CreateRangeStmt": "typeCreation",
           "DropdbStmt": "absentDatabase", **{n: "maintenance" for n in ("VacuumStmt", "ClusterStmt", "ReindexStmt")}}


def applies(row):
    return row.get("emptyCatalogContract", {}).get("profile") == PROFILE


def is_space(node, text):
    return node in SPACE_COUNTS and (node not in {"RenameStmt", "AlterOwnerStmt"} or
                                     re.match(r"\s*ALTER\s+TABLESPACE\b", text, re.I) is not None)


# Already rejected at the historical baseline, so this pair is outside the
# progress replay. Check its corrected SQLSTATE independently in main().
PROTECTED = ("DropStmt", "DROP TABLE pg_description;", 'DROP TABLE "pg_description";')


def authorize(rows):
    pairs = [(r["nativeNodeOrState"], r["sql"], r["canonical"])
             for r in rows if r["native"] == "accepted" and applies(r)]
    require(pairs.count(PROTECTED) == 1, "protected table pair changed")
    pairs.remove(PROTECTED)
    basic = [p for p in pairs if not is_space(*p[:2]) and not stock.applies(*p[:2])]
    stock.authorize([p for p in pairs if stock.applies(*p[:2])])
    spaces = [p for p in pairs if is_space(*p[:2])]
    require(Counter(n for n, _, _ in basic) == COUNTS and fingerprint(basic) == REVIEWED,
            "changed administration command or rendering")
    require(Counter(n for n, _, _ in spaces) == SPACE_COUNTS and fingerprint(spaces) == SPACE_REVIEWED
            and all(is_space(n, c) for n, _, c in spaces), "changed tablespace command or rendering")
    return {text: node for node, s, c in pairs for text in (s, c)}


def check_tablespaces(conn):
    require(conn.autocommit and conn.info.server_version == 160015 and conn.info.transaction_status == 0,
            "expected idle PostgreSQL 16.15")
    names, stock = conn.execute("""
        SELECT array_agg(spcname::text ORDER BY spcname),
               bool_and(spcowner=10 AND spcoptions IS NULL AND spcacl IS NULL)
               AND current_user='sqlean_test' AND current_database()='postgres'
               AND current_setting('is_superuser')='on'
               AND current_setting('allow_in_place_tablespaces')='off'
               AND current_setting('allow_system_table_mods')='off'
        FROM pg_tablespace
        """).fetchone()
    require(stock and names == TABLESPACES, "changed tablespace catalog or session")
    return names


def early_space_error(node, text, code):
    # Both spellings are independently pinned. Also disallow any CREATE or
    # DROP which could reach the directory operations on this installation.
    if node == "CreateTableSpaceStmt":
        match = re.fullmatch(r"""\s*CREATE TABLESPACE "?([a-z_0-9]+)"? LOCATION '([a-z_/]*)'"""
                             r"(?:\s+WITH\s+\([^;()]+\))?;?\s*", text)
        require(match and ((code == "42P17" and not match[2].startswith("/")) or
                           (code == "42939" and match[1].startswith("pg_") and
                            match[2].startswith("/") and len(match[2]) < 900)), "unsafe tablespace location")
    else:
        require(code == "42704", "expected missing tablespace or owner")
        if node == "DropTableSpaceStmt":
            match = re.fullmatch(r'\s*DROP TABLESPACE "?([a-z_0-9]+)"?;?\s*', text)
            require(match and match[1] not in TABLESPACES, "expected absent tablespace")


def check_initial(conn):
    check_tablespaces(conn)
    require(conn.autocommit and conn.info.server_version == 160015 and conn.execute("""
        SELECT current_database()='postgres' AND current_user='sqlean_test'
          AND current_setting('server_encoding')='UTF8' AND current_setting('shared_preload_libraries')=''
          AND (SELECT array_agg(datname::text ORDER BY datname) FROM pg_database)
              = ARRAY['postgres','template0','template1']
          AND (SELECT array_agg(extname::text) FROM pg_extension) = ARRAY['plpgsql']
          AND NOT EXISTS (SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)
        """).fetchone() == (True,) and conn.execute(CATALOG).fetchone() == ([],), "wrong initial cluster")
    src = (ROOT / "SQLean/InitialCatalog/Administration.lean").read_text()
    for name, query in (
        ("packages", "SELECT name FROM pg_available_extensions"),
        ("heaps", "SELECT relname FROM pg_class WHERE relnamespace='pg_catalog'::regnamespace AND relkind='r'"),
        ("indexes", "SELECT relname FROM pg_class WHERE relnamespace='pg_catalog'::regnamespace AND relkind='i'"),
    ):
        values = src.split(f"def {name} : List Name :=", 1)[1].split("\n\n", 1)[0]
        require(sorted(re.findall(r'"([^"]+)"', values)) == sorted(v for v, in conn.execute(query)), name)


def created_type(conn, node):
    if node == "DefineStmt":
        row, = conn.execute("""SELECT typname,typinput::oid,typoutput::oid FROM pg_type
            WHERE typnamespace='public'::regnamespace AND typtype='p' AND NOT typisdefined""")
        return {"shell": dict(zip(("name", "input", "output"), row, strict=True))}
    row, = conn.execute("""
        SELECT t.typname,a.typname,m.typname,b.typname,r.rngsubtype,r.rngsubopc,c.collname,r.rngsubdiff::oid,
               ARRAY(SELECT prosrc FROM pg_proc WHERE pronamespace=t.typnamespace ORDER BY oid)
        FROM pg_range r JOIN pg_type t ON t.oid=r.rngtypid AND t.typtype='r'
        JOIN pg_type m ON m.oid=r.rngmultitypid AND m.typtype='m' AND m.typnamespace=t.typnamespace
        JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid
        JOIN pg_type b ON b.oid=m.typarray AND b.typelem=m.oid
        LEFT JOIN pg_collation c ON c.oid=r.rngcollation
        JOIN pg_cast ca ON ca.castsource=t.oid AND ca.casttarget=m.oid AND ca.castcontext='e'
        JOIN pg_proc p ON p.oid=ca.castfunc AND p.prosrc='multirange_constructor1'
        WHERE t.typnamespace='public'::regnamespace AND r.rngcanonical=0
        """)
    return {"range": dict(zip(("name", "arrayName", "multi", "multiArray", "subtype", "opclass",
                              "collation", "difference", "constructors"), row, strict=True))}


def effect_kind(node, text):
    if node == "DefineStmt" and re.match(r"CREATE\s+COLLATION\b", text.strip(), re.I):
        return "collation"
    return EFFECTS.get(node)


def database(conn, n):
    row, = conn.execute("""
        SELECT datname,pg_get_userbyid(datdba),datistemplate,datallowconn,datconnlimit,
               pg_encoding_to_char(encoding),spcname,datlocprovider,datcollate,datctype,
               daticulocale,daticurules,datcollversion,pg_database_collation_actual_version(d.oid)
        FROM pg_database d JOIN pg_tablespace s ON s.oid=d.dattablespace WHERE datname=%s
        """, (n,))
    layout = dict(zip(("encoding", "tablespace", "provider", "collate", "ctype", "icuLocale", "icuRules",
                       "collationVersion", "actualVersion"), row[5:], strict=True))
    return dict(zip(("name", "owner", "template", "allowConnections", "limit"), row[:5], strict=True), layout=layout)


def reviewed_effect(node, text):
    """The authorized pairs contain only simple names and unvalued maintenance flags."""
    words = text.strip().removesuffix(";").lower().replace('"', '').replace('(', ' ').replace(')', ' ').split()
    if node == "DropdbStmt":
        require(words[:4] == ["drop", "database", "if", "exists"] and len(words) >= 5 and
                words[5:] in ([], ["force"], ["with", "force"]), text)
        return {"absentDatabase": {"name": words[4]}}
    if words[0] == "cluster":
        require(len(words) == 1 or (len(words) == 4 and words[2] == "using"), text)
        action, target = "cluster", words[1] if len(words) > 1 else ""
    else:
        action, target = " ".join(words[:-1]), words[-1]
        if action == "reindex concurrently schema":
            action = "reindex schema concurrently"
        require(action in {"analyze", "vacuum", "vacuum analyze", "vacuum full", "reindex schema concurrently",
                           "reindex index", "reindex table"}, text)
    return {"maintenance": {"action": action, "target": target.split(".")[-1]}}


def observe(conn, node, text, effect, tag):
    key = effect_kind(node, text)
    if key in ("absentDatabase", "maintenance"):
        require(effect == reviewed_effect(node, text), ("wrong target or action", text, effect))
    if key == "configuration":
        value = {"entries": conn.execute(CATALOG).fetchone()[0]}
    elif key == "database":
        value = database(conn, effect[key]["name"])
    elif key == "collation":
        row, = conn.execute("""
            SELECT collname,collprovider,collisdeterministic,
                   CASE WHEN collencoding >= 0 THEN pg_encoding_to_char(collencoding) END,
                   collcollate,collctype,colliculocale,collicurules,collversion FROM pg_collation
            WHERE collnamespace='public'::regnamespace""")
        locale = dict(zip(("provider", "deterministic", "encoding", "collate", "ctype", "icu", "rules", "version"),
                          row[1:], strict=True))
        value = {"name": row[0], "locale": locale}
    elif key == "typeCreation":
        value = {"created": created_type(conn, node)}
    elif key == "absentDatabase":
        n = effect[key]["name"]
        require(n in text and not conn.execute("SELECT FROM pg_database WHERE datname=%s", (n,)).fetchall(),
                ("database still present", n))
        value = {"name": n}
    else:
        action, target = effect[key]["action"], effect[key]["target"]
        require(action.split()[0].upper() == tag and (target or action == "cluster"), (action, target, tag))
        if action == "reindex schema concurrently":
            require(target == "pg_catalog" and target in text, text)
        elif target:
            kind, = conn.execute("""SELECT relkind FROM pg_class WHERE relname=%s AND
                relnamespace IN ('pg_catalog'::regnamespace, 'pg_toast'::regnamespace)""", (target,)).fetchone()
            require(target in text and kind == ("i" if action == "reindex index" else
                    "t" if target.startswith("pg_toast_") else "r"), (text, action, target, kind))
        value = {"action": action, "target": target}
    require(effect == {key: value}, (text, effect, value))
    return effect


def probe(conn, approved, text, result, expected):
    import psycopg
    node = approved.get(text)
    space = is_space(node, text)
    package = stock.applies(node, text)
    require((node in COUNTS or space or package) and conn.autocommit and conn.info.server_version == 160015 and
            ";" not in re.sub(r"'[^']*'", "", text.strip().removesuffix(";")), "unreviewed administration command")
    effect = result.get("initialAdministration")
    require(result["profile"] == PROFILE and
            (result["status"] == "valid" and effect if expected == "00000" else
             result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + expected
             and effect is None), (text, expected, result))
    if package:
        return stock.probe(conn, node, text, effect, expected)
    if space:
        early_space_error(node, text, expected)
        check_tablespaces(conn)
    created = None
    if node == "CreatedbStmt":
        name = effect["database"]["name"]
        require(name in text and not conn.execute("SELECT FROM pg_database WHERE datname=%s", (name,)).fetchall(),
                "clone destination must be absent")
    setting = node == "AlterSystemStmt"
    if setting:
        require(conn.execute(CATALOG).fetchone() == ([],), "configuration not initially empty")
    try:
        with nullcontext() if node in STANDALONE else conn.transaction(force_rollback=True):
            tag = conn.execute(text).statusmessage
            if node == "CreatedbStmt":
                created = name
            require(expected == "00000", ("unexpected success", text, expected))
            item = {"sqlstate": expected, "tag": tag, "effect": observe(conn, node, text, effect, tag)}
    except psycopg.Error as e:
        require(e.sqlstate == expected, (text, expected, e.sqlstate, e.diag.message_primary))
        if setting:
            require(conn.execute(CATALOG).fetchone() == ([],), "failed ALTER SYSTEM changed the file")
        item = {"sqlstate": expected}
    finally:
        if created is not None:
            conn.execute(psycopg.sql.SQL("DROP DATABASE {}").format(psycopg.sql.Identifier(created)))
        if setting:
            # Only the reviewed ALTER SYSTEM commands in the isolated local cluster touch this file.
            conn.execute("ALTER SYSTEM RESET ALL")
            require(conn.execute(CATALOG).fetchone() == ([],), "configuration reset failed")
    if space:
        item["tablespaces"] = check_tablespaces(conn)
    return {"initialAdministration": item}


def validate(receipt, row):
    item = receipt.get("initialAdministration", {})
    model = row["emptyCatalogContract"]
    node = row["nativeNodeOrState"]
    ok = model["status"] == "valid"
    code = "00000" if ok else model["code"].removeprefix("postgresql.")
    if stock.applies(node, row["sql"]):
        require(applies(row) and stock.applies(node, row["canonical"]) and receipt["node"] == node and
                model["status"] == receipt["status"] and
                code == receipt["sourceSqlstate"] == receipt["canonicalSqlstate"] == item.get("sqlstate"),
                "wrong stock package decision")
        stock.validate(item, node, ok)
        return
    space = is_space(node, row["sql"])
    if space:
        early_space_error(node, row["sql"], code)
        early_space_error(node, row["canonical"], code)
        require(item.get("tablespaces") == TABLESPACES, "missing tablespace inventory")
    keys = {"sqlstate", "tablespaces"} if space else {"sqlstate"}
    require(applies(row) and (node in COUNTS or space) and receipt["node"] == node and model["status"] == receipt["status"]
            and code == receipt["sourceSqlstate"] == receipt["canonicalSqlstate"] == item.get("sqlstate")
            and (set(item) == {"sqlstate", "tag", "effect"} and item["tag"] and
                 set(item["effect"]) == {effect_kind(node, row["sql"])} if ok else set(item) == keys),
            ("wrong administration observation", item))


def validate_observations(rows):
    items = sorted((r["sqlSha256"], r["canonicalSha256"], r["node"], r["initialAdministration"])
                   for r in rows if "initialAdministration" in r)
    basic = [x for x in items if "tablespaces" not in x[3] and "installation" not in x[3]]
    stock.validate_observations([x for x in items if "installation" in x[3]])
    spaces = [x for x in items if "tablespaces" in x[3]]
    require(Counter(x[2] for x in basic) == COUNTS and sha(json.dumps(basic, sort_keys=True)) == OBSERVATIONS,
            "changed administration observations")
    require(Counter(x[2] for x in spaces) == SPACE_COUNTS and sha(json.dumps(spaces, sort_keys=True)) == SPACE_OBSERVATIONS,
            "changed tablespace observations")
    return len(items)


# Controls are independent of vendored input names. Bind the renderings
# before running any standalone command on the disposable test server.
CASES = [
    ("DefineStmt", "CREATE TYPE control_shell", "00000"),
    ("DefineStmt", "CREATE TYPE control_shell (INPUT = a, OUTPUT = b)", "42710"),
    ("AlterTypeStmt", "ALTER TYPE control_shell SET (ANALYZE = a)", "42704"),
    ("CreateRangeStmt", "CREATE TYPE amount_range AS RANGE (subtype=numeric)", "00000"),
    ("CreateRangeStmt", "CREATE TYPE amounts AS RANGE (subtype=int4[], multirange_type_name=m_amounts)", "00000"),
    ("CreateRangeStmt", "CREATE TYPE times AS RANGE (subtype=date)", "00000"),
    ("CreateRangeStmt", "CREATE TYPE r AS RANGE (subtype=float8, subtype_diff=float8mi)", "00000"),
    ("CreateRangeStmt", "CREATE TYPE r AS RANGE (subtype=int, subtype_diff=float8mi)", "42883"),
    ("CreateRangeStmt", "CREATE TYPE r AS RANGE (subtype=int, collation=\"C\")", "42809"),
    ("CreateRangeStmt", "CREATE TYPE r AS RANGE (subtype=unknown_amount)", "42704"),
    ("CreateRangeStmt", "CREATE TYPE r AS RANGE (subtype=int, multirange_type_name=r)", "23505"),
    ("CreateRangeStmt", "CREATE TYPE r AS RANGE (subtype=int, multirange_type_name=_r)", "23505"),
    ("CreateRangeStmt", "CREATE TYPE _r AS RANGE (subtype=int, multirange_type_name=r)", "23505"),
    ("CreateRangeStmt", "CREATE TYPE r AS RANGE (subtype=int, subtype_diff=float4mi, multirange_type_name=r)", "42883"),
    ("CompositeTypeStmt", "CREATE TYPE c AS (a text, a text COLLATE absent_locale)", "42701"),
    ("DefineStmt", "CREATE COLLATION c_local (locale = 'en_US.utf8')", "00000"),
    ("DefineStmt", "CREATE COLLATION c_fixed (deterministic=false, locale='', provider=icu)", "00000"),
    ("DefineStmt", "CREATE COLLATION c_invalid (locale='@colNumeric=lower', provider=icu)", "XX000"),
    ("CreatedbStmt", "CREATE DATABASE d_local TEMPLATE template0 CONNECTION LIMIT 2", "00000"),
    ("DropdbStmt", "DROP DATABASE IF EXISTS d_local", "00000"),
    ("RenameStmt", "ALTER DATABASE d_local RENAME TO d_new", "3D000"),
    ("AlterFunctionStmt", "ALTER FUNCTION no_routine(int) IMMUTABLE", "42883"),
    ("CreateExtensionStmt", "CREATE EXTENSION absent_control", "0A000"),
    ("CreateExtensionStmt", "CREATE EXTENSION cube SCHEMA absent_namespace", "3F000"),
    ("AlterExtensionStmt", "ALTER EXTENSION cube UPDATE", "42704"),
    ("AlterSystemStmt", "ALTER SYSTEM SET work_mem = 128", "00000"),
    ("AlterSystemStmt", "ALTER SYSTEM SET work_mem = 63", "22023"),
    ("AlterSystemStmt", "ALTER SYSTEM SET autovacuum = 'on'", "00000"),
    ("AlterSystemStmt", "ALTER SYSTEM RESET block_size", "55P02"),
    ("VacuumStmt", "VACUUM FULL pg_catalog.pg_constraint", "00000"),
    ("ReindexStmt", "REINDEX TABLE pg_catalog.pg_am", "00000"),
    ("ReindexStmt", "REINDEX INDEX CONCURRENTLY pg_type_oid_index", "0A000"),
]
CONTROLS = "f77fa9a1c3b770e03d3b7a2ce0b9950a09930e91aaad316e8a1d79c9d2773f9f"
SPACE_CASES = [
    ("CreateTableSpaceStmt", "CREATE TABLESPACE extra_space LOCATION '' WITH (unknown_param = true)", "42P17"),
    ("CreateTableSpaceStmt", "CREATE TABLESPACE pg_control LOCATION 'relative'", "42P17"),
    ("CreateTableSpaceStmt", "CREATE TABLESPACE pg_control LOCATION '/reserved'", "42939"),
    ("DropTableSpaceStmt", "DROP TABLESPACE extra_space", "42704"),
    ("AlterTableSpaceOptionsStmt", "ALTER TABLESPACE extra_space RESET (seq_page_cost = 5)", "42704"),
    ("AlterTableSpaceOptionsStmt", "ALTER TABLESPACE extra_space SET (unknown_param = true)", "42704"),
    ("AlterOwnerStmt", "ALTER TABLESPACE extra_space OWNER TO absent_owner", "42704"),
    ("RenameStmt", "ALTER TABLESPACE extra_space RENAME TO pg_reserved", "42704"),
    *(("AlterTableMoveAllStmt", f"ALTER {kind} ALL IN TABLESPACE extra_space SET TABLESPACE pg_default NOWAIT",
       "42704") for kind in ("TABLE", "INDEX", "MATERIALIZED VIEW")),
]
SPACE_DEFECTS = {
    "CREATE TABLESPACE extra_space LOCATION '' WITH (unknown_param = true)": "tablespace.option_shape",
    "CREATE TABLESPACE pg_control LOCATION 'relative'": "tablespace.relative_location",
    "ALTER TABLESPACE extra_space RESET (seq_page_cost = 5)": "tablespace.option_shape",
    "ALTER TABLESPACE extra_space SET (unknown_param = true)": "tablespace.option_shape",
}
SPACE_CONTROLS = "a5baf002f9173173759ae437bf492789da5769fe572a1522848848ac5c0dfa26"
# The original package, collation, role and path controls now have
# individual decisions in check_initial_utility_environment_cli.py.
OUTSIDE = [
    "CREATE EXTENSION pg_prewarm SCHEMA information_schema",
    "LOAD 'pgcrypto'", "LOAD '$libdir/pg_trgm'", "LOAD '/other/plpgsql.so'",
    "CREATE TYPE r AS RANGE (subtype=time)", "CREATE TYPE r AS RANGE (subtype=time,canonical=f)",
    "CREATE COLLATION c_local (provider=icu, locale='unprobed')",
    "ALTER SYSTEM SET max_stack_depth='3MB'", "CREATE DATABASE d_local TEMPLATE template0 ENCODING 'LATIN1'",
    "CREATE TABLESPACE extra_space LOCATION '/srv/other'",
    "ALTER TABLESPACE pg_default SET (seq_page_cost=1.5)",
    "ALTER TABLE ALL IN TABLESPACE pg_default OWNED BY sqlean_test SET TABLESPACE pg_default",
    "ALTER TABLE ALL IN TABLESPACE pg_default SET TABLESPACE pg_global",
]


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    pairs = [(n, q, typed(args.binary, q)[1]) for n, q, _ in CASES]
    require(fingerprint(pairs) == CONTROLS, "changed administration controls")
    spaces = [(n, q, typed(args.binary, q)[1]) for n, q, _ in SPACE_CASES]
    require(fingerprint(spaces) == SPACE_CONTROLS, "changed tablespace controls")
    pairs.extend(spaces)
    with connection(args) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
        check_initial(conn)
        require(conn.execute("SHOW allow_system_table_mods").fetchone() == ("off",),
                "system catalogs must be protected")
        for sql in PROTECTED[1:]:
            result, rendering = typed(args.binary, sql)
            require(rendering == PROTECTED[2] and result["profile"] == PROFILE and
                    result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql.42501", sql)
            try:
                with conn.transaction(force_rollback=True):
                    conn.execute(sql)
                    raise AssertionError("unexpected success dropping a catalog")
            except psycopg.Error as error:
                require(error.sqlstate == "42501", (sql, error.sqlstate))
        controls = stock.controls(conn)
        stock_pairs = [(n, q, typed(args.binary, q)[1]) for n, q, _ in controls]
        require(fingerprint(stock_pairs) == stock.CONTROLS and all(stock.applies(n, s) and stock.applies(n, c)
                for n, s, c in stock_pairs), "changed stock package controls")
        pairs.extend(stock_pairs)
        approved = {text: n for n, s, c in pairs for text in (s, c)}
        schema = Path(tmp) / "open.json"
        schema.write_text('{"tables":[]}')
        state = Path(tmp) / "tablespace.json"
        state.write_text('{"entries":[],"locations":[],"maxIoConcurrency":1000,"externalObjectClear":[]}')
        explicit = subprocess.run([args.binary, "--assurance", "contract", "--tablespace-state", state],
                                  input="DROP TABLESPACE extra_space", capture_output=True, text=True, timeout=30)
        require(explicit.returncode == 3 and json.loads(explicit.stdout)["profile"] == "sqlean-pg16-tablespace-ddl-v0.1",
                "explicit tablespace context was replaced by initial state")
        from check_initial_objects_cli import record_binding, check_bindings
        bindings = {}
        for (_, q, c), (_, _, expected) in zip(pairs, CASES + SPACE_CASES + controls, strict=True):
            results = []
            for text in (q, c):
                model, rendered = typed(args.binary, text)
                explicit = typed(args.binary, text, schema)[0]
                require(rendered == c, text)
                if q in SPACE_DEFECTS:
                    require(explicit["status"] == "invalid" and explicit["diagnostic"]["code"] == SPACE_DEFECTS[q]
                            and explicit["refutation"] == "tablespace-declaration"
                            and explicit["staticContract"]["kind"] == "tablespace-prerequisites"
                            and "outputCatalog" not in explicit, (text, explicit))
                elif q.startswith("CREATE EXTENSION ") and expected == "42601":
                    require(explicit["status"] == "invalid" and
                            explicit["diagnostic"]["code"] == "extension.option_conflict" and
                            explicit["refutation"] == "extension-declaration" and
                            explicit["staticContract"]["resolution"] == "declaration-refutation", (text, explicit))
                elif (q.startswith("CREATE EXTENSION ") and "plpgsql" not in q) or q.startswith("ALTER SYSTEM "):
                    require("initialAdministration" not in explicit and explicit["status"] == model["status"] and
                            explicit["profile"] != PROFILE and explicit["externalConditions"], (text, explicit))
                    if q.startswith("CREATE EXTENSION "):
                        plan = explicit["packageAction"]
                        require(plan["before"] == [] and plan["after"] ==
                                model.get("initialAdministration", {}).get("extension", {}).get("installed", []),
                                (text, plan, model))
                    else:
                        write = explicit["fileAction"]["write"]
                        effect = model.get("initialAdministration", {}).get("configuration")
                        require((write is None and effect is None) or
                                (write and effect and write["append"] == effect["entries"]), (text, explicit))
                    if expected != "00000":
                        require(explicit["diagnostic"]["code"] == "postgresql." + expected, (text, explicit))
                elif "clusterLookup" in explicit:
                    from check_cluster_lookup_cli import restore
                    require(restore(explicit, expected)["status"] == "unsupported" and
                            explicit["clusterLookup"]["effect"] == model.get("initialAdministration"), text)
                elif " ALL IN TABLESPACE extra_space " in q:
                    from check_maintenance_lookup_cli import inspect
                    inspect(explicit, dict(kind="tablespace", state=expected))
                    require(explicit["status"] == "invalid" and explicit["externalConditions"] and
                            explicit["diagnostic"]["code"] == "postgresql." + expected, text)
                elif "routineAttributes" in explicit:
                    from check_routine_attributes_cli import inspect, observe
                    doc = json.loads(subprocess.run([args.binary, "--postgres-typed"], input=text, text=True,
                                                    capture_output=True, check=True).stdout)["statements"][0]
                    inspect(explicit, observe(conn, doc["ast"], text))
                elif q.startswith(("VACUUM ", "REINDEX ")):
                    require(explicit["status"] == model["status"] and explicit["externalConditions"] and
                            "initialAdministration" not in explicit and
                            (explicit["catalogMaintenance"]["sqlstate"] or "00000") == expected, (text, explicit))
                    if expected != "00000":
                        require(explicit["diagnostic"]["code"] == "postgresql." + expected, (text, explicit))
                elif q.startswith("CREATE TYPE ") and (" AS RANGE " in q or " AS (" in q):
                    from check_type_transitions_cli import stock_report
                    stored = model["initialAdministration"]["typeCreation"]["created"] if expected == "00000" else None
                    stock_report(explicit, expected, stored)
                elif q.startswith(("CREATE TYPE control_shell", "ALTER TYPE control_shell")):
                    from check_standalone_definitions_cli import inspect
                    effect = None
                    if expected == "00000":
                        shell = model["initialAdministration"]["typeCreation"]["created"]["shell"]
                        effect = dict(shell=dict(shell, schema="public", owner="sqlean_test", defined=False, kind="p"))
                    inspect(explicit, dict(state=expected, effect=effect))
                elif q.startswith("CREATE COLLATION "):
                    record_binding(bindings, q, explicit, expected)
                elif q == "CREATE EXTENSION IF NOT EXISTS plpgsql":
                    prior, plan = explicit["priorDiagnostic"], explicit["staticContract"]
                    assumptions = explicit["externalConditions"]
                    require(expected == "00000" and prior["code"] == "extension.catalog" and
                            plan["kind"] == "extension-prerequisites" and plan["guarded"] and
                            plan["name"] == "plpgsql" and plan["status"] == "unsupported" and
                            assumptions and set(assumptions) <= set(model["externalConditions"]) and
                            explicit == dict(model, priorDiagnostic=prior, staticContract=plan,
                                             externalConditions=assumptions,
                                             contextSession=dict(rule="installed-extension", sqlstate=None)),
                            (text, explicit))
                elif q.startswith(("ALTER EXTENSION ", "CREATE EXTENSION ")) and expected in ("42704", "42710"):
                    prior = explicit["priorDiagnostic"]
                    plan = explicit["staticContract"]
                    operation = "update" if q.startswith("ALTER ") else "create"
                    require(prior["code"] == "extension.catalog" and plan["kind"] == "extension-prerequisites"
                            and plan["name"] == q.split()[2] and plan["operation"] == operation
                            and plan["status"] == "unsupported" and plan["conditions"] and plan["obligations"]
                            and explicit == dict(model, priorDiagnostic=prior, staticContract=plan,
                                                 standaloneDDL=dict(rule="administration", sqlstate=expected)),
                            (text, explicit))
                else:
                    require(explicit["status"] == "unsupported", (text, explicit))
                if model.get("initialAdministration") == {"extension": {"installed": []}}:
                    require(model.get("catalogUnchanged") is True, "expected existing extension no-op")
                results.append(probe(conn, approved, text, model, expected))
            require(results[0] == results[1], q)
        check_bindings(bindings, 3, "5301970b624d5c77d9efb72cef7460aae9c4b6a21585e05f40ffb15a1c9b5585")
        check_initial(conn)
    from check_initial_type_inputs_cli import EXPECTED, check_control
    from check_initial_database_options_cli import EXPECTED as option_states
    for q in OUTSIDE:
        if q in option_states:
            check_control(args.binary, q, option_states[q])
            continue
        if q in EXPECTED:
            check_control(args.binary, q, EXPECTED[q])
            continue
        require(typed(args.binary, q)[0]["status"] == "unsupported", q)
    print(f"{len(pairs)} paired administration checks and {len(OUTSIDE)} boundary checks passed")


if __name__ == "__main__":
    main()
