"""Pinned stock extension scripts and backend-local module observations, PostgreSQL 16.15."""
from collections import Counter
from contextlib import contextmanager
from hashlib import sha256
import json
from pathlib import Path
import re

from check_initial_definitions_cli import fingerprint, sha
from check_postgresql_grammar_cli import require

PACKAGES = set("""
    adminpack amcheck bloom btree_gin btree_gist citext cube dblink dict_int dict_xsyn earthdistance file_fdw
    fuzzystrmatch hstore hstore_plpython3u intarray isn lo ltree pageinspect pg_buffercache pg_freespacemap
    pg_stat_statements pg_surgery pg_trgm pg_visibility pg_walinspect pgcrypto pgstattuple plpython3u postgres_fdw
    seg tablefunc tsm_system_rows unaccent uuid-ossp xml2
""".split())
MODULES = {"auto_explain", "passwordcheck", "plpgsql"}
PRELOAD_ONLY = {"sepgsql"}
ABSENT = {"test_oat_hooks", "test_rls_hooks"}
MODULE_NAMES = {"intarray": "_int", "xml2": "pgxml", "plpython3u": "plpython3",
                "hstore_plpython3u": "hstore_plpython3"}
INPUTS = "1473162820de659e9982a86dca1a3ec7862f934025eee92b1d6ccd390913624f"


def check_installation(conn):
    """Hash every eligible control file, script, binary and external dictionary before dispatch."""
    require(conn.autocommit and conn.info.server_version == 160015 and conn.info.host.startswith("/"),
            "expected private PostgreSQL 16.15 socket")
    dirs = dict(conn.execute("SELECT name, setting FROM pg_config WHERE name IN ('SHAREDIR', 'PKGLIBDIR')").fetchall())
    lib = Path(dirs["PKGLIBDIR"])
    share = Path(dirs["SHAREDIR"])
    data = Path(conn.execute("SHOW data_directory").fetchone()[0])
    require(data.parent == Path(conn.info.host).parent and data.name == "data"
            and data.parent.name.startswith("sqlean-pg-"), "expected disposable test cluster")
    libs = MODULES | PRELOAD_ONLY | {MODULE_NAMES.get(n, n) for n in PACKAGES}
    require(all(not (lib / n).exists() for n in libs | ABSENT)
            and all(not (p / (n + suffix)).exists() for n in ABSENT for p in (lib, data) for suffix in ("", ".so")),
            "unexpected loader candidate")
    files = [lib / (n + ".so") for n in libs] + [share / "tsearch_data/unaccent.rules"]
    files.extend(p for p in (share / "extension").iterdir()
                 if p.name.split("--")[0].removesuffix(".control") in PACKAGES)
    require(all(p.is_file() and not p.is_symlink() for p in files), "expected stock installation files")
    pins = {p.name: sha256(p.read_bytes()).hexdigest() for p in files}
    require(len(files) == len(pins) == 219 and sha(json.dumps(pins, sort_keys=True)) == INPUTS,
            "changed stock module, control, update script or dictionary")


@contextmanager
def fresh(conn):
    """LOAD and library initializers can outlive ROLLBACK. Never share a backend across probes."""
    import psycopg
    require(conn.info.host.startswith("/") and Path(conn.info.host).parent.name.startswith("sqlean-pg-"),
            "expected disposable local socket")
    with psycopg.connect(host=conn.info.host, port=conn.info.port, user="sqlean_test", dbname="postgres",
                         autocommit=True) as db:
        check_installation(db)
        require(db.execute("""
            SELECT current_user='sqlean_test' AND current_database()='postgres' AND
                current_setting('is_superuser')='on' AND current_setting('dynamic_library_path')='$libdir' AND
                current_setting('session_preload_libraries')='' AND current_setting('local_preload_libraries')='' AND
                current_setting('shared_preload_libraries')='' AND current_setting('server_encoding')='UTF8' AND
                current_schema()='public' AND current_setting('search_path')='"$user", public' AND
                current_setting('auto_explain.log_min_duration', true) IS NULL AND
                current_setting('plpgsql.variable_conflict', true) IS NULL AND
                (SELECT array_agg(extname::text) FROM pg_extension)=ARRAY['plpgsql']
        """).fetchone() == (True,), "unexpected startup state")
        yield db


def installed(db):
    rows = db.execute("""
        SELECT e.extname, pg_get_userbyid(e.extowner), ns.nspname, e.extversion, e.extrelocatable,
               ARRAY(SELECT p.extname FROM pg_depend d JOIN pg_extension p ON p.oid=d.refobjid
                     WHERE d.classid='pg_extension'::regclass AND d.objid=e.oid
                       AND d.refclassid='pg_extension'::regclass AND d.deptype='n' ORDER BY p.extname),
               obj_description(e.oid, 'pg_extension'), e.extconfig, e.extcondition,
               ARRAY(SELECT i.type || ' ' || i.identity
                     FROM pg_depend d, LATERAL pg_identify_object(d.classid, d.objid, d.objsubid) i
                     WHERE d.refclassid='pg_extension'::regclass AND d.refobjid=e.oid AND d.deptype='e'
                     ORDER BY 1)
        FROM pg_extension e JOIN pg_namespace ns ON ns.oid=e.extnamespace
        WHERE e.extname<>'plpgsql' ORDER BY e.oid
        """).fetchall()
    effects, members = [], {}
    for name, owner, ns, version, relocatable, requires, comment, config, condition, objects in rows:
        require(config is None and condition is None and objects, "expected unconfigured stock extension")
        effects.append(dict(name=name, owner=owner, schema=ns, version=version, relocatable=relocatable,
                            requires=requires, comment=comment, config=[]))
        members[name] = (len(objects), sha(json.dumps(objects)))
    return {"extension": {"installed": effects}}, members


COUNTS = {"CreateExtensionStmt": 39, "LoadStmt": 6}
REVIEWED = "3f88e21a22312db80cd4a3c4c8f1475a5b5ed52555dcf97d9251f548cc7325d0"
OBSERVATIONS = "b66c116f874aba9f980fceb28b93f3cfa6a17e304f3889e4a2a0a5d4d9c95cf7"
CONTROLS = "acefa6f1280874a909cf0145e671ff20b36f3f094bae67d5991493050194d12e"


def module_name(text):
    match = re.fullmatch(r"LOAD '(?:\$libdir/)?([a-z0-9_]+)(?:\.so)?';?", text)
    return match[1] if match and match[1] in MODULES | PRELOAD_ONLY | ABSENT else None


def applies(node, text):
    if node == "LoadStmt":
        return module_name(text) is not None
    if node != "CreateExtensionStmt":
        return False
    match = re.fullmatch(r'CREATE EXTENSION (?:IF NOT EXISTS )?("?)([a-z0-9_-]+)\1(?: WITH)?'
                         r"""(?: (?:VERSION '[0-9.-]*'|SCHEMA ("?)(?:public|pg_catalog|absent_ns)\3|CASCADE))*;?""",
                         text, re.I)
    return bool(match and match[2] in PACKAGES | {"plpgsql"})


def authorize(pairs):
    require(Counter(n for n, _, _ in pairs) == COUNTS and fingerprint(pairs) == REVIEWED and
            all(applies(n, c) for n, _, c in pairs), "changed stock package command or rendering")


def observe(db, node, text):
    if node == "CreateExtensionStmt":
        return installed(db)
    name = module_name(text)
    require(name in MODULES, "expected reviewed loadable module")
    settings = db.execute("""SELECT current_setting('auto_explain.log_min_duration', true),
                                   current_setting('plpgsql.variable_conflict', true)""").fetchone()
    require(settings == ("-1" if name == "auto_explain" else None, "error" if name == "plpgsql" else None),
            "unexpected backend module settings")
    return {"library": {"identity": name + ".so"}}, settings


def probe(conn, node, text, effect, expected):
    require(applies(node, text), "unreviewed stock package")
    import psycopg
    item = {"sqlstate": expected, "installation": INPUTS}
    with fresh(conn) as db:
        try:
            with db.transaction(force_rollback=True):
                tag = db.execute(text, prepare=False).statusmessage
                require(expected == "00000" and tag == ("LOAD" if node == "LoadStmt" else "CREATE EXTENSION"),
                        ("unexpected stock package success", text, expected))
                actual, evidence = observe(db, node, text)
                require(effect == actual, (text, effect, actual))
                item.update(tag=tag, effect=actual, evidence=evidence)
        except psycopg.Error as e:
            require(expected == e.sqlstate, (text, expected, e.sqlstate, e.diag.message_primary))
            if module_name(text) in PRELOAD_ONLY:
                require(e.sqlstate == "55000" and e.diag.message_primary ==
                        "sepgsql must be loaded via shared_preload_libraries", "unexpected preload failure")
        require(db.execute("SELECT extname FROM pg_extension").fetchall() == [("plpgsql",)],
                "unexpected extension after rollback")
    return {"initialAdministration": item}


def validate(item, node, ok):
    expected = {"sqlstate", "installation"}
    if ok:
        expected.update({"tag", "effect", "evidence"})
    require(set(item) == expected and item.get("installation") == INPUTS and
            (not ok or (item["tag"] == ("LOAD" if node == "LoadStmt" else "CREATE EXTENSION")
                        and set(item["effect"]) == {"library" if node == "LoadStmt" else "extension"})),
            "wrong stock package observation")


def validate_observations(items):
    require(Counter(x[2] for x in items) == COUNTS and sha(json.dumps(items, sort_keys=True)) == OBSERVATIONS,
            "changed stock package observations")


def controls(conn):
    check_installation(conn)
    versions = conn.execute("""SELECT name::text, version FROM pg_available_extension_versions
        WHERE name=ANY(%s) ORDER BY 1,2""", (sorted(PACKAGES),)).fetchall()
    require(len(versions) == 93 and all(n in PACKAGES and re.fullmatch(r"[0-9]+\.[0-9]+", v) for n, v in versions),
            "unexpected stock package versions")
    cases = [
        ("CREATE EXTENSION IF NOT EXISTS plpgsql", "00000"),
        ("CREATE EXTENSION plpgsql", "42710"),
        ("CREATE EXTENSION cube SCHEMA public", "00000"),
        ("CREATE EXTENSION adminpack SCHEMA public", "0A000"),
        ("CREATE EXTENSION adminpack SCHEMA pg_catalog", "00000"),
        ("CREATE EXTENSION adminpack CASCADE SCHEMA public", "00000"),
        ("CREATE EXTENSION pgcrypto SCHEMA absent_ns", "3F000"),
        ("CREATE EXTENSION pg_trgm VERSION '9.9'", "22023"),
        ("CREATE EXTENSION hstore_plpython3u", "42704"),
        ("CREATE EXTENSION earthdistance CASCADE", "00000"),
        ("CREATE EXTENSION pageinspect VERSION '1.8' VERSION '1.8'", "42601"),
        ("CREATE EXTENSION cube CASCADE CASCADE", "42601"),
        ("CREATE EXTENSION cube VERSION ''", "22023"),
        ("CREATE EXTENSION cube VERSION '--1'", "22023"),
        ("LOAD '$libdir/auto_explain.so'", "00000"),
        ("LOAD '$libdir/plpgsql'", "00000"),
        ("LOAD 'passwordcheck.so'", "00000"),
        ("LOAD '$libdir/test_rls_hooks'", "58P01"),
        ("LOAD 'sepgsql.so'", "55000"),
    ]
    cases.extend((f"""CREATE EXTENSION IF NOT EXISTS "{n}" VERSION '{v}' CASCADE""", "00000")
                 for n, v in versions)
    return [("LoadStmt" if q.startswith("LOAD") else "CreateExtensionStmt", q, code) for q, code in cases]
