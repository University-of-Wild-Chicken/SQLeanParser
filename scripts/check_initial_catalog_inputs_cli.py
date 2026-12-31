#!/usr/bin/env python3
"""Check stock declaration inputs and bounded CTAS against PostgreSQL 16.15.

Each command starts with an empty public namespace in our own disposable
cluster. The only top-level commands are the two protected-tablespace DROP
failures. Other changes are rolled back, including EXPLAIN ANALYZE. The
aclitem cases use Parse/Describe only, matching the Lean profile's scope.
"""
import argparse
from collections import Counter
from contextlib import nullcontext
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_definitions_cli import DOMAIN_ROWS, projection
from check_initial_administration_cli import created_type
from check_initial_database_transitions_cli import local_cluster
from check_initial_definitions_cli import typed
from check_initial_transfer_cli import EMPTY, FIELDS, RELATION, literal_attributes
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


CASES = [
    ('CREATE OR REPLACE LANGUAGE my_lang HANDLER plpgsql_call_handler NO VALIDATOR', '00000'),
    ('CREATE LANGUAGE reject HANDLER version', '42809'),
    ('CREATE LANGUAGE other HANDLER plpgsql_call_handler VALIDATOR alt_validator', '42883'),
    ("CREATE CONVERSION conv FOR 'LATIN1' TO 'UT_F-8' FROM iso8859_1_to_utf8", '00000'),
    ("CREATE CONVERSION conv FOR 'utf8' TO 'latin1' FROM utf8_to_iso8859_1", '00000'),
    ("CREATE CONVERSION bad FOR 'SQL_ASCII' TO 'utf8' FROM missing", '42P17'),
    ('ALTER TABLESPACE pg_default RESET (seq_page_cost)', '00000'),
    ('DROP TABLESPACE IF EXISTS pg_global', '42501'),
    ('CREATE STATISTICS pg_temp.control ON oid,relname FROM pg_catalog.pg_class', '42501'),
    ('CREATE DOMAIN d AS integer DEFAULT 1.25e3', '00000'),
    ('CREATE DOMAIN d AS integer CHECK (absent_column AT TIME ZONE value)', '42703'),
    ('CREATE DOMAIN d AS integer DEFAULT (1.5 > (0.9 COLLATE absent_schema.no_such))', '42804'),
    ('CREATE DOMAIN "d" AS INTEGER DEFAULT (1.5 > (0.9 COLLATE "absent_schema"."no_such"));', '42804'),
    ('CREATE DOMAIN d AS text DEFAULT (\'abc\' COLLATE "C")', '00000'),
    ('CREATE DOMAIN "d" AS TEXT DEFAULT (\'abc\' COLLATE "C");', '00000'),
    ('CREATE DOMAIN d AS text DEFAULT (\'abc\' COLLATE "C") COLLATE "POSIX"', '00000'),
    ('CREATE DOMAIN "d" AS TEXT DEFAULT (\'abc\' COLLATE "C") COLLATE "POSIX";', '00000'),
    ('CREATE TRUSTED LANGUAGE l HANDLER plpgsql_call_handler', '00000'),
    ("CREATE CONVERSION x FOR 'UTF8' TO 'LATIN1' FROM utf8_to_iso8859_1", '00000'),
    ("CREATE TABLE outside_ct AS SELECT 'unknown_value'::information_schema.yes_or_no", '23514'),
    ("CREATE TABLE outside_ct AS SELECT format('%I=r/%I', USER, CURRENT_USER)::aclitem", '00000'),
    ("CREATE TEMP TABLE q AS SELECT oid FROM pg_class WHERE relname ~ '[bad'", '2201B'),
    ('CREATE TABLE pg_class AS SELECT 1', '00000'),
    ('CREATE TABLE q AS SELECT i FROM generate_series(1::bigint, 2) i', '00000'),
    ('CREATE TABLE q AS SELECT * FROM generate_series(1, 3) WITH ORDINALITY', '00000'),
    ('CREATE TABLE q AS SELECT generate_series(1, 3), generate_series(1, 5) AS b', '00000'),
    ('CREATE TABLE q AS SELECT * FROM generate_series(1, 3) i, generate_series(2, 3) j', '00000'),
    ('EXPLAIN (ANALYZE) CREATE MATERIALIZED VIEW v AS SELECT generate_series(1, 3)', '00000'),
    ('CREATE DOMAIN public.line AS box CHECK(VALUE IS NOT NULL)', '00000'),
    ('CREATE TRUSTED LANGUAGE lang_no_validator HANDLER plpgsql_call_handler', '00000'),
    ('CREATE TRUSTED LANGUAGE lang_inline HANDLER plpgsql_call_handler INLINE plpgsql_inline_handler', '00000'),
    ('CREATE TRUSTED LANGUAGE lang_restricted HANDLER plpgsql_call_handler', '00000'),
    ('CREATE TRUSTED LANGUAGE ownlang HANDLER plpgsql_call_handler', '00000'),
    ('CREATE STATISTICS st ON a,b FROM ONLY (public.items)', '42P01'),
    ('CREATE STATISTICS st ON a,b FROM items * AS renamed', '42P01'),
    ('CREATE STATISTICS st ON a,b FROM ONLY items renamed(x,y,z)', '42P01'),
    ('CREATE STATISTICS st ON (a+1),(items.a+1) FROM ONLY items', '42P01'),
    ('CREATE STATISTICS st ON a,b FROM wrong_database.public.items', '0A000'),
    ('DROP TABLESPACE pg_default', '42501'),
    ('CREATE OR REPLACE TRUSTED LANGUAGE zpl HANDLER pg_catalog.plpgsql_call_handler INLINE plpgsql_inline_handler VALIDATOR pg_catalog.plpgsql_validator', '00000'),
    ('CREATE LANGUAGE zpl HANDLER plpgsql_call_handler INLINE absent_fn VALIDATOR plpgsql_validator', '42883'),
    ('CREATE LANGUAGE zpl HANDLER pg_catalog.version VALIDATOR missing', '42809'),
    ("CREATE DEFAULT CONVERSION x FOR 'iso-8859_1' TO 'unicode' FROM pg_catalog.iso8859_1_to_utf8", '00000'),
    ("CREATE CONVERSION x FOR 'SQL_ASCII' TO 'absent' FROM missing", '42704'),
    ("CREATE CONVERSION x FOR 'UTF8' TO 'sql-ascii' FROM missing", '42P17'),
    ('ALTER TABLESPACE pg_global RESET (random_page_cost,effective_io_concurrency)', '00000'),
    ('CREATE STATISTICS st ON oid,relkind FROM pg_class', '42501'),
    ('CREATE STATISTICS pg_temp.st ON oid,relkind FROM pg_class', '42501'),
    ('CREATE STATISTICS st ON x,y FROM ONLY missing_source AS src(x,y)', '42P01'),
    ('CREATE DOMAIN zeroes AS INTEGER DEFAULT 1.23e+5', '00000'),
    ('CREATE DOMAIN small_frac AS INTEGER DEFAULT 0.010e1', '00000'),
    ('CREATE DOMAIN less AS INTEGER DEFAULT 1e2', '00000'),
    ('CREATE DOMAIN coll AS text DEFAULT (\'a\'\'b\' COLLATE pg_catalog."POSIX")', '00000'),
    ('CREATE DOMAIN num AS box CONSTRAINT check_box CHECK (VALUE IS NULL)', '00000'),
    ("CREATE TABLE acl AS SELECT format('%I=arw/%I',CURRENT_USER,CURRENT_USER)::aclitem AS entry", '00000'),
    ("CREATE TABLE bad_flag AS SELECT 'MAYBE'::information_schema.yes_or_no AS x", '23514'),
    ("CREATE TABLE bad_regex AS SELECT oid FROM pg_catalog.pg_class WHERE relname !~ '[hello'", '2201B'),
    ('CREATE TABLE public.pg_type AS SELECT 12 AS val', '00000'),
    ('CREATE TABLE pair AS SELECT generate_series(2,8,3) AS x,generate_series(7,5,-1) AS y,generate_series(0,1) AS z', '00000'),
    ('CREATE TABLE wide AS SELECT i FROM generate_series(1,5::bigint,2) AS i', '00000'),
    ('CREATE TABLE numbered AS SELECT * FROM generate_series(8,1,-3) WITH ORDINALITY AS s(i,n)', '00000'),
    ('CREATE TABLE grid AS SELECT * FROM generate_series(1,2) a CROSS JOIN generate_series(3,1,-2) b', '00000'),
    ('EXPLAIN (ANALYZE,FORMAT JSON) CREATE MATERIALIZED VIEW grown AS SELECT generate_series(1,5,2) AS j', '00000'),
    ('CREATE TEXT SEARCH DICTIONARY x (template=simple,accept=false,stopwords=english)', '00000'),
    ('CREATE TYPE r AS RANGE (subtype=timestamp)', '00000'),
    ('CREATE TYPE r AS RANGE (subtype=timestamp, canonical=f)', '42P17'),
    ('CREATE TEXT SEARCH DICTIONARY demo (template=simple, stopwords=english)', '00000'),
    ('CREATE TEXT SEARCH TEMPLATE s (lexize=lower)', '42883'),
    ('CREATE TEXT SEARCH PARSER s (headline=lower)', '42883'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=ispell,accept=true)', '22023'),
    ('CREATE TEXT SEARCH TEMPLATE s (lexize=pg_temp.unverified)', '3F000'),
    ('CREATE TYPE r AS RANGE (subtype=int,subtype_diff=missing.extra)', '42883'),
    ('CREATE TYPE x AS RANGE (subtype=integer, subtype_diff=lseg_eq)', '42883'),
    ('CREATE TYPE x AS RANGE (subtype=timestamp, canonical=f)', '42P17'),
    ('CREATE TYPE pg_catalog.c AS (a text COLLATE "C")', '42501'),
    ('CREATE TYPE c AS (a varchar(3) COLLATE pg_temp.temp_c)', '3F000'),
    ('CREATE TEXT SEARCH CONFIGURATION public.cfg (PARSER=pg_catalog.default)', '00000'),
    ('CREATE TYPE intr AS RANGE (subtype=pg_catalog.timestamp)', '00000'),
    ('CREATE TYPE tr AS RANGE (subtype=pg_catalog.timestamptz)', '00000'),
    ('CREATE TYPE z AS RANGE (subtype=integer,subtype_diff=not_visible.func)', '42883'),
    ('CREATE TYPE z AS RANGE (subtype=timestamp,subtype_diff=pg_catalog.lseg_eq)', '42883'),
    ('CREATE TYPE z AS (t text COLLATE pg_temp.missing)', '3F000'),
    ('CREATE TYPE pg_catalog.q AS (v text COLLATE "POSIX")', '42501'),
    ('CREATE TEXT SEARCH TEMPLATE x (init=pg_catalog.lower,lexize=dsimple_lexize)', '42883'),
    ('CREATE TEXT SEARCH PARSER x (start=pg_temp.unavailable)', '3F000'),
    ('CREATE TEXT SEARCH DICTIONARY x (template=pg_catalog.ispell,accept=false)', '22023'),
    ("CREATE TEXT SEARCH DICTIONARY yes (template=pg_catalog.simple,stopwords='english',accept=true)", '00000'),
    ('CREATE TEXT SEARCH CONFIGURATION cfg (parser="default")', '00000'),
]
GUARDS = [
    'CREATE LANGUAGE pg_new HANDLER int4in',
    "CREATE CONVERSION x FOR 'UTF8' TO 'LATIN1' FROM iso8859_1_to_utf8",
    'ALTER TABLESPACE pg_default SET (seq_page_cost=1.5)',
    'ALTER TABLESPACE pg_global SET (random_page_cost=2)',
    'CREATE STATISTICS pg_temp.control ON oid,typname FROM pg_catalog.pg_type',
    'CREATE DOMAIN d AS integer DEFAULT 1.25e-3',
    'CREATE DOMAIN d AS integer CHECK (absent_column AT TIME ZONE absent_zone)',
    'CREATE DOMAIN public.line AS box CHECK (area(VALUE)>0)',
    "CREATE TABLE outside_ct AS SELECT format('%I=r/%I',USER,'some_role')::aclitem",
    "CREATE TABLE outside_ct AS SELECT 'MAYBE'::information_schema.yes_or_no WITH NO DATA",
    "CREATE TEMP TABLE q AS SELECT oid FROM pg_class WHERE relname ~ '[bad]'",
    'CREATE TABLE q AS SELECT * FROM generate_series(100,150) i,generate_series(10,80) j',
    'CREATE TABLE q AS SELECT i FROM generate_series(1::bigint,3000) i',
    'CREATE TABLE q AS SELECT generate_series(1,3),generate_series(1,3500) AS g',
    'EXPLAIN CREATE MATERIALIZED VIEW v AS SELECT generate_series(1,3)',
    'CREATE TYPE r AS RANGE (subtype=time)',
    'CREATE TYPE r AS RANGE (subtype=time,canonical=f)',
    'CREATE TYPE r AS RANGE (subtype=int,subtype_diff=pg_temp.no_such)',
    'CREATE TYPE r AS RANGE (subtype=int,subtype_diff=pg_catalog.int4eq)',
    'CREATE TYPE pg_catalog.c AS (t polygon)',
    'CREATE TYPE c AS (f text COLLATE information_schema.unknown)',
    'CREATE TEXT SEARCH TEMPLATE s (lexize=upper)',
    'CREATE TEXT SEARCH PARSER s (headline=upper)',
    'CREATE TEXT SEARCH DICTIONARY d (template=ispell,dictfile=unreviewed)',
    'CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=custom)',
    'CREATE TEXT SEARCH TEMPLATE s (lexize=information_schema.unverified)',
]
REVIEWED = "92e3ff1c0e41ebe56f193285c8d428fbd4ce83d2df7f63be9d2016c7e5e1a642"
NATIVE = "86d576c12ff363501bb79c113a236e8b77ec857f1b78d78df83d58867f2dbdb0"

PROTECTED = {
    "DROP TABLESPACE pg_default", 'DROP TABLESPACE "pg_default";',
    "DROP TABLESPACE IF EXISTS pg_global", 'DROP TABLESPACE IF EXISTS "pg_global";',
}


def snapshot(conn):
    require(conn.execute(EMPTY).fetchone() == (True,) and conn.execute("""
        SELECT current_schemas(true)='{pg_catalog,public}'::name[]
        AND current_setting('allow_system_table_mods')='off'
        AND current_setting('standard_conforming_strings')='on'
        AND NOT EXISTS (TABLE pg_event_trigger)
        AND NOT EXISTS (TABLE pg_statistic_ext)
        AND NOT EXISTS (SELECT FROM pg_type WHERE typnamespace='public'::regnamespace)
        AND NOT EXISTS (SELECT FROM pg_conversion WHERE connamespace='public'::regnamespace)
        AND (SELECT array_agg(lanname ORDER BY lanname) FROM pg_language)='{c,internal,plpgsql,sql}'::name[]
        AND (SELECT array_agg(extname) FROM pg_extension)='{plpgsql}'::name[]
    """).fetchone() == (True,), "unexpected stock namespace or language inventory")
    require(conn.execute("SELECT oid,spcname,spcoptions FROM pg_tablespace ORDER BY oid").fetchall()
            == [(1663, "pg_default", None), (1664, "pg_global", None)], "unexpected tablespace inventory")


def input_catalog(conn):
    # This replay uses the packaged English list, with the stock
    # PostgreSQL dictionary initialization method. Never derive a
    # filesystem path from a query, catalog row name or CLI rendering.
    share, = conn.execute("SELECT setting FROM pg_config WHERE name='SHAREDIR'").fetchone()
    english = Path(share) / "tsearch_data" / "english.stop"
    require(digest(english.read_bytes()) == "b3f772a000465cb76e23adb03b47073c591c156fad8f7af09c8b8e80d6bd8eac",
            "changed packaged English stop list")
    require(conn.execute("""
        SELECT pg_my_temp_schema()=0 AND
          NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
          AND EXISTS(SELECT FROM pg_ts_template WHERE oid=3727 AND tmplname='simple' AND tmplinit=3725)
          AND EXISTS(SELECT FROM pg_ts_template WHERE tmplname='ispell' AND tmplinit='dispell_init'::regproc)
          AND EXISTS(SELECT FROM pg_ts_parser WHERE oid=3722 AND prsname='default')
        """).fetchone() == (True,), "unexpected template, parser or namespace inventory")
    require(conn.execute("""
        SELECT oid,proname,proargtypes::text,prorettype,prokind,provolatile
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname IN ('lower','lseg_eq') ORDER BY oid
        """).fetchall() == [(870, "lower", "25", 25, "f", "i"), (999, "lseg_eq", "601 601", 16, "f", "i"),
                             (3848, "lower", "3831", 2283, "f", "i"), (4235, "lower", "4537", 2283, "f", "i")],
            "changed function overloads")
    require(conn.execute("""
        SELECT t.oid,typname,typalign,typcategory,typispreferred,c.oid
        FROM pg_type t JOIN pg_opclass c ON c.opcintype=t.oid AND c.opcmethod=403 AND c.opcdefault
        WHERE t.oid IN (1114,1184) AND typcollation=0 ORDER BY t.oid
        """).fetchall() == [(1114, "timestamp", "d", "D", False, 3128),
                             (1184, "timestamptz", "d", "D", True, 3127)], "changed range subtypes")
    require(conn.execute("""
        SELECT proname,proargtypes::text,prorettype::regtype::text,prokind FROM pg_proc
        WHERE pronamespace='pg_catalog'::regnamespace AND proname IN
          ('version','plpgsql_call_handler','plpgsql_inline_handler','plpgsql_validator',
           'iso8859_1_to_utf8','utf8_to_iso8859_1') ORDER BY proname
        """).fetchall() == [
            ("iso8859_1_to_utf8", "23 23 2275 2281 23 16", "integer", "f"),
            ("plpgsql_call_handler", "", "language_handler", "f"),
            ("plpgsql_inline_handler", "2281", "void", "f"),
            ("plpgsql_validator", "26", "void", "f"),
            ("utf8_to_iso8859_1", "23 23 2275 2281 23 16", "integer", "f"),
            ("version", "", "text", "f")], "changed conversion or language handlers")
    require(conn.execute("""
        SELECT typbasetype::int,typtypmod,typcollation::int,convalidated,pg_get_expr(conbin,0)
        FROM pg_type t JOIN pg_constraint c ON c.contypid=t.oid
        WHERE t.oid='information_schema.yes_or_no'::regtype
        """).fetchall() == [(1043, 7, 950, True,
            "((VALUE)::text = ANY ((ARRAY['YES'::character varying, 'NO'::character varying])::text[]))")],
            "changed yes_or_no constraints")


def configuration(conn):
    (name, parser, valid), = conn.execute("""
        SELECT cfgname,prsname,cfgowner=10 AND cfgparser=3722
          AND NOT EXISTS (SELECT FROM pg_ts_config_map WHERE mapcfg=c.oid)
        FROM pg_ts_config c JOIN pg_ts_parser p ON p.oid=c.cfgparser
        WHERE cfgnamespace='public'::regnamespace
        """).fetchall()
    require(valid, "configuration should start without token mappings")
    return dict(name=name, detail=parser, kind="configuration-parser", skipped=False)


def dictionary(conn):
    (name, init, stock), = conn.execute("""
        SELECT dictname,dictinitoption,dictowner=10 AND dicttemplate=3727
        FROM pg_ts_dict WHERE dictnamespace='public'::regnamespace
        """).fetchall()
    require(stock, "unexpected dictionary template")
    params = []
    for binding in init.split(", "):
        m = re.fullmatch("(stopwords|accept) = '([a-z]+)'", binding)
        require(m, binding)
        params.append(list(m.groups()))
    return dict(name=name, detail="simple", kind="dictionary", skipped=False, initOptions=params)


def language(conn):
    (name, trusted, call, inline, validator, stock), = conn.execute("""
        SELECT lanname, lanpltrusted, lanplcallfoid::regproc::text,
               laninline::regproc::text, lanvalidator::regproc::text,
               lanispl AND lanowner=10 AND lanacl IS NULL
          FROM pg_language WHERE lanname NOT IN ('c','internal','plpgsql','sql')
    """).fetchall()
    require(stock, name)
    row = dict(name=name, kind="language", detail=call, skipped=False)
    opts = ([["trusted", "true"]] if trusted else []) + [
        [key, fn] for key, fn in (("inline", inline), ("validator", validator)) if fn != "-"]
    if opts:
        row["initOptions"] = opts
    return row


def conversion(conn):
    (name, prefer, func, src, dst, owner), = conn.execute("""
        SELECT conname, condefault, conproc::text, pg_encoding_to_char(conforencoding),
               pg_encoding_to_char(contoencoding), pg_get_userbyid(conowner)
          FROM pg_conversion WHERE connamespace='public'::regnamespace
    """).fetchall()
    require(owner == "sqlean_test" and (src, dst) == {
        "iso8859_1_to_utf8": ("LATIN1", "UTF8"), "utf8_to_iso8859_1": ("UTF8", "LATIN1")}[func],
        (func, src, dst, owner))
    return dict(name=name, kind="default-conversion" if prefer else "conversion", detail=func, skipped=False)


def describe(conn, text):
    from audit_application_contracts import observe as parse_describe
    sql = text.rstrip(";")
    match = re.fullmatch(r'CREATE TABLE "?(\w+)"? AS (SELECT .*)', sql)
    require(match, text)
    name, child = match.groups()
    child = child.removesuffix(" WITH DATA")
    cache = {}
    cmd = parse_describe(conn, text, cache)
    src = parse_describe(conn, child, cache)
    require(cmd["status"] == src["status"] == "described" and not cmd["columns"] and
            not cmd["parameters"] and not src["parameters"], (cmd, src))
    columns = [list(x) for x in src["columns"]]
    attrs = literal_attributes(conn, child, columns)
    return dict(name=name, columns=columns, attributes=attrs, temporary=False)


def relation(conn, plan):
    from psycopg import sql
    (row,) = conn.execute(RELATION).fetchall()
    oid, ns, temp, name, kind, persistence, populated, owner, am, space, options, composite, array = row
    require(populated and not temp and ns == "public" and kind in ("r", "m") and
            (kind == "m") == bool(plan), row)
    columns = [dict(name=n, type=t, nullable=null, collation=coll) for n, t, null, coll in conn.execute(FIELDS, (oid,))]
    rows = [[None if x is None else str(x) for x in r] for r in conn.execute(
        sql.SQL("SELECT * FROM {}").format(sql.Identifier(ns, name)))]
    source = conn.execute("""
        SELECT c.relname,t.typname,a.typname,pg_table_is_visible(c.oid)
        FROM pg_class c JOIN pg_type t ON t.oid=c.reltype AND t.typrelid=c.oid
        JOIN pg_type a ON a.oid=t.typarray AND a.typelem=t.oid
        WHERE c.relnamespace='pg_catalog'::regnamespace AND c.relname=%s
    """, (name,)).fetchall()
    require(not source or source == [(name, name, "_" + name, True)], source)
    other = [dict(schema="pg_catalog", name=x) for x, _, _, _ in source]
    types = [dict(schema="pg_catalog", name=x) for _, t, a, _ in source for x in (t, a)]
    types.extend(dict(schema=ns, name=x) for x in (composite, array))
    definition = conn.execute("SELECT pg_get_viewdef(%s::oid,false)", (oid,)).fetchone()[0] if plan else None
    placement = dict(schema=ns, name=name, accessMethod=am, tablespace=space, persistence=persistence,
                     options=options, onCommit=None)
    return dict(kind=kind, owner=owner, columns=columns, rows=rows, types=types, other=other,
                definition=definition, placement=placement, plan=plan)


def observe(conn, text):
    import psycopg
    snapshot(conn)
    require(";" not in text.removesuffix(";"), "multiple commands")
    top_level = text in PROTECTED
    require(top_level or text.startswith(("CREATE ", "ALTER TABLESPACE ", "EXPLAIN ")), text)
    with nullcontext() if top_level else conn.transaction(force_rollback=True):
        if "aclitem" in text:
            return "00000", None, describe(conn, text)
        # Parse/Describe cannot detect a CHECK failure during population.
        if "yes_or_no" in text:
            from audit_application_contracts import observe as parse_describe
            require(parse_describe(conn, text, {})["status"] == "described", text)
        try:
            cur = conn.execute(text, prepare=False)
        except psycopg.Error as e:
            require(not top_level or e.sqlstate == "42501", (text, e))
            return e.sqlstate, e.diag.source_function, None
        require(not top_level, "protected tablespace removed")
        if text.startswith("CREATE DOMAIN"):
            (rows,), = conn.execute(DOMAIN_ROWS).fetchall()
            require(len(rows) == 1, rows)
            effect = rows
        elif text.startswith("ALTER TABLESPACE"):
            snapshot(conn)
            name = text.split()[2].strip('"')
            effect = {"tablespaceSettings": dict(entries=[], name=name)}
        elif text.startswith("CREATE TEXT SEARCH CONFIGURATION "):
            effect = configuration(conn)
        elif text.startswith("CREATE TEXT SEARCH DICTIONARY "):
            effect = dictionary(conn)
        elif text.startswith("CREATE TYPE "):
            effect = {"typeCreation": {"created": created_type(conn, "CreateRangeStmt")}}
        elif " LANGUAGE " in text:
            effect = language(conn)
        elif " CONVERSION " in text:
            effect = conversion(conn)
        else:
            plan = []
            if text.startswith("EXPLAIN "):
                (col,) = cur.description
                require(cur.fetchone() is not None, text)
                plan = [dict(name=col.name, type={25: "text", 114: "json"}[col.type_code], nullable=False)]
            effect = relation(conn, plan)
        return "00000", None, effect


def replay(bins, pairs):
    require(digest(encoded(pairs)) == REVIEWED, "changed command, rendering or expected SQLSTATE")
    records = []
    with local_cluster(bins) as conn:
        input_catalog(conn)
        for query, canonical, expected in pairs:
            first, second = (observe(conn, text) for text in (query, canonical))
            require(first == second and first[0] == expected, (query, first, second, expected))
            records.append(first)
        snapshot(conn)
        input_catalog(conn)
    require(digest(encoded(records)) == NATIVE, "changed first error, descriptor or catalog effect")
    return records


def check(result, record, text, executable=False):
    code, _, effect = record
    valid = code == "00000"
    status = ("checked" if executable else "valid") if valid else ("rejected" if executable else "invalid")
    require(result["status"] == status and result["assurance"] == ("executable" if executable else "declarative"),
            (text, result.get("status"), result.get("diagnostic")))
    profile = "initial-objects"
    if text.startswith("CREATE DOMAIN "):
        profile = "domain-definitions"
    elif text.startswith(("ALTER TABLESPACE ", "DROP TABLESPACE ", "CREATE TYPE ")):
        profile = "initial-administration"
    elif text.startswith("EXPLAIN "):
        profile = "explain"
    elif text.startswith(("CREATE TABLE ", "CREATE TEMP TABLE ", "CREATE TEMPORARY TABLE ")):
        profile = "initial-described-table" if "aclitem" in text else "initial-transfer"
    require(result["profile"] == "sqlean-pg16-" + profile + "-v0.1", (text, result["profile"]))
    if not valid:
        require(result["diagnostic"]["code"] == "postgresql." + code and
                not any(k in result for k in ["outputDomainState", "initialAdministration", "outputInitialObject",
                                              "outputMaterializationState", "describedSource"]), (text, result))
        return
    require(result["evidence"] == ("checker-acceptance" if executable else "declarative-derivation") and
            result.get("catalogUnchanged", False) == text.startswith("ALTER TABLESPACE "), text)
    if profile == "domain-definitions":
        require(encoded(projection(result["outputDomainState"])) == encoded(effect), (text, effect))
    elif profile == "initial-administration":
        require(result["initialAdministration"] == effect, (text, effect))
    elif profile == "initial-objects":
        require(result["outputInitialObject"] == effect, (text, effect))
    elif profile == "initial-described-table":
        require(result["describedSource"] == effect and "outputMaterializationState" not in result, (text, effect))
    else:
        state = result["outputMaterializationState"]
        store, = state["stores"]
        name = effect["placement"]["name"]
        require(store["id"] == dict(schema="public", name=name) and state["closedNames"] == [name] and
                state["types"] == effect["types"] and state["otherRelations"] == effect["other"] and
                result["outputTablePlacement"] == effect["placement"] and store["populated"] and
                state["actor"] == store["owner"] == effect["owner"] and store["columns"] == effect["columns"] and
                sorted(map(encoded, store["rows"])) == sorted(map(encoded, effect["rows"])), (text, state, effect))
        require(result["outputColumns"] == effect["plan"], text)
        if profile == "explain":
            require("generate_series(" in effect["definition"] and
                    '"pg_catalog"."generate_series"(' in store["definition"] and
                    result["outputCollations"] == ["default" if effect["plan"][0]["type"] == "text" else None],
                    (text, result))
        else:
            require(store["definition"] is None, text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = [(query, typed(args.binary, query)[1], code) for query, code in CASES]
    records = replay(args.local_bin, pairs)
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        # The explicit empty schema can now carry projected transitions.
        # Pin every compact report separately from the fresh database effects.
        registrations = {
            "handlerRegistration": [0, 2, 3, 17, 29, 30, 31, 32, 39, 40, 42],
            "clusterLookup": [6, 7, 38, 45],
            "domainTransition": [9, 11, 12, 13, 14, 15, 16, 28, 49, 50, 51, 52, 53],
            "materializationAction": [20, 22, 23, 24, 25, 26, 27, 54, 57, 58, 59, 60, 61, 62],
            "searchBinding": [63, 66, 67, 68, 69, 70, 76, 83, 84, 85, 86, 87],
            "typeTransition": [64, 65, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82],
        }
        registered = {i: key for key, indices in registrations.items() for i in indices}
        snapshots = []
        for i, ((query, canonical, code), record) in enumerate(zip(pairs, records, strict=True)):
            for form in (query, canonical):
                result, stable = typed(args.binary, form)
                require(stable == canonical, ("rendering", form))
                check(result, record, form)
                for tier in ("contract", "checked"):
                    check(assurance(args.binary, form, tier), record, form, tier == "checked")
                supplied = typed(args.binary, form, empty)[0]
                from check_initial_standalone_ddl_cli import previous as before_ddl
                supplied = before_ddl(supplied, result, form)
                if i in {1, 4, 8, 18, 37, 41, 46, 47}:
                    from check_initial_standalone_objects_cli import restore as prior_object
                    supplied = prior_object(supplied, code, fresh=result)
                if i in {19, 55, 56}:
                    from check_initial_standalone_destinations_cli import confirm
                    supplied = confirm(supplied, result)
                if len(snapshots) == i:
                    snapshots.append(supplied)
                require(snapshots[i] == supplied, ("compact rendering", form))
                if i in registered:
                    action = supplied[registered[i]]
                    require(supplied["externalConditions"] and
                            supplied["status"] == ("valid" if code == "00000" else "invalid") and
                            (action.get("sqlstate") or "00000") == record[0], (form, supplied))
                    if code != "00000":
                        require(supplied["diagnostic"]["code"] == "postgresql." + code, supplied)
                    if registered[i] == "clusterLookup":
                        require(action["effect"] == record[2], (form, action, record))
                elif query.startswith("CREATE DOMAIN ") and "absent_column AT TIME ZONE" in query:
                    require(supplied["status"] == "invalid" and
                            supplied["diagnostic"]["code"] == "domain.check_column" and
                            supplied["refutation"] == "all-domain-catalogs" and
                            supplied["staticContract"]["clauseSqlstate"] == "42703", (form, supplied))
                elif query.startswith("CREATE CONVERSION ") and code in {"42P17", "42704"}:
                    require(supplied["status"] == "invalid" and
                            supplied["diagnostic"]["code"] == "handler.encoding" and
                            supplied["refutation"] == "all-handler-catalogs", (form, supplied))
                elif query.startswith("CREATE STATISTICS ") and code == "42P01":
                    target = "missing_source" if "missing_source" in query else "items"
                    require(supplied["status"] == "invalid" and
                            supplied["diagnostic"]["code"] == "stored.missing_table" and
                            supplied["refutation"] == "closed-table-binding" and
                            supplied["staticContract"]["table"] == target and
                            supplied["staticContract"]["resolution"] == "closed-tables", (form, supplied))
                else:
                    require(supplied["status"] == "unsupported", ("explicit snapshot", form))
        require(digest(encoded(snapshots)) == "1c2c24f9e688c7b9f4aa47c621fb1e31b2309bf32af5a5f2451172ff503842b3",
                ("Changed explicit catalog reports", digest(encoded(snapshots))))
        from check_initial_type_inputs_cli import EXPECTED, check_control
        from check_initial_destination_analysis_cli import CASES as destinations
        destination_states = dict(destinations)
        from check_initial_database_options_cli import EXPECTED as option_states
        for query in GUARDS:
            if query in option_states:
                check_control(args.binary, query, option_states[query])
                continue
            if query in destination_states:
                check_control(args.binary, query, destination_states[query])
                continue
            if query in EXPECTED:
                check_control(args.binary, query, EXPECTED[query])
                continue
            result, canonical = typed(args.binary, query)
            require(result["status"] == typed(args.binary, canonical)[0]["status"] == "unsupported", query)
    counts = dict(Counter(code for code, _, _ in records))
    require([digest(p.read_bytes()) for p in inputs] == hashes, "changed binary during replay")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "counts": counts, "pairs": pairs, "observations": records,
                  "reviewedSha256": REVIEWED, "nativeSha256": NATIVE}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(records)} paired PG16.15 declaration and CTAS commands and {len(GUARDS)} controls {counts}")


if __name__ == "__main__":
    main()
