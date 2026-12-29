#!/usr/bin/env python3
"""Compare creation-only judgments for reviewed PostgreSQL 16.15 declarations without loading any C function."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_language_routines_cli import PROC_ROW
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


PAIRS = "48f54530fad283fe771478d1b0bedc8d5ba6ade4fc12713e822034a8484147cb"
# Expected SQLSTATE, verification path and reviewed source. The two
# negative C links are verified only against the pinned installation.
CASES = (
    ('3F000', 'namespace',
     "CREATE FUNCTION app.read_hstore(public.hstore) RETURNS text LANGUAGE plpython3u TRANSFORM FOR TYPE public.hstore\n          AS $$return args[0].get('x')$$"),
    ('00000', 'shell',
     "CREATE FUNCTION f(text) RETURNS new_shell[] LANGUAGE internal AS 'int4eq'"),
    ('42883', 'internal',
     "CREATE FUNCTION f(int) RETURNS int LANGUAGE internal AS 'unobserved_symbol'"),
    ('58P01', 'absent-library',
     "CREATE FUNCTION f(int) RETURNS int LANGUAGE c AS 'unobserved_library'"),
    ('42883', 'absent-export',
     "CREATE FUNCTION f(text) RETURNS SETOF record LANGUAGE c AS '$libdir/tablefunc','unknown_entry'"),
    ('00000', 'internal',
     "CREATE FUNCTION my_cmp(int,int) RETURNS int LANGUAGE internal IMMUTABLE AS 'btint4cmp'"),
    ('00000', 'internal',
     "CREATE FUNCTION my_op_cmp(int,int) RETURNS int LANGUAGE internal IMMUTABLE AS 'btint4cmp'"),
    ('00000', 'internal',
     "CREATE FUNCTION part_hashint4_noop(int,bigint) RETURNS bigint LANGUAGE internal IMMUTABLE AS 'hashint4extended'"),
    ('00000', 'internal',
     "CREATE FUNCTION part_hashtext_length(text,bigint) RETURNS bigint LANGUAGE internal IMMUTABLE AS 'hashtextextended'"),
    ('00000', 'internal',
     "CREATE FUNCTION dummy_hashint4(int,bigint) RETURNS bigint LANGUAGE internal IMMUTABLE AS 'hashint4extended'"),
    ('00000', 'shell',
     "CREATE FUNCTION shell_copy(text) RETURNS public.other_shell[] LANGUAGE internal AS 'int4eq'"),
    ('00000', 'internal',
     "CREATE FUNCTION known_array(text) RETURNS pg_catalog.text[] LANGUAGE internal AS 'int4eq'"),
    ('00000', 'tablefunc',
     "CREATE FUNCTION f(text) RETURNS SETOF record LANGUAGE c AS '$libdir/tablefunc','crosstab'"),
    ('42P13', 'unsafe-result',
     "CREATE FUNCTION f(text) RETURNS internal LANGUAGE c AS '$libdir/hstore_plperl'"),
    ('00000', 'internal',
     "CREATE FUNCTION abs_copy(integer) RETURNS integer LANGUAGE internal AS 'int4abs'"),
    ('00000', 'internal',
     "CREATE FUNCTION int4abs(integer) RETURNS integer AS '' LANGUAGE internal STRICT IMMUTABLE"),
    ('00000', 'internal',
     "CREATE FUNCTION series_copy(int,int) RETURNS SETOF integer AS 'generate_series_int4' LANGUAGE internal STABLE STRICT PARALLEL SAFE COST 5 ROWS 17"),
    ('00000', 'fuzzystrmatch',
     "CREATE FUNCTION sound(text) RETURNS text LANGUAGE c AS '$libdir/fuzzystrmatch','soundex'"),
    ('00000', 'fuzzystrmatch',
     "CREATE FUNCTION soundex(text) RETURNS text AS '$libdir/fuzzystrmatch' LANGUAGE c IMMUTABLE STRICT SECURITY DEFINER PARALLEL SAFE COST 2"),
    ('00000', 'fuzzystrmatch',
     "CREATE FUNCTION soundex(text) RETURNS text LANGUAGE c AS '$libdir/fuzzystrmatch','-'"),
    ('00000', 'internal',
     "CREATE PROCEDURE p_unlock() LANGUAGE internal AS 'pg_advisory_unlock_all' SECURITY INVOKER"),
    ('00000', 'internal',
     "CREATE FUNCTION unlock_fn() RETURNS void LANGUAGE internal AS 'pg_advisory_unlock_all'"),
    ('42P13', 'internal',
     'CREATE FUNCTION no_body(int) RETURNS int LANGUAGE internal'),
    ('42P13', 'internal',
     "CREATE FUNCTION no_result(integer) LANGUAGE internal AS 'int4abs'"),
    ('22023', 'internal',
     "CREATE FUNCTION bad_cost(int) RETURNS int LANGUAGE internal AS 'int4abs' COST 0"),
    ('22023', 'internal',
     "CREATE FUNCTION bad_rows(int) RETURNS int LANGUAGE internal AS 'int4abs' ROWS 10"),
    ('42P13', 'internal',
     "CREATE PROCEDURE bad_proc() LANGUAGE internal AS 'pg_advisory_unlock_all' STRICT"),
    ('00000', 'internal',
     "CREATE FUNCTION duplicate(int) RETURNS int LANGUAGE internal AS 'int4abs'"),
    ('00000', 'internal',
     "CREATE FUNCTION no_rights(int) RETURNS int LANGUAGE internal AS 'int4abs'"),
    ('00000', 'fuzzystrmatch',
     "CREATE FUNCTION no_rights(text) RETURNS text LANGUAGE c AS '$libdir/fuzzystrmatch','soundex'"),
    ('3F000', 'namespace',
     "CREATE FUNCTION lang_locked.denied() RETURNS int LANGUAGE lang_no_validator AS 'BEGIN RETURN 1; END'"),
    ('00000', 'quoted',
     'CREATE FUNCTION script_body(int, x int) RETURNS int LANGUAGE sql AS $$CREATE VIEW v AS SELECT 1; SELECT x$$'),
    ('42P01', 'quoted',
     'CREATE FUNCTION script_body() RETURNS int LANGUAGE sql AS $$CREATE VIEW v AS SELECT 1 AS x; SELECT x FROM v$$'),
    ('42P13', 'options',
     'CREATE FUNCTION nonvol(int) RETURNS int STABLE STRICT'),
    ('42601', 'options',
     "CREATE FUNCTION opt_fn() RETURNS int LANGUAGE sql LANGUAGE sql AS 'SELECT 1'"),
    ('42P13', 'plpgsql',
     'CREATE FUNCTION opt_fn() RETURNS int LANGUAGE plpgsql RETURN 2'),
    ('42601', 'plpgsql',
     "CREATE FUNCTION opt_fn() RETURNS int LANGUAGE plpgsql AS 'bogus'"),
    ('42P13', 'internal',
     "CREATE PROCEDURE opt_p() WINDOW LANGUAGE internal AS 'pg_advisory_unlock_all'"),
    ('42704', 'sql',
     "CREATE FUNCTION opt_fn() RETURNS int TRANSFORM FOR TYPE SETOF int ARRAY[1] LANGUAGE sql AS 'SELECT 1'"),
)
LIBRARIES = {
    "tablefunc": ("crosstab", "c71cdc308c8e9fb04c5049490f7f2f30033eb393328dbc3283444f6cd7cedd8a"),
    "fuzzystrmatch": ("soundex", "1e96c76cab7190b77f25d5bdcafe2b410260195246b23667335586ea19c74561"),
}


def passive_files(psql):
    # Inspect ELF exports only. These checks do not establish successful
    # runtime initialization or a safe calling convention.
    lib = Path(psql).resolve().parent.parent / "lib"
    for name in ["unobserved_library", "unobserved_library.so"]:
        require(not (lib / name).exists(), "expected absent library")
    for name, (symbol, expected) in LIBRARIES.items():
        path = lib / (name + ".so")
        require(not (lib / name).exists() and hashlib.sha256(path.read_bytes()).hexdigest() == expected,
                ("unrecognized package", path))
        data = subprocess.check_output(["readelf", "-W", "--dyn-syms", path], text=True, timeout=20)
        exports = {fields[7] for line in data.splitlines() if len(fields := line.split()) == 8
                   and fields[3:6] == ["FUNC", "GLOBAL", "DEFAULT"] and fields[6] != "UND"}
        if name == "tablefunc":
            require(not any(line.split() and line.split()[-1] == "unknown_entry"
                            for line in data.splitlines()), "unexpected dynamic entry")
        require({"Pg_magic_func", symbol, "pg_finfo_" + symbol} <= exports, ("missing export", path))


def catalog(conn):
    require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
    require(conn.execute("""SELECT current_schema(), current_setting('check_function_bodies'),
                NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace),
                NOT EXISTS (SELECT FROM pg_namespace WHERE nspname IN ('app','lang_locked')),
                to_regclass('v') IS NULL, to_regtype('new_shell') IS NULL,
                NOT EXISTS (SELECT FROM pg_transform WHERE trflang=14),
                (SELECT typelem FROM pg_type WHERE oid=1007)""").fetchone() ==
            ("public", "on", True, True, True, True, True, 23), "unexpected initial catalog")
    require(conn.execute("SELECT oid,lanvalidator::oid FROM pg_language ORDER BY oid").fetchall() ==
            [(12,2246), (13,2247), (14,2248), (13666,13665)], "unexpected validator identities")
    require(conn.execute("SHOW dynamic_library_path").fetchone() == ("$libdir",), "unexpected library path")
    names = ["btint4cmp", "generate_series_int4", "hashint4extended", "hashtextextended", "int4abs", "int4eq", "pg_advisory_unlock_all"]
    require(conn.execute("""SELECT DISTINCT prosrc FROM pg_proc WHERE prolang=12 AND prosrc=ANY(%s)
                         ORDER BY prosrc""", (names,)).fetchall() == [(n,) for n in names], "fmgr inventory")
    require(conn.execute("""SELECT nspname,proargtypes::text FROM pg_proc JOIN pg_namespace n ON pronamespace=n.oid
                         WHERE proname='int4abs'""").fetchall() == [("pg_catalog","23")], "int4abs overloads")


def surrogate(sql, mode):
    # Never call the new function. No extension or dynamic library is loaded.
    if mode == "namespace":
        target = re.match(r'CREATE FUNCTION ([".\w]+)\(', sql).group(1)
        return f"CREATE OR REPLACE FUNCTION {target}() RETURNS int LANGUAGE sql AS 'SELECT 1'"
    if mode in LIBRARIES or mode == "unsafe-result":
        # Substitute SQL for C, retaining signature and option syntax.
        # Explicit COST 1 reproduces the internal/C default when absent.
        sql = re.sub(r'LANGUAGE "?c"?\s+', "", sql, flags=re.I)
        sql = re.sub(r"AS '\$libdir/\w+'(?:,\s*'[\w-]+')?", "", sql).strip().rstrip(";")
        cost = "" if "COST" in sql else " COST 1"
        body = {"tablefunc":"SELECT 1,2", "unsafe-result":"SELECT 1"}.get(mode, "SELECT $1")
        sql += f" LANGUAGE sql AS '{body}'{cost}"
    require("$libdir" not in sql and not re.search(r'LANGUAGE "?c"?\b', sql, re.I), "C probe excluded")
    return re.sub(r'^CREATE (FUNCTION|PROCEDURE) ', r'CREATE OR REPLACE \1 public.', sql)


def probe(conn, sql, mode, expected, actual):
    import psycopg
    if mode in ("absent-library", "absent-export"):
        # The file and export checks are passive. No C declaration
        # is submitted to a language handler or a dynamic loader.
        require(expected == ("58P01" if mode == "absent-library" else "42883"), mode)
        return
    generated = surrogate(sql, mode)
    require(generated != sql, ("missing generated probe", sql))
    status, message = "00000", ""
    try:
        with conn.transaction(force_rollback=True):
            conn.execute("SET LOCAL statement_timeout='2s'")
            conn.execute(generated)
            row, = conn.execute(PROC_ROW + " WHERE n.nspname='public'").fetchall()
            row, = row
            if mode == "shell":
                name, namespace, defined, array, elem = conn.execute(
                    "SELECT typname, typnamespace::regnamespace::text, typisdefined, typarray, typelem "
                    "FROM pg_type WHERE oid = %s", (row["result"],)).fetchone()
                require((namespace, defined, array, elem) == ("public", False, 0, 0), (sql, row))
                row["result"] = dict(schema="public", name=name, defined=False, allocation="fresh-shell")
            if mode in LIBRARIES:
                require(row["language"] == 14 and row["binary"] is None, ("surrogate", row))
                row.update(language=13, binary="$libdir/"+mode, source=LIBRARIES[mode][0])
            require(actual.get("outputRoutine") == row, ("pg_proc projection", sql, actual, row))
            require(conn.execute("SELECT to_regclass('v') IS NULL").fetchone() == (True,), "utility executed")
    except psycopg.Error as exc:
        status, message = exc.sqlstate, exc.diag.message_primary
    require(status == expected, (sql, generated, status, message, expected))
    if mode == "unsafe-result":
        require("unsafe use of pseudo-type" in message, ("incorrect ordering", message))


def native(args, pairs, rows):
    import psycopg
    require(fingerprint(pairs) == PAIRS, "unreviewed routine or rendering")
    with connection(args) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user="sqlean_test",
            dbname="postgres", autocommit=True) as conn:
        passive_files(pg[0])
        catalog(conn)
        for (expected, mode, _), pair in zip(CASES, pairs, strict=True):
            for sql in pair:
                probe(conn, sql, mode, expected, rows[sql])
        catalog(conn)


def shape(item):
    # A quoted SQL body serializes its command list in the source clause.
    # Compare the parsed commands, preserving each exact pg_proc.prosrc
    # string separately for the backend check.
    ast = deepcopy(item["ast"])
    if "quotedRoutine" in ast:
        body = ast["quotedRoutine"]
        require(len(body["commands"]) == 2, ("quoted commands", body))
        for clause in body["definition"]["clauses"]:
            if "source" in clause:
                clause["source"]["value"]["first"] = None
    return ast


def cli(binary, empty, item, sql, expected, mode):
    actual = item["static"]
    direct = assurance(binary, sql, "contract")
    checked = assurance(binary, sql, "checked")
    explicit = assurance(binary, sql, "contract", empty)
    require(actual == direct and actual.get("outputRoutine") == checked.get("outputRoutine")
            and actual.get("diagnostic") == checked.get("diagnostic"), ("contract/checked/script", sql, actual, checked))
    declaration = item["ast"].get("routineDeclaration", {}).get("definition")
    if (declaration and declaration["parsedBody"] is None
            and not any("source" in clause for clause in declaration["clauses"])):
        require(explicit["status"] == "invalid" and explicit["diagnostic"]["code"] == "language_routine.body"
                and explicit["refutation"] == "all-language-registrations" and "outputRoutine" not in explicit,
                ("missing body", sql, explicit))
    elif mode == "options" and expected == "42601":
        require(explicit["status"] == "invalid" and explicit["stage"] == "sql-creation"
                and explicit["diagnostic"]["code"] == "postgresql." + expected
                and explicit["declarationExclusion"]["rule"] == "duplicate-option"
                and "outputRoutine" not in explicit, ("duplicate language", sql, explicit))
    elif "languageAction" in explicit:
        from check_external_actions_cli import inspect
        inspect(explicit, actual)
    elif mode in ("tablefunc", "fuzzystrmatch") and not re.search(r"\bCOST\b", sql, re.I):
        link = explicit["initialExtensionRoutine"]
        symbol = "crosstab" if mode == "tablefunc" else "soundex"
        require(explicit["status"] == "valid" and explicit["outputRoutine"] == actual["outputRoutine"]
                and link["priorDiagnostic"]["code"] == "language_routine.catalog"
                and link["library"] == "$libdir/" + mode and link["symbol"] == symbol
                and explicit["externalConditions"], (sql, explicit))
        richer = empty.with_name("session.json")
        richer.write_text('{"tables":[],"rawModeVariables":["x"]}')
        other = assurance(binary, sql, "contract", richer)
        require(other["status"] == "unsupported" and "initialExtensionRoutine" not in other, (sql, other))
    else:
        require(explicit["status"] == actual["status"] and explicit["stage"] == actual["stage"]
                and explicit["priorDiagnostic"]["code"] == "language_routine.catalog"
                and explicit["standaloneRoutine"]["rule"] == ("array-shell" if mode == "shell" else "registration")
                and explicit.get("diagnostic") == actual.get("diagnostic")
                and explicit.get("outputRoutine") == actual.get("outputRoutine")
                and explicit.get("arrayShellResolution") == actual.get("arrayShellResolution")
                and explicit["externalConditions"], ("independent registration", sql, explicit))
    if mode == "shell":
        require(actual["arrayShellResolution"] == checked["arrayShellResolution"] ==
                dict(release="REL_16_15", grammarSourceCommit="f0595c3d839debdb140903621c1b44a4f4d86256",
                     sourceSqlstate="42704"), actual)
    else:
        require("arrayShellResolution" not in actual and "arrayShellResolution" not in checked, actual)
    accepted = expected == "00000"
    stage = {"quoted":"sql", "sql":"sql", "plpgsql":"plpgsql"}.get(mode, "language") + "-creation"
    require(actual["stage"] == checked["stage"] == stage
            and actual["status"] == ("valid" if accepted else "invalid")
            and checked["status"] == ("checked" if accepted else "rejected")
            and ("outputRoutine" in actual) == accepted
            and ("definitionBody" in item) == (mode == "quoted" and accepted)
            and actual["externalConditions"], ("creation", sql, actual))
    if not accepted:
        require(actual["diagnostic"]["code"] == "postgresql." + expected, (sql, actual))
    if mode in LIBRARIES:
        require(any("successful initialization" in s for s in actual["externalConditions"]), ("missing premise", actual))
    return actual


def review(binary, empty):
    pairs, rows = [], {}
    for expected, mode, sql in CASES:
        first = typed(binary, sql)
        rendered = first["canonical"]
        second = typed(binary, rendered)
        require(shape(first) == shape(second) and second["canonical"] == rendered, ("roundtrip", sql))
        pairs.append((sql, rendered))
        for text, item in ((sql, first), (rendered, second)):
            rows[text] = cli(binary, empty, item, text, expected, mode)
    return pairs, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        pairs, rows = review(args.binary, empty)
    native(args, pairs, rows)
    print(f"Checked {len(pairs)} initial registration pairs, with passive library and export controls.")


if __name__ == "__main__":
    main()
