#!/usr/bin/env python3
"""Check stock PL control-flow registrations and first utility lookups without running a PL body."""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


# Only the following reviewed command pairs supply body strings for the isolated
# validator probes. Probe functions are never called. No DO is executed.
PAIRS = "e1e692b699b788149e46f4748a11c6cc05986efbe11a9bd819def4e95590c53d"
CASES = (
    ("DO $$ DECLARE v int; BEGIN CALL ptest10(c=>3,a=>v,b=>8); INSERT INTO cp_test VALUES(v,'out'); END $$", '42883', None),
    ('CREATE FUNCTION public.pick(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN CASE x WHEN 1,2 THEN RETURN 17; WHEN 4 THEN RETURN 33; END CASE; END$$', '00000', 'valid'),
    ("CREATE FUNCTION public.needs_outer_return() RETURNS int LANGUAGE plpgsql AS $$BEGIN DO 'BEGIN RETURN; END'; END$$", '00000', 'anonymous-return'),
    ('DO $$BEGIN SET effective_io_concurrency=1001; END$$', '22023', None),
    ('DO $$ BEGIN ALTER TABLE data ADD PRIMARY KEY (a); ALTER TABLE public.data ADD CONSTRAINT distinct_b UNIQUE (b); END$$', '42P01', None),
    ('DO $$ BEGIN CREATE INDEX ON public.data(b); END$$', '42P01', None),
    ('DO $$ BEGIN ALTER TABLE data ADD PRIMARY KEY (a); ALTER TABLE data ADD PRIMARY KEY (b); END$$', '42P01', None),
    ('DO $outer$ BEGIN CREATE FUNCTION public.nested_adder(x integer) RETURNS integer\n            LANGUAGE plpgsql AS $inner$ BEGIN RETURN x+1; END $inner$; END $outer$', '00000', None),
    ('DO $outer$ BEGIN CREATE PROCEDURE p_outer() LANGUAGE plpgsql AS $mid$ BEGIN\n            CREATE FUNCTION n_leaf() RETURNS int LANGUAGE plpgsql AS $inner$ BEGIN RETURN 8; END $inner$;\n            END $mid$; END $outer$', '00000', None),
    ('DO $$ BEGIN CREATE EXTENSION IF NOT EXISTS plpgsql; END$$', '00000', None),
    ('CREATE FUNCTION overridden_collation() RETURNS text LANGUAGE plpgsql AS\n            $$DECLARE x text COLLATE "POSIX"; y x%TYPE COLLATE "C"; BEGIN RETURN COLLATION FOR (y); END$$', '00000', 'valid'),
    ('CREATE FUNCTION relation_collation() RETURNS text LANGUAGE plpgsql AS\n            $$DECLARE x text COLLATE "C"; BEGIN RETURN COLLATION FOR (x) FROM v1; END$$', '00000', 'invalid'),
    ('CREATE FUNCTION f(integer[]) RETURNS SETOF bigint LANGUAGE plpgsql AS $$DECLARE x bigint; BEGIN <<walk>> FOREACH x IN ARRAY $1 LOOP CONTINUE walk WHEN x<0; RETURN NEXT x; END LOOP walk; END$$', '00000', 'valid'),
    ('CREATE FUNCTION f(i int) RETURNS int LANGUAGE plpgsql AS $$DECLARE total int := 0; BEGIN <<r>> FOR i IN REVERSE i..1 BY 2 LOOP total := total+r.i; END LOOP r; RETURN total+f.i; END$$', '00000', 'valid'),
    ('CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$DECLARE n int := 0; BEGIN <<again>> LOOP n := n + 1; LOOP CONTINUE again WHEN n < 3; EXIT again; END LOOP; END LOOP again; RETURN n; END$$', '00000', 'valid'),
    ('CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN <<again>> LOOP <<again>> LOOP EXIT again; END LOOP; RETURN 7; END LOOP; END$$', '00000', 'valid'),
    ('CREATE FUNCTION f() RETURNS int LANGUAGE plpgsql AS $$BEGIN <<again>> LOOP LOOP EXIT again; END LOOP; RETURN 7; END LOOP; END$$', '00000', 'exit-loop'),
    ('CREATE FUNCTION f(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN <<again>> LOOP CONTINUE again WHEN x > 1; RETURN 7; END LOOP; END$$', '00000', 'valid'),
    ('CREATE FUNCTION f() RETURNS void LANGUAGE plpgsql AS $$BEGIN LOOP CONTINUE missing; END LOOP; END$$', '42601', 'invalid'),
    ('CREATE FUNCTION f() RETURNS void LANGUAGE plpgsql AS $$BEGIN EXIT f; END$$', '00000', 'implicit-exit'),
    ("CREATE FUNCTION f(v int DEFAULT 2) RETURNS int LANGUAGE plpgsql AS 'BEGIN RETURN v; END'", '00000', 'valid'),
    ("DO 'DECLARE v int := 3; BEGIN CALL dflt.p(v); ASSERT v=5; END'", '3F000', None),
    ('DO $$BEGIN CALL v(0,1,2,3); END$$', '42883', None),
)


def pairs(binary):
    output = []
    for sql, _, _ in CASES:
        source = typed(binary, sql)
        rendered = typed(binary, source["canonical"])
        require(source["ast"] == rendered["ast"] and source["canonical"] == rendered["canonical"],
                ("different AST on rendering", sql))
        output.append((sql, source["canonical"]))
    require(fingerprint(output) == PAIRS, "changed PL probe inputs or renderings")
    return output


def check_static(sql, state, body_status, actual, explicit):
    # Only the argument-default example has a complete stored-block
    # derivation in the ordinary-role profile.
    action = bool(body_status) and "DEFAULT 2" in sql
    expected = "valid" if state == "00000" else "invalid"
    if state == "22023":
        setting = explicit["bodyLookup"]
        require(explicit["stage"] == "plpgsql-first-use" and setting["rule"] == "io-setting" and
                setting["priorDiagnostic"]["code"] == "guc.catalog" and not setting["caught"] and
                setting["before"] == setting["current"] == setting["onRollback"] == "1" and
                explicit["diagnostic"]["code"] == "postgresql.22023" and explicit["externalConditions"],
                (sql, explicit))
    elif not action:
        fact = explicit["standaloneRoutine"]
        require(fact["rule"] == ("pl-validator" if body_status else "first-utility")
                and explicit["externalConditions"] and explicit.get("outputRoutine") == actual.get("outputRoutine")
                and (state == "00000" or explicit["diagnostic"]["code"] == "postgresql." + state),
                (sql, explicit))
        if not body_status:
            require(fact["compiled"] and fact["operation"] == explicit["priorDiagnostic"]["code"]
                    and explicit["stage"] == "plpgsql-first-use"
                    and explicit.get("catalogUnchanged") == actual.get("catalogUnchanged"), explicit)
    require(explicit["status"] == expected and actual["status"] ==
            ("valid" if state == "00000" else "invalid"), (sql, actual, explicit))
    if state != "00000":
        require(actual["diagnostic"]["code"] == "postgresql." + state, (sql, actual))
    if body_status:
        require(actual["stage"] == "plpgsql-creation", ("registration erased body result", actual))
        if action:
            from check_plpgsql_creation_actions_cli import inspect_creation
            require(inspect_creation(explicit) == dict(name="f", args=[23], schema="public",
                                                       kind="f", result=23, set=False), (sql, explicit))
        else:
            require(explicit["priorDiagnostic"]["code"] == "plpgsql.creation_catalog", (sql, explicit))
        checked_body = actual["bodyAssurance"]
        snapshot = explicit["bodyAssurance"]
        if body_status in {"anonymous-return", "exit-loop", "implicit-exit"}:
            flow = checked_body["entryFlow"]
            reason = "plpgsql_block_exit" if body_status == "implicit-exit" else "routine_plpgsql_fallthrough"
            require(checked_body["status"] == snapshot["status"] == "invalid"
                    and checked_body["diagnostic"] == snapshot["diagnostic"]
                    and checked_body["diagnostic"]["code"] == "postgresql.2F005"
                    and flow == snapshot["entryFlow"] and flow["stage"] == "first-use"
                    and flow["rule"] == body_status and flow["unboundDiagnostic"]["code"] == reason,
                    (sql, checked_body, snapshot))
        else:
            require(checked_body["status"] == snapshot["status"] == body_status, ("unexpected body change", sql, actual))
    elif state == "00000":
        require(actual["catalogUnchanged"] == ("EXTENSION" in sql), ("wrong catalog effect", actual))


def check_cli(binary, pair, empty, state, body_status):
    for sql in pair:
        actual = typed(binary, sql)["static"]
        direct = assurance(binary, sql, "contract")
        checked = assurance(binary, sql, "checked")
        explicit = assurance(binary, sql, "contract", empty)
        if body_status:
            explicit = explicit["creationAssurance"] | {"bodyAssurance": explicit}
            require(direct.pop("creationAssurance") == {k:v for k,v in actual.items() if k != "bodyAssurance"}
                    and direct == actual["bodyAssurance"], ("lost separate creation result", sql))
            checked = checked["creationAssurance"]
        else:
            require(actual["inlineCompilation"]["status"] == "valid" and
                    {k:v for k,v in actual.items() if k != "inlineCompilation"} == direct, (sql, actual))
        check_static(sql, state, body_status, actual, explicit)
        require(checked["status"] == ("checked" if state == "00000" else "rejected") and
                checked.get("diagnostic") == actual.get("diagnostic"), ("tier mismatch", sql, checked))


def surrogate(sql, named):
    # Retain the original implicit outer block label, including EXIT f.
    # Redeclare only a fresh public function. Compile a DO body as a
    # no-argument void function to check its embedded raw SQL in isolation.
    if named:
        m = re.fullmatch(r'CREATE FUNCTION (?:(?:"public"|public)\.)?"?(\w+)"?(\(.*?\) RETURNS .*?) LANGUAGE plpgsql AS\s+(.+?)\s*;?',
                         sql, re.I | re.S)
        require(m, ("unsupported probe signature", sql))
        name, signature, literal = m.groups()
    else:
        m = re.fullmatch(r"DO (?:LANGUAGE plpgsql )?(.+?)\s*;?", sql, re.I | re.S)
        require(m, ("unsupported probe body", sql))
        name, signature, literal = "_sqlean_inline_probe", "() RETURNS void", m.group(1)
    # A new declaration in the isolated, otherwise empty public schema.
    return f'CREATE OR REPLACE FUNCTION public."{name}"{signature} LANGUAGE plpgsql AS {literal}', name


def registrations(conn, commands):
    import psycopg
    require(fingerprint(commands) == PAIRS, "unreviewed PL probe pair")
    for pair, (_, state, named) in zip(commands, CASES, strict=True):
        for sql in pair:
            ddl, name = surrogate(sql, named)
            require(ddl != sql, "expected generated declaration")
            status = "00000"
            try:
                with conn.transaction(force_rollback=True):
                    conn.execute(ddl)
                    rows = conn.execute("""
                        SELECT p.prokind, l.lanname, p.pronargdefaults, p.proretset
                        FROM pg_proc p JOIN pg_language l ON p.prolang=l.oid
                        WHERE p.pronamespace='public'::regnamespace AND p.proname=%s""", (name,)).fetchall()
                    require(rows == [("f","plpgsql",int("DEFAULT 2" in sql), "SETOF" in sql)], (sql, rows))
            except psycopg.Error as e:
                status = e.sqlstate
            require(status == (state if named else "00000"), ("validator result", sql, status))


def first_errors(conn):
    from audit_application_contracts import observe
    # Substitute a typed int4 literal for local v. The other inputs are
    # exactly the declared stock namespaces and catalog facts.
    for sql, state in (("CALL ptest10(c=>3,a=>0,b=>8)", "42883"), ("CALL dflt.p(0)", "3F000"),
                       ("CALL v(0,1,2,3)", "42883"), ("SELECT * FROM data", "42P01"),
                       ("SELECT * FROM public.data", "42P01")):
        obs = observe(conn, sql, {})
        require(obs == {"status": "prepare_error", "sqlstate": state}, (sql, obs))
    facts = conn.execute("""
        SELECT current_schema(), current_setting('check_function_bodies'),
            (SELECT max_val FROM pg_settings WHERE name='effective_io_concurrency'),
            (SELECT extversion FROM pg_extension WHERE extname='plpgsql'),
            NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)""").fetchone()
    require(facts == ("public","on","1000","1.0",True), ("fresh control premises", facts))


def native(args, commands):
    import psycopg
    with connection(args) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user="sqlean_test",
            dbname="postgres", autocommit=True) as conn:
        require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
        first_errors(conn)
        registrations(conn, commands)
        first_errors(conn)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    commands = pairs(args.binary)
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for pair, (_, state, named) in zip(commands, CASES, strict=True):
            check_cli(args.binary, pair, empty, state, named)
    native(args, commands)
    print("Stock PL utility and validator checks passed for 23 commands in both forms.")


if __name__ == "__main__":
    main()
