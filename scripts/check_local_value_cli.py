#!/usr/bin/env python3
"""Check SQL literal result assignment and PL/pgSQL local first-use judgments.

Only reviewed statements go to an isolated PostgreSQL 16.15 server.
Each transaction is rolled back. SQL declarations are never invoked.
The eight pure PL functions have separate registration and call probes.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import BASIC_SCHEMA, EXE
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_initial_definitions_cli import typed as explicit
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_procedure_call_cli import native


REVIEWED = "d731f1d25cac361c62d6ff2583936f663a0bd9c2f98981c75ff08fa3ad507893"
# The fourth field of SQL cases is the projected source and destination.
CASES = [
    ("CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'SELECT false'",
     '42P13', 'scalar-result', ('boolean', 'integer')),
    ('CREATE FUNCTION f() RETURNS int LANGUAGE sql RETURN NULL',
     '42P13', 'scalar-result', ('text', 'integer')),
    ('CREATE PROCEDURE f(OUT n int) LANGUAGE sql AS $$SELECT true$$',
     '42P13', 'procedure-output', ('boolean', 'integer')),
    ('DO $pl$DECLARE x int NOT NULL := 2; BEGIN SELECT 4 INTO x WHERE false; END$pl$;',
     '22004', 'empty-into', None),
    ('DO $pl$BEGIN FOR i IN 1..2 BY false LOOP NULL; END LOOP; END$pl$;',
     '22P02', 'loop-step-input', None),
    ('DO $pl$DECLARE x INT; BEGIN x := FALSE; END$pl$;',
     '22P02', 'assignment-input', None),
    ('DO $pl$DECLARE x INT DEFAULT 1; y INT NOT NULL := x; BEGIN ASSERT y = 1; END$pl$;',
     '00000', 'initialized-local', None),
    ("CREATE FUNCTION bad_lit() RETURNS int LANGUAGE SQL AS 'SELECT true'",
     '42P13', 'scalar-result', ('boolean', 'integer')),
    ('CREATE FUNCTION bad_lit() RETURNS int LANGUAGE SQL AS $$SELECT NULL$$',
     '42P13', 'scalar-result', ('text', 'integer')),
    ('CREATE FUNCTION bad_lit() RETURNS int LANGUAGE SQL RETURN FALSE',
     '42P13', 'scalar-result', ('boolean', 'integer')),
    ('CREATE FUNCTION bad_lit() RETURNS boolean LANGUAGE SQL RETURN 1',
     '42P13', 'scalar-result', ('integer', 'boolean')),
    ('CREATE FUNCTION bad_lit() RETURNS int LANGUAGE SQL BEGIN ATOMIC SELECT FALSE; END',
     '42P13', 'scalar-result', ('boolean', 'integer')),
    ('CREATE PROCEDURE bad_lit(OUT result int) LANGUAGE SQL AS $$SELECT FALSE$$',
     '42P13', 'procedure-output', ('boolean', 'integer')),
    ('CREATE PROCEDURE bad_lit(OUT result boolean) LANGUAGE SQL AS $$SELECT 7$$',
     '42P13', 'procedure-output', ('integer', 'boolean')),
    ('DO $$DECLARE n int NOT NULL := 7; BEGIN SELECT 1 INTO n WHERE 1=0; END$$;',
     '22004', 'empty-into', None),
    ('DO $$DECLARE n int NOT NULL := 7; BEGIN SELECT 1 INTO n WHERE false; END$$;',
     '22004', 'empty-into', None),
    ('DO $$DECLARE a INT DEFAULT 23; b INT NOT NULL := a; c INT NOT NULL := b; BEGIN ASSERT c = a; END$$;',
     '00000', 'initialized-local', None),
    ('DO $$DECLARE a INT DEFAULT 23; b INT NOT NULL := a; BEGIN ASSERT b = 23; END$$;',
     '00000', 'initialized-local', None),
    ('DO $$DECLARE n INT DEFAULT 8; BEGIN n := TRUE; END$$;',
     '22P02', 'assignment-input', None),
    ('DO $$BEGIN FOR j IN REVERSE 6..4 BY TRUE LOOP NULL; END LOOP; END$$;',
     '22P02', 'loop-step-input', None),
    ('DO $$DECLARE n INT NOT NULL DEFAULT 5; BEGIN SELECT 1 INTO STRICT n WHERE FALSE; END$$;',
     'P0002', None, None),
    ('DO $$DECLARE n INT; BEGIN n := TRUE::int; END$$;',
     '00000', None, None),
]


# Only these pure scalar/array PL helpers are ever called. Their creation
# succeeds in all cases, including the six with first-use input errors.
FUNCTION_SHA = "8a4ec546b04e3d2710a1cb108375f03a3fd3fad1e4a85e65bd8fd51e5aa36d47"
FUNCTIONS = [
    ("CREATE FUNCTION f() RETURNS integer LANGUAGE plpgsql AS $$DECLARE a text[] := 'bad'; BEGIN RETURN 1; END$$",
     '22P02', 'array-initializer'),
    ('CREATE FUNCTION f() RETURNS boolean LANGUAGE plpgsql AS $$BEGIN RETURN 2; END$$',
     '22P02', 'boolean-return'),
    ('CREATE FUNCTION f() RETURNS integer[] LANGUAGE plpgsql AS $$DECLARE a int[] := ARRAY[1,2,3]; BEGIN a[true] := 1; RETURN a; END$$',
     '42804', 'array-subscript'),
    ("CREATE FUNCTION f() RETURNS integer LANGUAGE plpgsql AS $$DECLARE ar text[] DEFAULT 'not_braced'; BEGIN RETURN 9; END$$",
     '22P02', 'array-initializer'),
    ('CREATE FUNCTION f() RETURNS boolean LANGUAGE plpgsql AS $$BEGIN RETURN 11; END$$',
     '22P02', 'boolean-return'),
    ('CREATE FUNCTION f() RETURNS integer[] LANGUAGE plpgsql AS $$DECLARE ar int[] DEFAULT ARRAY[7]; BEGIN ar[false] := 3; RETURN ar; END$$',
     '42804', 'array-subscript'),
    ('CREATE FUNCTION f() RETURNS boolean LANGUAGE plpgsql AS $$BEGIN RETURN 0; END$$',
     '00000', None),
    ('CREATE FUNCTION f() RETURNS integer[] LANGUAGE plpgsql AS $$DECLARE ar int[] := ARRAY[7]; BEGIN ar[1] := 3; RETURN ar; END$$',
     '00000', None),
]


def functions(binary):
    pairs = []
    for sql, code, _ in FUNCTIONS:
        item = typed(binary, sql)
        rendered = item["canonical"]
        printed = typed(binary, rendered)
        require(printed["canonical"] == rendered and item["ast"] == printed["ast"], sql)
        pairs.append([sql, rendered, code])
    require(len(pairs) == 8 and fingerprint(pairs) == FUNCTION_SHA, "unreviewed PL helper")
    return pairs


def check_function(binary, text, path, state, rule):
    result = typed(binary, text)["static"] if path is None else explicit(binary, text, path)[0]
    bare = path is not None and json.loads(path.read_text()) == {"tables": []}
    require(result["status"] == ("valid" if path is None or bare else "unsupported"), result)
    if bare:
        from check_plpgsql_creation_actions_cli import inspect_creation
        proc = typed(binary, text)["static"]["outputRoutine"]
        require(inspect_creation(result) == dict(name="f", args=[], schema="public", kind="f",
                                                 result=proc["result"], set=False), result)
    for body, accepted, refused in [(result["bodyAssurance"], "valid", "invalid"),
                                    (assurance(binary, text, "contract", path), "valid", "invalid"),
                                    (assurance(binary, text, "checked", path), "checked", "rejected")]:
        require(body["stage"] == "plpgsql-body", body)
        if "creationAssurance" in body:
            require(body["creationAssurance"]["status"] == (accepted if path is None or bare else "unsupported"), body)
            if bare:
                require(body["creationAssurance"]["staticContract"] == result["staticContract"], body)
        if state == "00000":
            require(body["status"] == accepted and "localValueRule" not in body, body)
        else:
            require(body["status"] == refused and body["diagnostic"]["code"] == "postgresql." + state and
                    body["localValueRule"] == rule and body["externalConditions"], body)


def reviewed(binary):
    pairs = []
    for source, state, _, _ in CASES:
        parsed = typed(binary, source)
        rendered = parsed["canonical"]
        other = typed(binary, rendered)
        require(parsed["ast"] == other["ast"] and other["canonical"] == rendered, source)
        pairs.append([source, rendered, state])
    require(len(pairs) == 22 and fingerprint(pairs) == REVIEWED, "unreviewed statement pair")
    return pairs


def validate_native(args, pairs, calls):
    with connection(args) as server:
        require(native(server, "SHOW server_version_num") == "160015", "PostgreSQL 16.15 required")
        # No implicit or assignment cast supplies any of these directions.
        require(native(server, """
            SELECT count(*) FROM pg_catalog.pg_cast WHERE
            ((castsource=16 AND casttarget=23) OR (castsource=23 AND casttarget=16) OR
             (castsource=25 AND casttarget IN (16,23))) AND castcontext IN ('a','i')
        """) == "0", "stock assignment casts changed")
        for source, rendered, state in pairs:
            for text in (source, rendered):
                block = ("BEGIN; SET LOCAL check_function_bodies=on; SET LOCAL statement_timeout=2000;\n" +
                         text.rstrip(";") + ";\nROLLBACK;")
                native(server, block, None if state == "00000" else state)

        for source, rendered, state in calls:
            for text in (source, rendered):
                begin = ("BEGIN; SET LOCAL check_function_bodies=on; SET LOCAL statement_timeout=2000;\n" +
                         text.rstrip(";") + ";\n")
                native(server, begin + "ROLLBACK;")
                result = native(server, begin + "SELECT public.f(); ROLLBACK;", None if state == "00000" else state)
                if state == "00000":
                    require(result == ("{3}" if "ARRAY[" in source else "f"), (text, result))


def check_result(binary, text, path, state, rule, types):
    parsed = typed(binary, text)["static"] if path is None else explicit(binary, text, path)[0]
    if types is None:
        require(parsed["inlineCompilation"]["status"] == "valid", (text, parsed))
    for report, valid, invalid in [(parsed, "valid", "invalid"),
                                   (assurance(binary, text, "contract", path), "valid", "invalid"),
                                   (assurance(binary, text, "checked", path), "checked", "rejected")]:
        if rule is None:
            # STRICT cardinality depends on execution and remains outside
            # the local non-strict INTO judgment. Explicit casts work too.
            require(report["status"] == valid and "localValueRule" not in report, (text, report))
            continue
        expected = valid if state == "00000" else invalid
        require(report["status"] == expected, (text, path, report))
        if state != "00000":
            require(report["diagnostic"]["code"] == "postgresql." + state, report)
        if types is None:
            require(report["stage"] == "plpgsql-body" and report["externalConditions"] and
                    report["localValueRule"] == rule, report)
            if state == "00000":
                require(report["catalogUnchanged"] and report["outputColumns"] == [], report)
        elif path is not None or rule == "procedure-output":
            # Existing initial-catalog derivations retain their own evidence.
            require(report["stage"] == "sql-body" and report["externalConditions"] and
                    report["assignmentTarget"] == rule and
                    (report["projectedType"], report["destinationType"]) == types, report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    pairs = reviewed(args.binary)
    calls = functions(args.binary)
    validate_native(args, pairs, calls)
    with TemporaryDirectory() as temp:
        empty = Path(temp) / "plain.json"
        empty.write_text('{"tables":[]}')
        extra = Path(temp) / "settings.json"
        extra.write_text(json.dumps({"tables": [], "plpgsqlStrictMultiAssignment": True}))
        for (source, rendered, state), (_, _, rule, types) in zip(pairs, CASES, strict=True):
            for text in (source, rendered):
                for path in (None, empty, BASIC_SCHEMA):
                    check_result(args.binary, text, path, state, rule, types)
                if rule:
                    prior = explicit(args.binary, text, extra)[0]
                    require(prior["status"] == "unsupported" and "localValueRule" not in prior and
                            "assignmentTarget" not in prior, (text, prior))
        for (source, rendered, state), (_, _, rule) in zip(calls, FUNCTIONS, strict=True):
            for text in (source, rendered):
                for path in (None, empty, BASIC_SCHEMA):
                    check_function(args.binary, text, path, state, rule)
                if rule:
                    body = explicit(args.binary, text, extra)[0]["bodyAssurance"]
                    require(body["status"] == "unsupported" and "localValueRule" not in body, body)
    print("Verified 22 literal and block pairs plus eight PL function pairs on PostgreSQL 16.15")


if __name__ == "__main__":
    main()
