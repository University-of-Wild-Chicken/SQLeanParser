#!/usr/bin/env python3
"""Check typed expression and PL/pgSQL literal values against PG16 in UTF-8."""
import argparse
import hashlib
import subprocess

from check_assurance_cli import invoke
from check_plpgsql_body_corpus import SOURCE, SOURCE_SHA256, statements
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native

CASES = [
    ("'plain '' text'", "plain ' text"),
    (r"'a\b'", r"a\b"),
    ("'line1' -- comment\n  'line2'", "line1line2"),
    (r"E'\xC3\xA9'", "é"),
    (r"E'\uD83D\uDE03'", "😃"),
    (r"E'\141'"+"\n"+r"'\142'", "ab"),
    (r"E'C:\\one\ttwo'", "C:\\one\ttwo"),
    ("$$a ' \\ $Tag$; -- hi$$", "a ' \\ $Tag$; -- hi"),
    ("$Tag$a$tag$ and $$ are data$Tag$", "a$tag$ and $$ are data"),
    ("$é9$π$é9$", "π"),
    (r"U&'a\0062'", "ab"),
    ("U&'!+01F603!'"+ "\n" +"'0061' /* gap */ UESCAPE '!'", "😃a"),
    ("U&'!!value' UESCAPE E'!'", "!value"),
]
BAD = [r"E'\000'", r"E'\xC3'", r"E'\uDE03'", r"E'\uD83D'", "U&'x' UESCAPE 'A'",
       "U&'x' UESCAPE 'π'", "U&'x' UESCAPE '!!'", "$tag$unterminated", "'a' /*opaque*/ '\nb'"]


def wrapped(literal):
    return "CREATE FUNCTION literal_f() RETURNS text LANGUAGE plpgsql AS $outer$ BEGIN RETURN " + literal + "; END $outer$"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    with connection(parser.parse_args()) as pg:
        version = int(native(pg, "SHOW server_version_num"))
        assert version // 10000 == 16 and native(pg, "SHOW server_encoding") == "UTF8"
        def hex_output(sql):
            return native(pg, "SET standard_conforming_strings=on; "+sql)
        for literal, expected in CASES:
            expected = expected.encode().hex()
            sql = "SELECT " + literal
            for raw in (sql, canonical(sql)):
                assert invoke(["--assurance","contract"], stdin=raw).returncode == 0, raw
                assert hex_output("SELECT encode(convert_to(v,'UTF8'),'hex') FROM ("+raw+") q(v)") == expected
            routine = wrapped(literal)
            for raw in (routine, canonical(routine)):
                assert invoke(["--assurance","contract"], stdin=raw).returncode == 0, raw
                assert hex_output("BEGIN;"+raw+";SELECT encode(convert_to(literal_f(),'UTF8'),'hex');ROLLBACK") == expected
        for literal in BAD:
            sql = "SELECT "+literal
            assert invoke(["--postgres"], stdin=sql).returncode != 0, sql
            # The server reports its own lexer/parser diagnostics for the source.
            bad = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=1"],input=sql,text=True,capture_output=True)
            assert bad.returncode and "ERROR:" in bad.stderr, (sql,bad)
        source = SOURCE.read_bytes()
        assert hashlib.sha256(source).hexdigest() == SOURCE_SHA256
        pinned = {idx: sql for idx,_,sql in statements(source.decode())}
        for idx, setting in [(751,"off"),(756,"on")]:
            routine = pinned[idx]
            # E-prefixed input has the same native bytes in both upstream settings.
            value = native(pg, "BEGIN; SET standard_conforming_strings="+setting+";"+routine+
                           ";SELECT encode(convert_to(strtest(),'UTF8'),'hex');ROLLBACK")
            rewritten = canonical(routine)
            canonical_value = hex_output("BEGIN;"+rewritten+";SELECT encode(convert_to(strtest(),'UTF8'),'hex');ROLLBACK")
            assert value == canonical_value == "666f6f5c6261722162617a", (idx,value,canonical_value)
        print(f"Passed {len(CASES)} original/canonical SELECT and PL value pairs, {len(BAD)} rejected strings and two upstream functions on PostgreSQL {version}.")


if __name__ == "__main__":
    main()
