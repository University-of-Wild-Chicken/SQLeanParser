#!/usr/bin/env python3
"""Exercise labeled PL/pgSQL block scope and EXIT routing on PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_assurance_cli import invoke
from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_query_cli import function, report
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    with connection(ap.parse_args()) as pg, tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        path.write_text('{"tables":[]}')
        sources = {i: sql for i, _, sql in statements(SOURCE.read_text())}
        for sql in (sources[558], canonical(sources[558])):
            report(path, sql)
            p = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=1"],
                               input="BEGIN;" + sql + ";SELECT pl_qual_names(9);ROLLBACK",
                               capture_output=True, text=True, timeout=20)
            assert p.returncode == 0, p.stderr
            assert [s.split("NOTICE:  ")[1] for s in p.stderr.splitlines() if s.startswith("NOTICE:")] == [
                "param1 = 2", "pl_qual_names.param1 = 9", "outerblock.param1 = 1", "innerblock.param1 = 2"], p.stderr
        pairs = [
            ("<<b>> DECLARE x int:=3; y int:=b.x+1; BEGIN <<inner_b>> DECLARE x int:=8; "
             "BEGIN b.x:=inner_b.x+y; EXIT b; END; RETURN 99; END b", "invalid", "postgresql.2F005", "2F005"),
            ("DECLARE x int:=1; BEGIN <<b>> DECLARE x int:=3; y int:=b.x+1; BEGIN "
             "<<inner_b>> DECLARE x int:=8; BEGIN b.x:=inner_b.x+y; ASSERT b.x=12; END; EXIT b WHEN y=4; "
             "RETURN 99; END b; RETURN x; END", "valid", None, "1"),
            ("BEGIN <<b>> BEGIN LOOP EXIT b; END LOOP; RETURN 1; END; RETURN 9; END", "valid", None, "9"),
            ("DECLARE a int:=0; BEGIN FOR i IN 1..3 LOOP <<b>> BEGIN EXIT WHEN i=3; "
             "a:=a+1; END; END LOOP; RETURN a; END", "valid", None, "2"),
            ("<<b>> DECLARE a int:=3; BEGIN RAISE EXCEPTION 'stop'; EXCEPTION WHEN others THEN RETURN b.a; END b",
             "valid", None, "3"),
            ("<<b>> DECLARE x CONSTANT int:=4; BEGIN b.x:=5; RETURN x; END", "invalid", "plpgsql_constant", "22005"),
            ("<<b>> BEGIN CONTINUE b; RETURN 1; END", "invalid", "plpgsql_loop_target", "42601"),
            ("<<b>> BEGIN EXIT; RETURN 1; END", "invalid", "plpgsql_loop_target", "42601"),
            ("<<b>> DECLARE x int:=4; BEGIN <<b>> DECLARE y int:=5; BEGIN RETURN b.x; END; END",
             "valid", None, "4"),
        ]
        for body, status, code, expected in pairs:
            src = function("", "integer", body)
            for sql in (src, canonical(src)):
                result = report(path, sql, status, code)
                if expected == "4":
                    assert result["controlRule"] == "qualified-local" and result["returnedInteger"] == 4
                text = "BEGIN;" + sql + ";SELECT f();ROLLBACK"
                if len(expected) == 5:
                    native(pg, text, expected)
                else:
                    assert native(pg, text) == expected, (src, expected)
        bad = "DO $$<<b>> BEGIN NULL; END wrong;$$"
        for form in (bad, canonical(bad)):
            parsed = invoke(["--postgres-typed"], stdin=form)
            stmt, = json.loads(parsed.stdout)["statements"]
            assert "doOptions" in stmt["ast"] and stmt["static"]["diagnostic"]["code"] == "postgresql.42601"
            native(pg, form, "42601")
        # Source 90 includes a three-part label.record.field reference. The stock
        # body validator can CREATE it before tables or callees are installed.
        for sql in (sources[90], canonical(sources[90])):
            native(pg, "BEGIN;" + sql + ";ROLLBACK")
        print(f"Passed two exact upstream labeled sources, {len(pairs)} scope/control-flow pairs, and an END label mismatch on PostgreSQL {native(pg,'SHOW server_version_num')}.")


if __name__ == "__main__":
    main()
