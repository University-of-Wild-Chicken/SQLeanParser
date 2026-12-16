#!/usr/bin/env python3
"""Check static block typing and native execution independently on PostgreSQL 16."""
import argparse
import json
from dataclasses import dataclass

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection, run, sql_literal
from check_postgresql_grammar_cli import require, strict_json


@dataclass(frozen=True)
class Case:
    sql: str
    status: str = "valid"
    sqlstate: str = "00000"
    asserts_enabled: bool = True


def block(body):
    return "DO LANGUAGE plpgsql $body$BEGIN " + body + " END;$body$;"


def source_cases():
    expected = {759: ("invalid", "42804", True), 851: ("valid", "00000", True),
                852: ("valid", "P0004", True), 853: ("valid", "P0004", True),
                855: ("valid", "00000", False)}
    rows = []
    for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row["grammar_family"] == "DoStmt" and row["source_file"] == "src/test/regress/sql/plpgsql.sql":
            index = int(row["id"].split("-")[-1])
            if index in expected:
                rows.append(Case(row["sql"], *expected[index]))
    require(len(rows) == len(expected), "missing unchanged PL/pgSQL source")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    cases = [
        Case(block("")),
        Case(block("ASSERT NOT found; PERFORM 37; ASSERT found;")),
        Case(block("IF found THEN ASSERT false; ELSE BEGIN ASSERT true; END; END IF;")),
        Case(block("RETURN; ASSERT false;")),
        Case(block("RAISE NOTICE '100%% done'; RAISE WARNING 'v=%', 3;")),
        Case(block("RAISE DEBUG '%', found; RAISE LOG '%%%!', NULL;")),
        Case(block("RAISE INFO 'foo''s flag is %', found;")),
        Case(block("RAISE EXCEPTION 'expected %', 1;"), sqlstate="P0001"),
        Case(block("RAISE 'default level';"), sqlstate="P0001"),
        Case(block("RAISE NOTICE '%%', 1;"), "invalid", "42601"),
        Case(block("IF false THEN RAISE NOTICE 'missing %'; END IF;"), "invalid", "42601"),
        Case(block("<<again>> LOOP CONTINUE again WHEN found; EXIT; END LOOP again; ASSERT NOT found;")),
        Case(block("WHILE found LOOP ASSERT false; END LOOP; IF found THEN ASSERT false; ELSIF NOT found "
                   "THEN NULL; ELSE ASSERT false; END IF;")),
        Case(block("EXIT;"), "invalid", "42601"),
        Case(block("LOOP CONTINUE missing; END LOOP;"), "invalid", "42601"),
        Case(block("ASSERT false, 'literal ''message''';"), sqlstate="P0004"),
        Case(block("PERFORM 10 / 0;"), sqlstate="22012"),
        Case(block("IF false THEN PERFORM 10 / 0; END IF;")),
        Case(block("PERFORM 1 + true;"), "invalid", "42883"),
        Case(block("IF false THEN PERFORM 1 + true; END IF;"), "invalid"),
        Case(block("IF 'true' THEN NULL; END IF;")),
        Case(block("PERFORM $1;"), "invalid", "42P02"),
        Case(block("PERFORM $0;"), "invalid", "42P02"),
        Case(block("PERFORM $1 + 2;"), "invalid", "42P02"),
        Case(block("PERFORM 1 WHERE 1;"), "invalid", "42804"),
        Case('DO $$DECLARE "$1" int := 5; BEGIN ASSERT $1 = 5; END$$'),
        Case('DO $$DECLARE "$0" int := 7; BEGIN ASSERT $0 = 7; END$$'),
        Case(block("ASSERT 0;"), sqlstate="P0004"),
        Case(block("ASSERT 'no';"), sqlstate="P0004"),
        Case(block("ASSERT 'no';"), asserts_enabled=False),
        Case(block("ASSERT 'o';"), "invalid", "22P02"),
        Case(block("ASSERT 'o';"), "invalid", "00000", False),
        Case(block("ASSERT ' t ';")),
        Case(block("ASSERT 1;")),
        Case(block("IF false THEN PERFORM $3; END IF;"), "invalid"),
        Case("DO 'BEGIN /* ignored ; */ ASSERT TRUE; END' LANGUAGE plpgsql;"),
        Case("DO LANGUAGE 'plpgsql' $x$BEGIN ASSERT TRUE; END$x$"),
        Case("DO E'BEGIN\\n PERFORM 1;\\nEND';"),
        *source_cases(),
    ]
    for template in ["IF {} THEN NULL; END IF;", "WHILE {} LOOP EXIT; END LOOP;",
                     "LOOP EXIT WHEN {}; EXIT; END LOOP;", "LOOP CONTINUE WHEN {}; EXIT; END LOOP;",
                     "CASE WHEN {} THEN NULL; ELSE NULL; END CASE;"]:
        for operand in ["'yes'", "'o'", "' FALSE '", "'nope'", "'1'", "'ON'", "'of'", "0", "1", "2", "NULL", "$1"]:
            if "CONTINUE" in template and operand not in ("' FALSE '", "'of'", "0", "NULL", "'o'", "'nope'", "2", "$1"):
                continue
            state = "42P02" if operand == "$1" else "22P02" if operand in ("'o'", "'nope'", "2") else "00000"
            cases.append(Case(block(template.format(operand)), "valid" if state == "00000" else "invalid", state))
    with connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version_num"]).stdout.strip()
        require(160000 <= int(version) < 170000, "PostgreSQL 16 required")
        # ASSERT_FAILURE is deliberately outside the PL/pgSQL OTHERS class.
        commands = ["CREATE FUNCTION pg_temp.observe(cmd text) RETURNS text LANGUAGE plpgsql AS $$ "
                    "BEGIN EXECUTE cmd; RETURN '00000'; EXCEPTION WHEN assert_failure OR OTHERS THEN RETURN SQLSTATE; END $$;"]
        expected = []
        for case in cases:
            proc = invoke(["--assurance", "contract"], stdin=case.sql)
            report = strict_json(proc.stdout)
            require((proc.returncode, report["status"], report["profile"]) ==
                    (EXIT_CODES[case.status], case.status, "sqlean-pg16-plpgsql-block-v0.1"), (case, report))
            if case.sqlstate in ("42P02", "22P02"):
                require(report["diagnostic"]["code"] == "postgresql." + case.sqlstate, (case, report))
            forms = [case.sql]
            if case.status == "valid":
                require(report["outputColumns"] == [] and report["evidence"] == "declarative-derivation", report)
                rendered = invoke(["--postgres"], stdin=case.sql)
                require(rendered.returncode == 0, rendered.stderr)
                forms.append(rendered.stdout.strip())
                again = invoke(["--assurance", "contract"], stdin=forms[-1])
                require(again.returncode == 0 and strict_json(again.stdout) == report, (forms, again.stderr))
            commands.append("SET plpgsql.check_asserts = " + ("on;" if case.asserts_enabled else "off;"))
            for sql in forms:
                commands.append("SELECT pg_temp.observe(" + sql_literal(sql) + ");")
                expected.append(case.sqlstate)
        proc = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(commands))
        require(proc.stdout.splitlines() == expected, (proc.stdout.splitlines(), expected))
        print(f"PASS: {len(cases)} PL/pgSQL static reports (5 unchanged sources), "
              f"{len(expected)} PostgreSQL {version} SQLSTATE observations")


if __name__ == "__main__":
    main()
