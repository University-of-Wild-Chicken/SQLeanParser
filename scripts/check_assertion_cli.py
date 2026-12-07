#!/usr/bin/env python3
"""Check PostgreSQL's unconditional CREATE ASSERTION rejection and earlier attribute errors."""
import argparse
from collections import Counter
import json

from check_assurance_cli import invoke
from check_postgresql_cli import ROOT, connection, run, sql_literal
from check_postgresql_grammar_cli import require, strict_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    cases = [
        ("a CHECK (true)", "0A000"), ("s.a CHECK (undefined_column)", "0A000"),
        ('"λ".a CHECK (3) NOT VALID NO INHERIT', "0A000"),
        ("a CHECK (NULL) DEFERRABLE INITIALLY DEFERRED DEFERRABLE", "0A000"),
        ("a CHECK (true) NOT DEFERRABLE INITIALLY IMMEDIATE", "0A000"),
        ("a CHECK (true) NOT DEFERRABLE DEFERRABLE", "42601"),
        ("a CHECK (true) INITIALLY IMMEDIATE INITIALLY DEFERRED", "42601"),
        ("a CHECK (true) NOT DEFERRABLE INITIALLY DEFERRED", "42601"),
    ]
    sql_cases = []
    for body, code in cases:
        sql = "CREATE ASSERTION " + body
        parsed = invoke(["--assurance", "syntax"], stdin=sql)
        checked = invoke(["--assurance", "contract"], stdin=sql)
        result = strict_json(checked.stdout)
        require(parsed.returncode == 0 and strict_json(parsed.stdout)["status"] == "parsed", sql)
        require(checked.returncode == 1 and (result["profile"], result["status"], result["diagnostic"]["code"])
                == ("sqlean-pg16-create-assertion-v0.1", "invalid", "postgresql." + code), (sql, result))
        rendered = invoke(["--postgres"], stdin=sql)
        require(rendered.returncode == 0, sql)
        sql_cases.extend([(sql, code), (rendered.stdout.strip(), code)])
    fixtures = ROOT / "fixtures/postgresql_grammar/synthetic.json"
    raw = [r["sql"] for r in json.loads(fixtures.read_bytes()) if r["grammar_family"] == "CreateAssertionStmt"]
    require(len(raw) == len(set(raw)) == 50, "grammar witness population changed")
    supported = []
    grammar_rejections = []
    for sql in raw:
        parsed = invoke(["--assurance","syntax"],stdin=sql)
        if parsed.returncode:
            require(parsed.returncode == 1 and parsed.stderr.startswith("parse error:"), (sql,parsed))
            grammar_rejections.append(sql)
            continue
        rendered = invoke(["--postgres"],stdin=sql)
        require(rendered.returncode == 0, (sql,rendered.stderr))
        for spelling in (sql,rendered.stdout.strip()):
            checked = invoke(["--assurance","contract"],stdin=spelling)
            result = strict_json(checked.stdout)
            require(checked.returncode == 1 and result["profile"] == "sqlean-pg16-create-assertion-v0.1"
                    and result["status"] == "invalid", (spelling,result))
            code = result["diagnostic"]["code"]
            require(code in {"postgresql.0A000","postgresql.42601"}, (spelling,result))
            supported.append((spelling,code.removeprefix("postgresql.")))
    require(len(supported) == 98, ("expected 49 paired generated assertions", len(supported)))
    require(len(grammar_rejections) == 1 and "ROW ( ) OVERLAPS ROW ( )" in grammar_rejections[0], grammar_rejections)
    sql_cases.extend(supported)
    with connection(args) as psql:
        version = int(run([*psql, "-XAtc", "SHOW server_version_num"]).stdout)
        require(160000 <= version < 170000, "PostgreSQL 16 required")
        queries = ["CREATE FUNCTION pg_temp.observed(sql text) RETURNS text LANGUAGE plpgsql AS "
                   "$$ BEGIN EXECUTE sql; RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;"]
        for sql in [s for s, _ in sql_cases] + raw:
            queries.append("SELECT pg_temp.observed(" + sql_literal(sql) + ");")
        native = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(queries)).stdout.splitlines()
        expected = [code for _, code in sql_cases]
        require(native[:len(expected)] == expected, (native, expected))
        observed = native[len(expected):]
        require(observed[raw.index(grammar_rejections[0])] == "42601", grammar_rejections)
        require(len(observed) == len(raw) and "00000" not in observed, observed)
        print(f"PASS: {len(cases)} authored and {len(supported)//2} generated typed rejections, "
              f"{len(expected)} original/canonical SQLSTATE comparisons, "
              f"50 grammar witnesses rejected by PostgreSQL {version} {dict(Counter(observed))}")


if __name__ == "__main__":
    main()
