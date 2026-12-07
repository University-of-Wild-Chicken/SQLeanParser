#!/usr/bin/env python3
"""Check written CALL argument order, defaults and OUT positions against PostgreSQL 16."""
import argparse
import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native

FIXTURES = ROOT / "fixtures"
SOURCE = FIXTURES / "statement_families/sources/postgres/src/test/regress/sql/create_procedure.sql"


def sqlstate(pg, sql):
    proc = subprocess.run([*pg, "-XqAt", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose"],
                          input="BEGIN; " + sql.rstrip().rstrip(";") + "; ROLLBACK;",
                          capture_output=True, text=True)
    if not proc.returncode:
        return "00000"
    match = re.search(r"ERROR:\s+([0-9A-Z]{5}):", proc.stderr)
    assert match, (sql, proc.stderr)
    return match.group(1)


def check(sql, path, status, code=None, names=None, params=None):
    for tier, expected in (("contract", status), ("checked", {"valid": "checked", "invalid": "rejected"}[status])):
        args = ["--assurance", tier, "--schema", str(path)]
        if params:
            args += ["--param-types", params]
        p = invoke(args, stdin=sql)
        out = json.loads(p.stdout)
        assert (p.returncode, out["status"]) == (EXIT_CODES[expected], expected), (sql, out)
        if code:
            assert out["diagnostic"]["code"] == code, (sql, out)
        if names is not None:
            assert [c["name"] for c in out["outputColumns"]] == names, (sql, out)


def body_source(name):
    text = SOURCE.read_text()
    start = re.search(r"CREATE (?:OR REPLACE )?PROCEDURE " + name + r"\(", text, re.I).start()
    end = text.index("$$;", text.index("$$", start) + 2) + 2
    return re.sub(r"(PROCEDURE )" + name, r"\1public." + name, text[start:end], count=1, flags=re.I)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    rows = (json.loads(line) for line in (FIXTURES / "statement_families/concrete.jsonl").read_text().splitlines())
    originals = [r for r in rows if r["grammar_family"] == "CallStmt"]
    generated = [r for r in json.loads((FIXTURES / "postgresql_grammar/synthetic.json").read_text())
                 if r["grammar_family"] == "CallStmt"]
    assert len(originals) == 45 and len(generated) == 50
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as tmp:
        assert native(pg, "SHOW server_version_num") == "160015"
        path = Path(tmp) / "registry.json"
        empty = {"searchPath": ["public"], "definitions": []}
        path.write_text(json.dumps({"tables": [], "routineRegistry": empty}))
        rejected = 0
        for r in originals + generated:
            sql = r["sql"]
            if "raw_sql" in r:
                assert r["raw_sql"] == sql
            state = sqlstate(pg, sql)
            if " . *" in sql:
                assert state == "42601" and invoke(["--postgres"], stdin=sql).returncode == 1, r["id"]
                rejected += 1
                continue
            rendered = canonical(sql)
            assert canonical(rendered) == rendered and sqlstate(pg, rendered) == state, r["id"]
            if r in generated:
                # Every function/procedure name in this population is absent from the registry.
                code = {"42601": "postgresql.42601", "42883": "call_missing"}[state]
                for form in (sql, rendered):
                    check(form, path, "invalid", code)
        assert rejected == 2
        definitions = [body_source("ptest5"), body_source("ptest10"),
                       "CREATE PROCEDURE public.insert_data(a integer,b integer) LANGUAGE SQL "
                       "AS $$ INSERT INTO public.cp_test VALUES (a, CAST(b AS text)) $$",
                       "CREATE PROCEDURE public.nop() LANGUAGE SQL AS $$SELECT 1$$"]
        tables = [{"name": "cp_test", "schema": "public", "exposeUnqualified": True,
                   "columns": [{"name": "a", "type": "int"}, {"name": "b", "type": "text"}]}]
        path.write_text(json.dumps({"tables": tables, "routineRegistry": {**empty, "definitions": definitions}}))
        native(pg, "CREATE TABLE public.cp_test(a int,b text);" + ";".join(definitions))
        for r in originals:
            sql = r["sql"]
            if "=>" not in sql:
                continue
            for form in (sql, canonical(sql)):
                prefix = "BEGIN;" + form.rstrip(";")
                if "ptest10" in sql:
                    check(form, path, "valid", names=["a"])
                    wanted = "5" if "7, c" in sql else "7" if "b => 11" in sql else "6"
                    assert native(pg, prefix + ";ROLLBACK") == wanted, r["id"]
                elif "ptest5" in sql:
                    check(form, path, "valid", names=[])
                    assert native(pg, prefix + ";SELECT a,b FROM cp_test ORDER BY a;ROLLBACK") == "10|Hello\n100|Hello"
                else:
                    check(form, path, "valid", names=[], params="int,int")
                    assert native(pg, prefix + "\n\\bind 3 8\n\\g\nSELECT a,b FROM cp_test;ROLLBACK") == "8|3"
        controls = [
            ("CALL ptest10(c:=3,b:=5,a:=NULL)", "00000"),
            ("CALL ptest10(ALL a:=NULL,b:=9,c:=3)", "00000"),
            ("CALL ptest10(NULL,c:=3,2)", "42601"),
            ("CALL ptest10(NULL,b:=3,b:=4)", "42601"),
            ("CALL ptest10(NULL,a:=3,b:=4)", "42883"),
            ("CALL ptest10(NULL,b:=3,z:=4)", "42883"),
            ("CALL ptest10(NULL,b:=3)", "42883"),
            ("CALL ptest10(DISTINCT NULL,3,2)", "42809"),
            ("CALL ptest10(NULL,3,2 ORDER BY 1)", "42809"),
            ("CALL nop(*)", "42809"),
        ]
        for sql, state in controls:
            for form in (sql, canonical(sql)):
                assert sqlstate(pg, form) == state, sql
                check(form, path, "valid" if state == "00000" else "invalid",
                      None if state == "00000" else "postgresql." + state)
        block = "DO $$ DECLARE v int; BEGIN CALL ptest10(c=>3,a=>v,b=>8); INSERT INTO cp_test VALUES(v,'out'); END $$"
        for form in (block, canonical(block)):
            check(form, path, "valid")
            assert native(pg, "BEGIN;" + form.rstrip(";") + ";SELECT a,b FROM cp_test;ROLLBACK") == "5|out"
    print("Checked 45 unchanged and 50 generated CALL statements, including two native grammar rejections, "
          "seven named source calls, ten argument-order and aggregate-notation controls, and a PL/pgSQL OUT write.")


if __name__ == "__main__":
    main()
