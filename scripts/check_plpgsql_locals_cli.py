#!/usr/bin/env python3
"""Compare typed PL/pgSQL local declarations and assignments with PostgreSQL 16."""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import native
from check_plpgsql_body_corpus import SOURCE, SOURCE_SHA256, statements
import hashlib
from check_postgresql_cli import connection

CASES = [
    ("DECLARE x INT NOT NULL := 2; y CONSTANT BIGINT DEFAULT x + 1; BEGIN ASSERT y = 3; END", "valid", "00000"),
    ("DECLARE x INT := 42; BEGIN DECLARE y INT := x + 1; x INT := x + 2; z INT := x * 10; "
     "BEGIN ASSERT x = 44 AND y = 43 AND z = 440; END; ASSERT x = 42; END", "valid", "00000"),
    ('DECLARE "end" INT; perform INT; BEGIN "end" := 4; perform = "end" + 1; ASSERT perform = 5; END', "valid", "00000"),
    ("DECLARE found TEXT DEFAULT 'outer'; BEGIN PERFORM 1; ASSERT found = 'outer'; END", "valid", "00000"),
    ("DECLARE x CONSTANT INT; BEGIN ASSERT x IS NULL; END", "valid", "00000"),
    ("BEGIN found := NULL; ASSERT found IS NULL; END", "valid", "00000"),
    ("DECLARE x INT; BEGIN x = 1; BEGIN x := x + 1; END; ASSERT x = 2; END", "valid", "00000"),
    ("DECLARE x INT NOT NULL = 7; BEGIN DECLARE x BOOL := TRUE; BEGIN ASSERT x; END; ASSERT x = 7; END",
     "valid", "00000"),
    ("DECLARE x int := 4; y int := 5; BEGIN SELECT y,x INTO x,y; ASSERT x=5 AND y=4 AND found; END", "valid", "00000"),
    ("DECLARE x int; BEGIN SELECT INTO STRICT x 4; ASSERT x=4; END", "valid", "00000"),
    ("DECLARE x int := 4; BEGIN SELECT 1 INTO x WHERE false; ASSERT x IS NULL AND NOT found; END", "valid", "00000"),
    ("DECLARE x int NOT NULL := 2; BEGIN SELECT 4 INTO STRICT x WHERE false; END", "valid", "P0002"),
    ("DECLARE x int NOT NULL := 2; BEGIN SELECT 4 INTO x WHERE false; END", "invalid", "22004"),
    ("DECLARE x int; BEGIN SELECT 3,4 INTO x; ASSERT x=3; END", "valid", "00000"),
    ("DECLARE x int; y int; BEGIN SELECT 3 INTO x,y; ASSERT y IS NULL; END", "valid", "00000"),
    ("DECLARE x int; BEGIN SELECT 3,4 INTO x,x; ASSERT x=4; END", "valid", "00000"),
    ("DECLARE x CONSTANT int := 4; BEGIN SELECT 1 INTO x; END", "invalid", "22005"),
    ("BEGIN SELECT 3 INTO undeclared; END", "invalid", "42601"),
    ("DECLARE i INT := 9; BEGIN FOR i IN i-8..3 LOOP ASSERT i BETWEEN 1 AND 3; END LOOP; "
     "ASSERT i=9; ASSERT found; END", "valid", "00000"),
    ("DECLARE total INT := 0; BEGIN <<r>> FOR i IN REVERSE 5..1 BY 2 LOOP FOR i IN 1..2 LOOP "
     "total := total + r.i; END LOOP; END LOOP; ASSERT total=18; END", "valid", "00000"),
    ("BEGIN FOR i IN 2..1 LOOP ASSERT false; END LOOP; ASSERT NOT found; END", "valid", "00000"),
    ("BEGIN FOR i IN 1..2 LOOP i := NULL; ASSERT i IS NULL; END LOOP; END", "valid", "00000"),
    ("BEGIN FOR i IN 1..2 LOOP EXIT WHEN i=1; END LOOP; PERFORM i; END", "invalid", "42703"),
    ("BEGIN FOR i IN 1..NULL LOOP NULL; END LOOP; END", "valid", "22004"),
    ("BEGIN FOR i IN 1..2 BY 0 LOOP NULL; END LOOP; END", "valid", "22023"),
    ("BEGIN FOR i IN 1..2 BY false LOOP NULL; END LOOP; END", "invalid", "22P02"),
    ("DECLARE x INT; x INT; BEGIN NULL; END", "invalid", "42601"),
    ("DECLARE x INT := x; BEGIN NULL; END", "invalid", "42703"),
    ("DECLARE x INT := y; y INT := 1; BEGIN NULL; END", "invalid", "42703"),
    ("DECLARE x INT NOT NULL; BEGIN NULL; END", "invalid", "22004"),
    ("DECLARE x INT NOT NULL := NULL; BEGIN NULL; END", "invalid", "22004"),
    ("DECLARE x INT NOT NULL := 1; BEGIN x := NULL; END", "invalid", "22004"),
    ("DECLARE x CONSTANT INT := 1; BEGIN x := 2; END", "invalid", "22005"),
    ("BEGIN x := 2; END", "invalid", "42601"),
    ("BEGIN DECLARE x INT; BEGIN x := 2; END; PERFORM x; END", "invalid", "42703"),
    ("DECLARE x INT; BEGIN x := FALSE; END", "invalid", "22P02"),
    ("DECLARE x INT DEFAULT 1; y INT NOT NULL := x; BEGIN ASSERT y = 1; END", "valid", "00000"),
]


def observe(psql, body):
    result = subprocess.run([*psql, "-X", "-At", "-v", "VERBOSITY=verbose", "-v", "ON_ERROR_STOP=1", "-c", body],
                            capture_output=True, text=True, timeout=30)
    if not result.returncode:
        if result.stdout.strip() != "DO":
            raise AssertionError(result.stdout)
        return "00000"
    for line in result.stderr.splitlines():
        if line.startswith("ERROR:"):
            return line.split()[1].rstrip(":")
    raise AssertionError(result.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as psql:
        for body, status, sqlstate in CASES:
            sql = "DO $pl$" + body + "$pl$;"
            proc = invoke(["--assurance", "contract"], stdin=sql)
            report = json.loads(proc.stdout)
            if (proc.returncode, report["profile"], report["status"]) != (
                    EXIT_CODES[status], "sqlean-pg16-plpgsql-block-v0.1", status):
                raise AssertionError((body, report))
            if "localValueRule" in report:
                assert report["stage"] == "plpgsql-body" and report["externalConditions"], report
                if status == "invalid":
                    assert report["diagnostic"]["code"] == "postgresql." + sqlstate, report
            canonical = invoke(["--postgres"], stdin=sql)
            if canonical.returncode:
                raise AssertionError((body, canonical.stderr))
            for spelling in [sql, canonical.stdout]:
                got = observe(psql, spelling)
                if got != sqlstate:
                    raise AssertionError((body, spelling, sqlstate, got))
        raw=SOURCE.read_bytes()
        assert hashlib.sha256(raw).hexdigest()==SOURCE_SHA256
        originals={i:sql for i,_,sql in statements(raw.decode()) if i in (531,533)}
        assert len(originals)==2
        with tempfile.TemporaryDirectory(prefix="pl-multi-assign-") as tmp:
            path=Path(tmp)/"catalog.json"
            for i,setting,enabled in [(531,"extra_warnings",False),(533,"extra_errors",True)]:
                path.write_text(json.dumps({"tables":[],"plpgsqlStrictMultiAssignment":enabled}))
                sql=originals[i]
                for src in (sql,invoke(["--postgres"],stdin=sql).stdout):
                    r=invoke(["--schema",str(path),"--assurance","contract"],stdin=src)
                    status="invalid" if enabled else "valid"
                    assert (r.returncode,json.loads(r.stdout)["status"])==(EXIT_CODES[status],status),r.stdout
                    if enabled:
                        assert json.loads(r.stdout)["diagnostic"]["code"]=="postgresql.42804"
                    result=subprocess.run([*psql,"-XqAt","-v","VERBOSITY=verbose","-v","ON_ERROR_STOP=1",
                        "-c",f"SET plpgsql.{setting}='strict_multi_assignment';"+src],text=True,capture_output=True)
                    if enabled:
                        assert result.returncode and "ERROR:  42804:" in result.stderr,result.stderr
                    else:
                        assert result.returncode==0 and result.stderr.count("WARNING:  42804:")==2,result.stderr
            # A row must actually be moved before strict arity applies.
            # An empty source can assign NULL or raise NO_DATA_FOUND first.
            for cmd,status,reason,state in [
                ("SELECT 1,2 INTO x;", "invalid","postgresql.42804","42804"),
                ("SELECT 1 INTO x; SELECT 2,3 INTO x;", "invalid","postgresql.42804","42804"),
                ("SELECT 1,2 INTO x WHERE false;", "unsupported","plpgsql_into_width",None),
                ("SELECT 1,2 INTO STRICT x WHERE false;", "unsupported","plpgsql_into_width","P0002"),
                ("IF false THEN SELECT 1,2 INTO x; END IF;", "unsupported","plpgsql_into_width",None),
            ]:
                sql="DO $$DECLARE x int; BEGIN "+cmd+" END$$"
                for src in (sql,invoke(["--postgres"],stdin=sql).stdout):
                    r=invoke(["--schema",str(path),"--assurance","contract"],stdin=src)
                    doc=json.loads(r.stdout)
                    assert (r.returncode,doc["status"],doc["diagnostic"]["code"])==(EXIT_CODES[status],status,reason),doc
                    native(psql,"BEGIN; SET LOCAL plpgsql.extra_errors='strict_multi_assignment';"+src.rstrip().rstrip(";")+";ROLLBACK",state)
            # Successful exact-width assignments retain their proof under strict checking.
            equal="DO $$DECLARE x int; y int; BEGIN SELECT 2,4 INTO x,y; ASSERT x=2 AND y=4; END$$"
            assert json.loads(invoke(["--schema",str(path),"--assurance","contract"],stdin=equal).stdout)["status"]=="valid"
            native(psql,"SET plpgsql.extra_errors='strict_multi_assignment';"+equal)
    print(f"Passed {len(CASES)} typed PL/pgSQL local-variable reports with original and canonical native observations.")


if __name__ == "__main__":
    main()
