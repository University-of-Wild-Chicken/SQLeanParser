#!/usr/bin/env python3
"""Compare SEARCH/CYCLE, CTE materialization and generated descriptors with PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import subprocess

from check_create_schema_cli import native
from check_postgresql_cli import ROOT, connection, run

BASE = "WITH RECURSIVE w(n) AS (VALUES(1) UNION ALL SELECT n+1 FROM w WHERE n<3) "
CASES = [
    ("SEARCH DEPTH FIRST BY n SET s", [("s","record[]")]),
    ("SEARCH BREADTH FIRST BY n SET s", [("s","record")]),
    ("CYCLE n SET m USING p", [("m","bool"),("p","record[]")]),
    ("CYCLE n SET m TO 'yes' DEFAULT 'no' USING p", [("m","text"),("p","record[]")]),
    ("CYCLE n SET m TO 2 DEFAULT 1 USING p", [("m","int32"),("p","record[]")]),
    ("SEARCH DEPTH FIRST BY n SET s CYCLE n SET m USING p", [("s","record[]"),("m","bool"),("p","record[]")]),
]
INVALID = [
    ("SEARCH DEPTH FIRST BY a SET s", "42601"), ("SEARCH DEPTH FIRST BY n,n SET s", "42701"),
    ("SEARCH BREADTH FIRST BY n SET n", "42702"), ("CYCLE z SET m USING p", "42601"),
    ("CYCLE n,n SET m USING p", "42701"), ("CYCLE n SET n USING p", "42702"),
    ("CYCLE n SET m USING n", "42702"), ("CYCLE n SET p USING p", "42601"),
    ("SEARCH DEPTH FIRST BY n SET s CYCLE n SET m USING s", "42601"),
    ("SEARCH BREADTH FIRST BY n SET s CYCLE n SET s USING path", "42601"),
]
TYPES = {"int32":"integer", "bool":"boolean"}


def cli(exe, options, sql):
    return subprocess.run([exe, *options], input=sql, text=True, capture_output=True, timeout=30)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/sqlean")
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    cases = [(BASE + mod + " SELECT * FROM w ORDER BY n", [("n","int32")] + cols, None) for mod, cols in CASES]
    cases += [(BASE + mod + " SELECT * FROM w", None, sqlstate) for mod,sqlstate in INVALID]
    cases += [("WITH " + tag + "w(n) AS (SELECT 1) CYCLE n SET m USING p SELECT * FROM w", None, "42601")
              for tag in ("", "RECURSIVE ")]
    cases += [("WITH w(n) AS " + hint + " (SELECT 2) SELECT * FROM w", [("n","int32")], None)
              for hint in ("MATERIALIZED", "NOT MATERIALIZED")]
    search = "SEARCH BREADTH FIRST BY n SET s "
    for suffix, cols in [
        ("SELECT * FROM (SELECT * FROM w) x", [("n","int32")]),
        ("SELECT * FROM (SELECT w.* FROM w) x", [("n","int32")]),
        ("SELECT * FROM (SELECT s FROM w) x", [("s","record")]),
        (", q AS (SELECT * FROM w) SELECT * FROM q", [("n","int32")]),
        ("SELECT * FROM w UNION ALL SELECT * FROM w", [("n","int32")]),
    ]:
        cases.append((BASE + search + suffix, cols, None))
    for cond, clause, extra in [
        ("w.s IS NOT NULL", search, [("s","record")]),
        ("w.m IS NOT NULL", "CYCLE n SET m USING path ", [("m","bool"),("path","record[]")]),
        ("w.s IS NOT NULL","SEARCH DEPTH FIRST BY n SET s ",[("s","record[]")]),
    ]:
        cases.append(("WITH RECURSIVE w(n) AS (VALUES(1) UNION ALL SELECT w.* FROM w WHERE n<0 AND "
                      + cond + ") " + clause + "SELECT * FROM w", [("n","int32")]+extra, None))
    cases.append(("WITH RECURSIVE w(n) AS (VALUES(1) UNION ALL SELECT 2 FROM w WHERE false) "
                  "SEARCH DEPTH FIRST BY n SET n SELECT * FROM w", None, "42601"))
    # The right SELECT's x is local. Only its WITH definition reads the
    # recursive x. PostgreSQL diagnoses invalid keys before traversal rewrite.
    shadowed = ("WITH RECURSIVE x(col) AS (SELECT 1 UNION "
                "(WITH x AS (SELECT * FROM x) SELECT * FROM x)) ")
    for clause, state in [
        ("SEARCH DEPTH FIRST BY col SET seq", "0A000"),
        ("CYCLE col SET mark USING path", "0A000"),
        ("SEARCH BREADTH FIRST BY absent SET seq", "42601"),
        ("CYCLE col,col SET mark USING path", "42701"),
    ]:
        cases.append((shadowed + clause + " SELECT * FROM x", None, state))
    cases.append(("WITH RECURSIVE x(col) AS (SELECT 1 UNION ALL "
                  "(WITH y AS (SELECT 1) SELECT * FROM x WHERE false)) "
                  "SEARCH DEPTH FIRST BY col SET seq SELECT * FROM x",
                  [("col", "int32"), ("seq", "record[]")], None))
    with connection(args) as pg:
        version = native(pg, "SHOW server_version_num")
        assert int(version) // 10000 == 16
        # Without traversal the declarative profile allows a nested reference.
        # The standalone expanded checker only covers direct recursive ranges.
        plain = shadowed + "SELECT * FROM x"
        result = json.loads(cli(args.binary, ["--assurance", "contract"], plain).stdout)
        assert result["status"] == "valid" and native(pg, plain) == "1", result
        for sql, cols, state in cases:
            emitted = cli(args.binary, ["--postgres"], sql)
            assert emitted.returncode == 0, (sql, emitted.stderr)
            output = []
            for spelling in (sql,emitted.stdout.strip()):
                for tier in ("contract","checked"):
                    result = cli(args.binary, ["--assurance",tier], spelling)
                    doc = json.loads(result.stdout)
                    expected = ("invalid" if tier == "contract" else "rejected") if state else ("valid" if tier == "contract" else "checked")
                    assert doc["status"] == expected, (spelling,tier,doc)
                    if state:
                        assert doc["diagnostic"]["code"] == "postgresql."+state, (spelling,tier,doc)
                        if state == "0A000":
                            assert result.returncode == 1 and doc["profile"] == "sqlean-basic-select-v0.37", doc
                            assert doc["assurance"] == ("executable" if tier == "checked" else "declarative"), doc
                    elif tier == "contract":
                        assert [(c["name"],c["type"]) for c in doc["outputColumns"]] == cols, (spelling,doc)
                if state:
                    native(pg, "PREPARE q AS "+spelling, state)
                else:
                    sqlbody = spelling.rstrip(";")
                    lines = run([*pg,"-XqAt","-v","ON_ERROR_STOP=1"],input=sqlbody+"\n\\gdesc\n").stdout.splitlines()
                    assert lines == [n+"|"+TYPES.get(t,t) for n,t in cols], (spelling,lines,cols)
                    output.append(native(pg,sqlbody))
            if not state:
                assert output[0] == output[1], (sql,output)
    print(f"PostgreSQL {version}, {2*len(cases)} original and canonical descriptors, rowsets and SQLSTATE comparisons in both tiers.")


if __name__ == "__main__":
    main()
