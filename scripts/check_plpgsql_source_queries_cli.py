#!/usr/bin/env python3
"""Compare PL variable declarations and scalar query returns with native PostgreSQL 16."""
import argparse
import json
from pathlib import Path
import tempfile

from check_assurance_cli import ROOT
from check_create_schema_cli import native
from check_plpgsql_source_bodies import definitions
from check_postgresql_cli import connection
from check_prepared_materialization_cli import canon, invoke

UPSTREAM = {
    ("src/test/regress/sql/collate.linux.utf8.sql",137): ("SELECT mylt2('a','b')","t"),
    ("src/test/regress/sql/collate.icu.utf8.sql",126): ("SELECT mylt2('a','b')","t"),
    ("src/test/regress/sql/domain.sql", 372): ("SELECT array_elem_check(12.345)", "12.35"),
    ("src/test/regress/sql/plancache.sql", 28): ("SELECT cache_test_2()", "42"),
    ("src/test/regress/sql/transactions.sql", 239): ("SELECT max_xacttest()", "7"),
    ("src/test/regress/sql/transactions.sql", 244): ("SELECT max_xacttest()", "7"),
}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sqlean", type=Path, default=ROOT/".lake/build/bin/sqlean")
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    exe = args.sqlean.resolve()
    upstream = {(p,i): sql for p,i,_,sql in definitions()}
    controls = [
        ("""CREATE FUNCTION declared_collation() RETURNS text LANGUAGE plpgsql AS
            $$DECLARE x text COLLATE "POSIX"; y x%TYPE; BEGIN RETURN COLLATION FOR (y); END$$""",
         "SELECT declared_collation()", '"POSIX"', None),
        ("""CREATE FUNCTION overridden_collation() RETURNS text LANGUAGE plpgsql AS
            $$DECLARE x text COLLATE "POSIX"; y x%TYPE COLLATE "C"; BEGIN RETURN COLLATION FOR (y); END$$""",
         "SELECT overridden_collation()", '"C"', None),
        ("""CREATE FUNCTION relation_collation() RETURNS text LANGUAGE plpgsql AS
            $$DECLARE x text COLLATE "C"; BEGIN RETURN COLLATION FOR (x) FROM v1; END$$""",
         "SELECT relation_collation()", '"C"', None),
        ("CREATE FUNCTION declq(n int) RETURNS integer LANGUAGE plpgsql AS "
         "$$DECLARE x int DEFAULT f1 FROM v1 WHERE f1=n; BEGIN RETURN x; END$$",
         "SELECT declq(42), declq(0) IS NULL","42|t", None),
        ("CREATE FUNCTION everyrow() RETURNS integer LANGUAGE plpgsql AS "
         "$$BEGIN RETURN a FROM xacttest; END$$", "SELECT everyrow()", "", "21000"),
        ("CREATE FUNCTION declmany() RETURNS integer LANGUAGE plpgsql AS "
         "$$DECLARE x integer DEFAULT a FROM xacttest; BEGIN RETURN x; END$$", "SELECT declmany()", "", "21000"),
    ]
    setup = "CREATE TABLE v1(f1 int); INSERT INTO v1 VALUES (42); CREATE TABLE xacttest(a smallint); INSERT INTO xacttest VALUES (3),(7);"
    with connection(args) as pg, tempfile.TemporaryDirectory() as wd:
        assert int(native(pg, "SHOW server_version_num")) // 10000 == 16
        native(pg, setup)
        path = Path(wd)/"catalog.json"
        path.write_text(json.dumps({"tables":[{"name":n,"schema":"public","exposeUnqualified":True,
            "columns":[{"name":c,"type":t,"nullable":True}]} for n,c,t in [("v1","f1","int"),("xacttest","a","smallint")]]}))
        for ddl, call, result, code in [(upstream[k], sql, value, None) for k,(sql,value) in UPSTREAM.items()] + controls:
            for text in (ddl, canon(exe, ddl)):
                r = invoke(exe, ["--assurance","contract","--schema",str(path)], text)
                doc = json.loads(r.stdout)
                assert r.returncode == 0 and doc["status"] == "valid", (text, doc)
                observed = native(pg, "BEGIN; "+text.rstrip(";")+"; "+call+"; ROLLBACK;", code)
                if code is None:
                    assert observed == result,(text,observed,result)
        for typ, coll, state in (("int",'"C"',"42804"),("text","absent_collation","42704")):
            ddl = f"DO $$DECLARE x {typ} COLLATE {coll}; BEGIN NULL; END$$"
            for text in (ddl, canon(exe,ddl)):
                r = invoke(exe, ["--assurance","contract"],text)
                d = json.loads(r.stdout)
                assert (d["status"],d["diagnostic"]["code"]) == ("invalid","postgresql."+state), (text,d)
                native(pg,text,state)
        for key in (("src/test/regress/sql/plpgsql.sql",422),("src/test/regress/sql/plpgsql.sql",423)):
            for text in (upstream[key],canon(exe,upstream[key])):
                r = invoke(exe,["--assurance","contract","--schema",str(path)],text)
                doc = json.loads(r.stdout)
                assert (doc["status"],doc["diagnostic"]["code"]) == ("invalid","postgresql.42601"),doc
                native(pg,text,"42601")
    print(f"PASS: {2*(len(UPSTREAM)+len(controls))} source/canonical PostgreSQL 16 creation and invocation comparisons; "
          "two upstream compiler rejections preserved.")


if __name__ == "__main__":
    main()
