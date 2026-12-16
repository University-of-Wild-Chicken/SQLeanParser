#!/usr/bin/env python3
"""Verify PostgreSQL 16 positional FROM calls, row definitions and ordinality."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT
from check_create_schema_cli import native
from check_postgresql_cli import connection
from check_prepared_materialization_cli import canon, invoke


def entry(name, inputs, kind, **fields):
    return {"name": name, "schema": "public", "exposeUnqualified": True, "inputs": inputs,
            "result": {"kind": kind, **fields}}


FUNCTIONS = [
    entry("rf_record", ["integer"], "record"),
    entry("rf_scalar", ["integer"], "scalar", type="integer"),
    entry("rf_named", ["integer"], "scalar", type="integer", outName="answer"),
    entry("rf_pair", ["integer"], "composite",
          columns=[{"name": "n", "type": "integer"}, {"name": "word", "type": "text"}]),
]
DDL = """
CREATE FUNCTION rf_record(int) RETURNS record LANGUAGE sql AS 'SELECT $1, ''hi''::text';
CREATE FUNCTION rf_scalar(int) RETURNS SETOF int LANGUAGE sql AS 'SELECT generate_series(1,$1)';
CREATE FUNCTION rf_named(int, OUT answer int) LANGUAGE sql AS 'SELECT $1 + 1';
CREATE FUNCTION rf_pair(int) RETURNS TABLE(n int, word text) LANGUAGE sql AS 'SELECT $1, ''ok''';
CREATE TABLE rf_input(x integer NOT NULL);
INSERT INTO rf_input VALUES (2);
"""
POSITIVE = [
    ("SELECT * FROM COALESCE(1,2) AS c, POSITION('b' IN 'abc') AS p, COLLATION FOR ('x'::text) AS coll",
     [[1, 2, '"default"']]),
    ("SELECT * FROM CAST('abc' AS varchar(5)) AS t, OVERLAY('abcdef' PLACING '|' FROM 3 FOR 2) AS word",
     [["abc", "ab|ef"]]),
    ("SELECT * FROM rf_record(2) AS r(n integer, w text COLLATE \"C\")", [[2, "hi"]]),
    ("SELECT * FROM rf_record(2) AS (n integer, w text)", [[2, "hi"]]),
    ("SELECT * FROM ROWS FROM(rf_record(2)) AS r(n integer, w text)", [[2, "hi"]]),
    ("SELECT * FROM rf_named(4) AS renamed", [[5]]),
    ("SELECT * FROM ROWS FROM(rf_scalar(2)) AS renamed", [[1], [2]]),
    ("SELECT * FROM rf_pair(3) AS p", [[3, "ok"]]),
    ("SELECT * FROM ROWS FROM(rf_record(4) AS (n integer,w text),rf_named(2)) WITH ORDINALITY AS r", [[4, "hi", 3, 1]]),
    ("SELECT * FROM ROWS FROM(generate_series(1,1),rf_scalar(3)) WITH ORDINALITY AS r(short,long,pos)",
     [[1, 1, 1], [None, 2, 2], [None, 3, 3]]),
    ("SELECT * FROM rf_input i CROSS JOIN LATERAL ROWS FROM(rf_record(i.x) AS (n integer,w text),"
     "generate_series(1,i.x)) AS t(n,w,k)", [[2, 2, "hi", 1], [2, None, None, 2]]),
    ("SELECT * FROM rf_input i CROSS JOIN rf_named(i.x) AS t", [[2, 3]]),
    ("""SELECT * FROM pg_catalog.jsonb_to_record('{"k":4,"v":["a","b"]}'::jsonb) AS r(k int,v text[])""",
      [[4, ["a", "b"]]]),
    ("""SELECT * FROM ROWS FROM(json_to_recordset('[{"n":1},{"n":8}]'::json) AS (n numeric(4,2))) WITH ORDINALITY AS t""",
      [[1.0, 1], [8.0, 2]]),
]
NEGATIVE = [
    ("SELECT * FROM CAST(1 AS bigint) AS t(k integer)", "42601"),
    ("SELECT * FROM rf_record(1)", "42601"),
    ("SELECT * FROM ROWS FROM(rf_record(1))", "42601"),
    ("SELECT * FROM rf_scalar(1) AS (a int)", "42601"),
    ("SELECT * FROM rf_pair(1) AS (a int)", "42601"),
    ("SELECT * FROM rf_record(1) AS (n int, n text)", "42701"),
    ("SELECT * FROM rf_record(1) AS (n SETOF int)", "42P16"),
    ("SELECT * FROM rf_record(1) AS (n int COLLATE \"C\")", "42804"),
    ("SELECT * FROM rf_record(1) WITH ORDINALITY AS (n int)", "42601"),
    ("SELECT * FROM ROWS FROM(rf_record(1) AS (n int)) AS (n int)", "42601"),
    ("SELECT * FROM ROWS FROM(rf_record(1), rf_scalar(1)) AS (n int)", "42601"),
    ("SELECT * FROM ROWS FROM(rf_scalar(1)) AS t(a,b)", "42P10"),
]


def check_originals(exe):
    families = {"CreateAsStmt": "dblink_get_result", "ExplainStmt": "as t(f1 numeric(4,2),f2 text)",
                "SelectStmt": "rows from(getrngfunc1(1)", "ViewStmt": "rows from(getrngfunc9(1)",
                "DeclareCursorStmt": "rows from(generate_series(1,5),generate_series(1,2))"}
    seen = set()
    for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines():
        row = json.loads(line)
        family = row["grammar_family"]
        if family in families and families[family] in row["sql"]:
            seen.add(family)
            emitted = canon(exe, row["sql"])
            assert emitted == canon(exe, emitted)
    assert seen == set(families), seen


def observe(pg, sql):
    raw = native(pg, "BEGIN; CREATE TEMP VIEW rf_output AS " + sql + "; SELECT json_build_object("
        "'fields',(SELECT json_agg(json_build_array(attname,format_type(atttypid,atttypmod),"
        "CASE WHEN attcollation=0 THEN NULL ELSE (SELECT collname FROM pg_collation WHERE oid=attcollation) END)"
        " ORDER BY attnum) FROM pg_attribute WHERE attrelid='rf_output'::regclass AND attnum>0),"
        "'rows',(SELECT json_agg(row_to_json(q)) FROM rf_output q)); ROLLBACK")
    observation = json.loads(raw)
    names = [col[0] for col in observation["fields"]]
    return observation["fields"], [[row[n] for n in names] for row in observation["rows"]]


def overloads(pg, exe, path):
    choices = [
        ("rf_pick", "integer", "integer", "7"),
        ("rf_pick", "text", "text", "'word'::text"),
        ("rf_num", "bigint", "integer", "8"),
        ("rf_num", "double precision", "text", "'float'::text"),
        ("rf_narrow", "integer", "integer", "9"),
        ("rf_narrow", "bigint", "text", "'wide'::text"),
        ("rf_only", "integer", "integer", "10"),
    ]
    # All declarations stand alone. No user function bodies are executed.
    ddl = "".join(f"CREATE FUNCTION {name}({arg}) RETURNS {res} LANGUAGE SQL AS $$SELECT {expr}$$;"
                  for name, arg, res, expr in choices)
    native(pg, ddl)
    entries = [entry(name, [arg], "scalar", type=res) for name, arg, res, _ in choices]
    names = sorted({r[0] for r in choices})
    path.write_text(json.dumps({"tables": [], "tableFunctions": entries,
                               "closedTableFunctions": [[n] for n in names] + [["public", n] for n in names]}))
    results = [
        ("rf_pick(1)", "int32"),
        ("rf_pick('3')", "text"),
        ("rf_pick(NULL)", "text"),
        ("rf_pick(1::smallint)", "int32"),
        ("rf_pick('a'::varchar)", "text"),
        ("rf_num(1)", "text"),
        ("rf_num(1::bigint)", "int32"),
        ("rf_num('2')", "text"),
        ("rf_narrow('1')", "42725"),
        ("rf_narrow(NULL)", "42725"),
        ("rf_narrow(1::smallint)", "42725"),
        ("rf_narrow(1)", "int32"),
        ("rf_narrow(1::bigint)", "text"),
        ("rf_only('t')", "22P02"),
        ("rf_only('2147483648')", "22003"),
        ("rf_only(NULL)", "int32"),
        ("rf_only(FALSE)", "42883"),
        ("rf_only(1, NULL)", "42883"),
    ]
    seen = 0
    for spelling, value in results:
        for qualifier in ("", "public."):
            source = "SELECT * FROM " + qualifier + spelling + " AS f"
            for sql in (source, canon(exe, source)):
                fail = value not in ("int32", "text")
                if fail:
                    native(pg, "BEGIN; CREATE TEMP VIEW rf_check AS " + sql + "; ROLLBACK", value)
                else:
                    desc = native(pg, "BEGIN; CREATE TEMP VIEW rf_check AS " + sql + "; "
                                  "SELECT attname,atttypid,attcollation FROM pg_attribute "
                                  "WHERE attrelid='rf_check'::regclass AND attnum=1; ROLLBACK")
                    assert desc.strip() == ("f|23|0" if value == "int32" else "f|25|100"), (sql, desc)
                for tier in ("contract", "checked"):
                    output = invoke(exe, ["--assurance",tier,"--schema",str(path)], sql)
                    report = json.loads(output.stdout)
                    expected = (("invalid" if fail else "valid") if tier == "contract" else
                                ("rejected" if fail else "checked"))
                    assert (report["status"],output.returncode) == (expected,EXIT_CODES[expected]), (sql,report)
                    if fail:
                        assert report["diagnostic"]["code"] == "postgresql." + value, (sql,report)
                    elif tier == "contract":
                        assert report["outputColumns"] == [{"name":"f","type":value,"nullable":True}], report
                        assert report["outputCollations"] == (["default"] if value == "text" else [None]), report
                    else:
                        family = "int" if value == "int32" else value
                        assert report["typePrecision"] == "family", report
                        assert report["outputColumns"] == [{"name":"f","type":family,"nullable":True}], report
                seen += 1
    return seen


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sqlean", type=Path, default=ROOT/".lake/build/bin/sqlean")
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    exe = args.sqlean.resolve()
    check_originals(exe)
    with connection(args) as pg, TemporaryDirectory() as tmp:
        native(pg, DDL)
        path = Path(tmp)/"schema.json"
        path.write_text(json.dumps({"tableFunctions": FUNCTIONS, "tables": [{"name":"rf_input",
            "columns":[{"name":"x", "type":"integer"}]}]}))
        for sql, expected in POSITIVE + NEGATIVE:
            emitted = canon(exe, sql)
            assert canon(exe, emitted) == emitted, sql
            for text in (sql, emitted):
                bad = isinstance(expected, str)
                for tier in ("checked", "contract"):
                    result = invoke(exe, ["--assurance", tier, "--schema", str(path)], text)
                    doc = json.loads(result.stdout)
                    status = ("invalid" if bad else "valid") if tier == "contract" else ("rejected" if bad else "checked")
                    assert (doc["status"], result.returncode) == (status, EXIT_CODES[status]), (text, tier, doc)
                    if bad:
                        assert doc["diagnostic"]["code"] == "postgresql."+expected, (text, tier, doc)
                if bad:
                    native(pg, text, expected)
                else:
                    fields, rows = observe(pg, text)
                    types = {"int32":"integer", "int64":"bigint","varchar(5)":"character varying(5)"}
                    observed = [[c["name"], types.get(c["type"], c["type"]), coll]
                                for c, coll in zip(doc["outputColumns"], doc["outputCollations"], strict=True)]
                    assert (fields, rows) == (observed, expected), (text, observed, fields, rows)
        extra = overloads(pg, exe, path)
    print(f"PASS: {extra} closed overload spellings, 5 upstream statement families and {2*(len(POSITIVE)+len(NEGATIVE))} native FROM-function comparisons")


if __name__ == "__main__":
    main()
