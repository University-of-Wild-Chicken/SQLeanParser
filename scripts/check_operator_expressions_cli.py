#!/usr/bin/env python3
"""Check PostgreSQL 16 operator tokens, ordering and catalog-backed descriptors."""
import argparse
import json
from pathlib import Path
import re

from check_assurance_cli import BASIC_SCHEMA, EXIT_CODES, ROOT
from check_create_schema_cli import native
from check_postgresql_cli import connection
from check_prepared_materialization_cli import canon, invoke


TYPE_NAMES = dict(int2=".smallInt", int4=".int32", int8=".int64", float4=".real", float8=".doublePrecision",
    numeric=".numeric []", bpchar=".char []", varchar=".varchar []", bit=".bit []", varbit=".varbit []",
    time=".time []", timetz=".timeTZ []", timestamp=".timestamp []", timestamptz=".timestampTZ []",
    interval=".interval []", bool=".bool", name=".name", bytea=".bytea", date=".date", text=".text",
    uuid=".uuid", json=".json", jsonb=".jsonb")
TYPE_NAMES.update({n: ".catalogAtom ." + n for n in
    ("point", "line", "lseg", "box", "path", "polygon", "circle", "oid", "tid", "xid", "inet", "regclass", "xml", "refcursor",
     "tsvector", "tsquery")})
VALID = [
    ("SELECT 5 & 3 AS x", "integer", "1"),
    ("SELECT 2 | 5 AS x", "integer", "7"),
    ("SELECT 7 # 3 AS x", "integer", "4"),
    ("SELECT 1 << 2 + 1 AS x", "integer", "8"),
    ("SELECT 3 OPERATOR(pg_catalog.+) 2 * 4 AS x", "integer", "11"),
    ("SELECT OPERATOR(pg_catalog.-) 2 + 4 AS x", "integer", "-6"),
    ("SELECT point '(1,2)' <-> point '(4,6)' AS x", "double precision", "5"),
    ("SELECT point '(1,2)' <-> '(4,6)' AS x", "double precision", "5"),
    ("SELECT pg_catalog.point '(0,0)' ?- point '(5,0)' AS x", "boolean", "t"),
    ("SELECT point '(0,0)' ?| point '(0,8)' AS x", "boolean", "t"),
    ("SELECT point '(1,2)' OPERATOR(pg_catalog.<<) point '(3,2)' AS x", "boolean", "t"),
    ("SELECT 7 OPERATOR(pg_catalog.>) ALL(SELECT 6) AS x", "boolean", "t"),
    ("SELECT 5 OPERATOR(pg_catalog.=) ANY(ARRAY[1,5]) AS x", "boolean", "t"),
    ("SELECT 8 OPERATOR(pg_catalog.<) SOME(ARRAY[0,2]) AS x", "boolean", "f"),
    ("SELECT 8 OPERATOR(pg_catalog.<) SOME('{0,9}') AS x", "boolean", "t"),
    ("SELECT TO_TSVECTOR('simple','fox') @@ WEBSEARCH_TO_TSQUERY('simple','fox')", "boolean", "t"),
    ("SELECT TO_TSQUERY('simple','fox') @@ TO_TSVECTOR('simple','fox')", "boolean", "t"),
    ("SELECT !! TO_TSQUERY('simple','fox')", "tsquery", "!'fox'"),
    ("SELECT v FROM (VALUES (2),(4),(1)) t(v) ORDER BY v USING OPERATOR(pg_catalog.>)", "integer", "4\n2\n1"),
    ("SELECT v FROM (VALUES (2),(4),(1)) t(v) ORDER BY v USING <", "integer", "1\n2\n4"),
    ("SELECT 2 AS v UNION ALL SELECT 7 ORDER BY 1 USING >", "integer", "7\n2"),
]
ERRORS = [
    ("SELECT 1 OPERATOR(pg_catalog.===) 2", "42883"),
    ("SELECT 1 OPERATOR(pg_catalog.=) ANY(2)", "42809"),
    ("SELECT 1 OPERATOR(pg_catalog.+) ANY(ARRAY[2])", "42809"),
    ("SELECT 1 OPERATOR(pg_catalog.+) ALL(SELECT 2)", "42804"),
    ("SELECT 3 * ANY('{1,2}')", "42809"),
    ("SELECT 3 * ALL('malformed')", "42809"),
]
UNREGISTERED = ["SELECT 4 === 4", "SELECT OPERATOR(public.@!) 5", "SELECT 1 ORDER BY 1 USING OPERATOR(public.<^)"]
ORIGINALS = {
    ("select_distinct.sql", 4), ("postgres_fdw.sql", 390), ("postgres_fdw.sql", 1723),
    ("box.sql", 89), ("create_index_spgist.sql", 94), ("postgres_fdw.sql", 592),
    ("postgres_fdw.sql", 379), ("postgres_fdw.sql", 1785), ("postgres_fdw.sql", 1786), ("postgres_fdw.sql", 590),
}


def catalog(pg):
    rows = json.loads(native(pg, """SELECT json_agg(json_build_array(oprname,coalesce(l.typname,''),r.typname,t.typname)
      ORDER BY o.oid) FROM pg_operator o LEFT JOIN pg_type l ON l.oid=oprleft
      JOIN pg_type r ON r.oid=oprright JOIN pg_type t ON t.oid=oprresult WHERE oprnamespace='pg_catalog'::regnamespace"""))
    expected = {(op, tuple(TYPE_NAMES[x] for x in (l, r) if x), TYPE_NAMES[t]) for op, l, r, t in rows
                if (not l or l in TYPE_NAMES) and r in TYPE_NAMES and t in TYPE_NAMES}
    table = (ROOT/"SQLean/SelectContract/StockOperators.lean").read_text()
    inventory, signatures = table.split("def exactOperatorCatalog", 1)
    stock_names = re.findall(r'"([^"]+)"', inventory[inventory.index("def stockOperatorNames"):])
    assert set(stock_names) == {row[0] for row in rows}
    observed = set()
    for line in signatures.splitlines():
        if header := re.match(r'  \| "([^"]+)" =>', line):
            name = header[1]
        elif row := re.search(r'⟨\[(.*)\], (.*?)⟩', line):
            observed.add((name, tuple(row[1].split(", ")), row[2]))
    assert expected == observed, (expected - observed, observed - expected)
    return len(observed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sqlean", type=Path, default=ROOT/".lake/build/bin/sqlean")
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    exe = args.sqlean.resolve()
    recovered = set()
    for row in map(json.loads, (ROOT/"fixtures/statement_families/concrete.jsonl").read_text().splitlines()):
        key = (Path(row["source_file"]).name, row.get("statement_index"))
        if key in ORIGINALS:
            recovered.add(key)
            rendered = canon(exe, row["sql"])
            assert canon(exe, rendered) == rendered
    assert recovered == ORIGINALS
    with connection(args) as pg:
        count = catalog(pg)
        for sql, typ, expected in VALID:
            rendered = canon(exe, sql)
            assert canon(exe, rendered) == rendered
            for text in (sql, rendered):
                result = invoke(exe, ["--assurance","contract"], text)
                doc = json.loads(result.stdout)
                assert (result.returncode, doc["status"]) == (0, "valid"), (text, doc)
                name = doc["outputColumns"][0]["name"]
                reported = doc["outputColumns"][0]["type"]
                assert {"bool":"boolean","int32":"integer"}.get(reported,reported) == typ, (text,typ,doc)
                assert native(pg, text) == expected
                native_fields = native(pg, "BEGIN; CREATE TEMP VIEW op_probe AS "+text.rstrip(";")+";"
                    "SELECT attname,format_type(atttypid,atttypmod) FROM pg_attribute WHERE "
                    "attrelid='op_probe'::regclass AND attnum=1; ROLLBACK")
                assert native_fields == name+"|"+typ, (text, native_fields, doc)
        for sql, code in ERRORS:
            for text in (sql, canon(exe, sql)):
                result = invoke(exe, ["--assurance","contract"], text)
                doc = json.loads(result.stdout)
                assert (result.returncode, doc["status"], doc["diagnostic"]["code"]) == (
                    EXIT_CODES["invalid"], "invalid", "postgresql."+code), (text, doc)
                native(pg, text, code)
        # A fresh namespace excludes these two operators. An explicitly
        # supplied application snapshot still leaves the namespace open.
        for sql in UNREGISTERED:
            for text in (sql, canon(exe, sql)):
                result = invoke(exe, ["--assurance","contract"], text)
                doc = json.loads(result.stdout)
                assert (result.returncode, doc["status"], doc["diagnostic"]["code"]) == (
                    EXIT_CODES["invalid"], "invalid", "postgresql.42883"), (text, doc)
                native(pg, text, "42883")
        for sql in UNREGISTERED:
            rendered = canon(exe, sql)
            assert canon(exe, rendered) == rendered
            for text in (sql, rendered):
                result = invoke(exe, ["--assurance","contract","--schema",str(BASIC_SCHEMA)], text)
                assert json.loads(result.stdout)["status"] == "unsupported", (text,result.stdout)
    print(f"PASS: {count} exact pg_operator signatures, {len(recovered)} upstream inputs and "
          f"{2*(len(VALID)+len(ERRORS))} native descriptor, result and SQLSTATE comparisons")


if __name__ == "__main__":
    main()
