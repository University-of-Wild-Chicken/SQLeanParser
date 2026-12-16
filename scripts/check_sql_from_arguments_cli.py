#!/usr/bin/env python3
"""Check named SQL parameters in a leading table call on PostgreSQL 16.15.

Use only four SQL declarations from the pinned RUM source. A signature-only
SQL stand-in supplies the set-of-record binding. No RUM library, extension
installation or invocation is involved.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_create_schema_cli import native
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require, strict_json
from check_table_functions_cli import entry

SOURCE = ROOT / "fixtures/factor_sources/sources/rum/rum_init.sql"
PIN = "35c451f669d72412129605d23f8877a84955d2a843fa6f6db3122f05be340c87"
CALLEE = "rum_page_items_info"
SIGNATURE = entry(CALLEE, ["text", "integer", "integer"], "record")
STUB = """CREATE FUNCTION rum_page_items_info(text,integer,integer)
          RETURNS SETOF record LANGUAGE sql STRICT AS 'SELECT 1 WHERE false';"""
HEADER = "CREATE FUNCTION probe(p text, k integer) RETURNS TABLE (i integer, s text) LANGUAGE sql AS $$"
FIELDS = "AS r(i integer, s text)"
WRAPPER = HEADER + "SELECT * FROM rum_page_items_info(p,k,1) " + FIELDS + "$$"
ADDITIONAL = [
    WRAPPER,
    WRAPPER.replace("(p,k,1)", "(probe.p,probe.k,1)"),
    WRAPPER.replace("(p,k,1)", "($1,$2,1)"),
    WRAPPER.replace("(p,k,1)", "(p,k + 1,1)"),
    WRAPPER.replace("SELECT *", "SELECT r.i,r.s"),
    WRAPPER.replace("SELECT *", "SELECT k,p").replace(FIELDS, "AS r(k integer,p text)"),
    WRAPPER.replace("SELECT *", "SELECT r.i,probe.p"),
]
NEGATIVE = [
    (WRAPPER.replace(FIELDS, "AS r(i integer, i text)"), "42701"),
    (WRAPPER.replace(FIELDS, "AS r(i SETOF integer, s text)"), "42P16"),
    (WRAPPER.replace(FIELDS, "AS r(i integer COLLATE \"C\", s text)"), "42804"),
    (WRAPPER.replace(FIELDS, "WITH ORDINALITY " + FIELDS), "42601"),
    (WRAPPER.replace("(p,k,1)", "(missing,k,1)"), "42703"),
    (WRAPPER.replace("(p,k,1)", "(r.s,k,1)"), "42P01"),
]
OUTSIDE = [
    (WRAPPER.replace("(p,k,1)", "(false,k,1)"), "42883"),
]


def declarations():
    data = SOURCE.read_bytes()
    require(hashlib.sha256(data).hexdigest() == PIN, "captured RUM source changed")
    sql = re.findall(r"CREATE FUNCTION rum_(?:leaf|internal)_(?:data|entry)_page_items\(.*?\$\$ LANGUAGE sql;",
                     data.decode(), re.DOTALL)
    require(len(sql) == 4 and all("MODULE_PATHNAME" not in q and q.count("CREATE FUNCTION") == 1
                                  for q in sql), "incomplete or mixed SQL declarations")
    return sql


def describe(pg, sql):
    # Inspect the bound pg_proc output fields without calling either function.
    name = re.match(r'CREATE FUNCTION "?([a-z_]+)"?\s*\(', sql, re.I)
    require(name and name[1] in {"probe", "rum_leaf_data_page_items", "rum_internal_data_page_items",
                                 "rum_leaf_entry_page_items", "rum_internal_entry_page_items"}, sql)
    query = f"""
      SELECT json_agg(json_build_array(p.proargnames[i], t.typname) ORDER BY i)
      FROM pg_proc p CROSS JOIN LATERAL generate_subscripts(p.proallargtypes,1) AS g(i)
      JOIN pg_type t ON t.oid=p.proallargtypes[i]
      WHERE p.pronamespace='public'::regnamespace AND p.proname='{name[1]}'
        AND p.proretset AND p.prorettype='record'::regtype AND p.proargmodes[i]='t';
    """
    columns = json.loads(native(pg, "BEGIN;" + STUB + sql.rstrip(";") + ";" + query + "ROLLBACK;"))
    types = {"int4": "int32", "text": "text", "bool": "bool", "tid": "tid", "varchar": "varchar"}
    return [{"name": n, "type": types[t], "nullable": True} for n, t in columns]


def reports(exe, sql, path):
    extra = [] if path is None else ["--schema", str(path)]
    for tier in ("typed", "contract", "checked"):
        flags = ["--postgres-typed"] if tier == "typed" else ["--assurance", tier]
        p = subprocess.run([exe, *flags, *extra], input=sql, text=True, capture_output=True, timeout=30)
        doc = strict_json(p.stdout)
        if tier == "typed":
            stmt, = doc["statements"]
            doc = stmt["static"]
            require(p.returncode == 0 and stmt["canonical"], (sql, doc))
        else:
            require(p.returncode == {"valid": 0, "checked": 0, "invalid": 1, "rejected": 1,
                                     "unsupported": 3}[doc["status"]], (sql, doc))
        require(not p.stderr and doc["profile"] == "sqlean-pg16-routine-body-v0.1", (sql, doc))
        yield tier, doc


def check(exe, sql, path, columns=None, state=None):
    for tier, doc in reports(exe, sql, path):
        if state:
            require(doc["status"] == ("rejected" if tier == "checked" else "invalid") and
                    doc["diagnostic"]["code"] == "postgresql." + state, (sql, doc))
        elif columns:
            require(doc["status"] == ("checked" if tier == "checked" else "valid")
                    and doc["routineOutputColumns"] == columns, (sql, doc, columns))
        else:
            require(doc["status"] == "unsupported", (sql, doc))


def check_closed(pg, exe, tmp):
    """The snapshot is exhaustive for the two spellings of this function only."""
    path = tmp / "closed.json"
    open_path = tmp / "open.json"
    open_path.write_text(json.dumps({"tables": [], "tableFunctions": [SIGNATURE]}))
    def write(entries, paths):
        path.write_text(json.dumps({"tables": [], "tableFunctions": entries, "closedTableFunctions": paths}))
    names = [[CALLEE], ["public", CALLEE]]
    write([SIGNATURE], names)
    count = 0
    def forms(q):
        return q, subprocess.run([exe, "--postgres"], input=q, text=True, capture_output=True,
                                 timeout=30, check=True).stdout.strip()
    for args, state in [
        ("p, k, 1::smallint", None),
        ("p::varchar, k, 1", None),
        ("p, '4', 1", None),
        ("p, NULL, 1", None),
        ("p, k, '1_000'", None),
        ("p, 'x', 1", "22P02"),
        ("p, '2147483648', 1", "22003"),
        ("p, k, 1::bigint", "42883"),
        ("false, k, 1", "42883"),
        ("p, k", "42883"),
        ("p, false, 'not an integer'", "42883"),
        ("missing, 'not an integer', 1", "42703"),
    ]:
        for name in (CALLEE, "public." + CALLEE):
            source = WRAPPER.replace(CALLEE + "(p,k,1)", name + "(" + args + ")")
            for form in forms(source):
                if state:
                    native(pg, "BEGIN;" + STUB + form.rstrip(";") + ";ROLLBACK", state)
                    check(exe, form, path, state=state)
                else:
                    check(exe, form, path, columns=describe(pg, form))
                count += 1
    for sql, expected in [(q, "42883") for q in declarations() + [WRAPPER]]:
        write([], names)
        for form in forms(sql):
            native(pg, "BEGIN;" + form.rstrip(";") + ";ROLLBACK", expected)
            check(exe, form, path, state=expected)
            count += 1
    for sql in forms(WRAPPER.replace("(p,k,1)", "(false,k,1)")):
        check(exe, sql, open_path)
        write([SIGNATURE], [["public", CALLEE]])
        check(exe, sql, path)
        write([SIGNATURE,SIGNATURE], names)
        check(exe, sql, path)
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    counts = Counter()
    with connection(args) as pg, TemporaryDirectory() as tmp:
        require(native(pg, "SHOW server_version_num") == "160015", "PostgreSQL 16.15 required")
        supplied = Path(tmp) / "functions.json"
        supplied.write_text(json.dumps({"tables": [], "tableFunctions": [SIGNATURE]}))
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        cases = [(q, None) for q in declarations() + ADDITIONAL] + NEGATIVE + OUTSIDE
        for source, state in cases:
            rendered = subprocess.run([args.binary, "--postgres"], input=source, text=True, capture_output=True,
                                      timeout=30, check=True).stdout.strip()
            for form in (source, rendered):
                if state:
                    native(pg, "BEGIN;" + STUB + form.rstrip(";") + ";ROLLBACK", state)
                    check(args.binary, form, supplied, state=None if (source, state) in OUTSIDE else state)
                else:
                    native(pg, "BEGIN;" + form.rstrip(";") + ";ROLLBACK", "42883")
                    check(args.binary, form, None, state="42883")
                    check(args.binary, form, empty)
                    check(args.binary, form, supplied, columns=describe(pg, form))
                counts[state or "described"] += 1
        closed = check_closed(pg, args.binary, Path(tmp))
    print("PASS SQL argument binding in FROM", dict(counts), "closed lookup spellings", closed)


if __name__ == "__main__":
    main()
