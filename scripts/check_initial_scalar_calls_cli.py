#!/usr/bin/env python3
"""Verify stock call selection, including named arguments and type-name casts.

Use Parse and Describe only, even when the target pg_proc entry is volatile.
No generated SQL is sent to Bind or Execute.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PROFILE = "sqlean-pg16-initial-scalar-call-v0.1"
VALUES = [
    "NULL", "'z'", "'0'", "'1'", "'1.2'", "1.234", "1", "1::int8", "true", "NULL::int[]", "'0'::text",
    "'int4'::regtype", "NULL::name", "NULL::bpchar", "NULL::varchar", "NULL::xid8", "NULL::oid",
    "ARRAY[1]", "ARRAY['x']", "'{}'", "'{}'::json", "NULL::point", "NULL::box", "NULL::circle", "NULL::polygon",
]
CALLS = [
    "parse_ident(str => @)", "parse_ident(@)", "parse_ident(@, strict=>false)",
    "parse_ident(strict=>@,str=>'test')", "parse_ident('foo',@)", "array_in(@,23,-1)", "array_in('{}',@,-1)",
    "anyrange_in('[1,2)',@,-1)", "pg_replication_origin_create(@)", "width_bucket(@, ARRAY[0,1,2])",
    "xpath('/',@)", "cotd(@)", "point(1,@)", "circle(@,1)", "circle(point(1,2),@)", "box(point(1,2),@)",
    "polygon(@)",
]
ATOMS = [
    "'1 2 3'::int2vector", "'0 42 65536'::oidvector", "'1.2.3.4/8'::inet", "'00:11:22:33:44:55'::macaddr",
    "'00:11:22:33:44:55:66:77'::macaddr8", "'1/FF'::pg_lsn", "'5.25'::money", "'int4'::regtype", '\'a\'::"char"',
]


def cases():
    for arg in ATOMS:
        for pattern in ("array_to_json(@)", "hash_array(@)", "format_type(@)", "format_type(array[@])", "unnest(@)"):
            yield "select " + pattern.replace("@", arg)
    for value in VALUES:
        for pattern in CALLS:
            yield "select " + pattern.replace("@", value)


def typed(exe, inputs, schema=None):
    for pos in range(0, len(inputs), 12):
        rows = inputs[pos:pos + 12]
        text = "\n".join(s.rstrip(";") + ";" for s in rows)
        p = subprocess.run([exe, "--postgres-typed", *(["--schema", schema] if schema else [])],
                           text=True, input=text, capture_output=True, check=True, timeout=60)
        statements = json.loads(p.stdout)["statements"]
        require(len(statements) == len(rows), ("wrong statement count", pos))
        yield from statements


def compare(conn, cache, sql, model):
    native = observe(conn, sql, cache)
    if native["status"] == "described":
        require(model["status"] == "valid", (sql, model, native))
        (name, ty), = native["columns"]
        col, = model["outputColumns"]
        require(name == col["name"] and same_type(col["type"], ty), (sql, model, native))
        if model["profile"] == PROFILE:
            require(col["nullable"] and model["catalogUnchanged"], (sql, model))
        return ("ok", name, ty)
    code = model.get("diagnostic", {}).get("code", "")
    require(native["status"] == "prepare_error" and model["status"] == "invalid", (sql, model, native))
    if model["profile"] == PROFILE or code.startswith("postgresql."):
        require(code == "postgresql." + native["sqlstate"], (sql, model, native))
    return ("error", native["sqlstate"])


def main():
    import psycopg
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument("--binary", type=Path, default=EXE)
    opts.add_argument("--local-bin", type=Path, required=True)
    args = opts.parse_args()
    inputs = list(cases())
    require(len(set(inputs)) == len(inputs) == 470, "changed input family")
    rows = list(typed(args.binary, inputs))
    canon = [r["canonical"] for r in rows]
    counts = Counter()
    changes = []
    cache = {}
    with connection(args) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
            autocommit=True, options="-c default_transaction_read_only=on") as conn:
        require(conn.info.server_version == 160015, "requires PostgreSQL 16.15")
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for sql, row, printed, explicit in zip(inputs, rows, typed(args.binary, canon),
                                                 typed(args.binary, inputs, empty), strict=True):
            model = row["static"]
            observed = compare(conn, cache, sql, model)
            require(compare(conn, cache, row["canonical"], printed["static"]) == observed, sql)
            require(printed["canonical"] == row["canonical"] and
                    model["profile"] == printed["static"]["profile"], sql)
            if model["profile"] == PROFILE:
                require(explicit["static"]["status"] == "unsupported", (sql, explicit))
                counts[observed[0]] += 1
                changes.append((sql, row["canonical"], observed))
        for sql in ["select box(point(1,2),'1e2000')", "select circle('1e-600',1)",
                    "select point(13,2.5) as p", "select pg_catalog.circle(point(2,3),1) as c"]:
            row = next(typed(args.binary, [sql]))
            facts = compare(conn, cache, sql, row["static"])
            other = next(typed(args.binary, [row["canonical"]]))
            require(compare(conn, cache, row["canonical"], other["static"]) == facts, sql)
        for sql in ["select point(1,absent())", "select polygon('1,2')",
                    "select absent.parse_ident(1)", "select parse_ident(foo=>1)",
                    "select parse_ident(1) from missing"]:
            require(next(typed(args.binary, [sql]))["static"]["profile"] != PROFILE, sql)
    digest = hashlib.sha256(json.dumps(changes, separators=(",", ":")).encode()).hexdigest()
    print(len(rows), counts, digest)
    require(counts == {"ok": 44, "error": 337} and digest == "f6d094c5e5bf07b9d831da119b60aba08f0dfd8ce0b44ba84a8b0d4bd937a9c4", (counts, digest))


if __name__ == "__main__":
    main()
