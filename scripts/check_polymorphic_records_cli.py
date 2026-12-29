#!/usr/bin/env python3
"""Check anonymous record calls in SELECT targets and FROM on PostgreSQL 16.15."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_from_cli import filter_control, order_control, pagination_control
from check_polymorphic_obligations_cli import BASE, typed
from check_polymorphic_source_calls import population
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, definition, observe


PINNED = {
    532: "8ac5fa4bcb9d4b0365d4ec19ad4b74b6d60d9460deff3c0bc060a0e294283eea",
    550: "8a193b76b0789a47c0ed6d658678c5e558bf81632a92cd1f90936d572284d3b1",
}
TYPES = {"int32": "integer", "bool": "boolean", "varchar(5)": "character varying(5)"}
INPUTS = "71578c5a907e89f4a0cf60e93e7f0e28ac111e1323afdf1045b3cf4ed81220c2"
EXPECTED = {"00000": 153, "42P13": 77, "42883": 67, "42601": 64,
            "42804": 43, "42701": 38, "42P16": 2, "42P10": 2}


def functions(binary):
    rows = [r for r in population(json.loads(BASE.read_bytes()), "sql")
            if r["source"].endswith("/rangefuncs.sql") and r["line"] in PINNED]
    require({r["line"]: r["sqlSha256"] for r in rows} == PINNED and len(rows) == 2, rows)
    for r in rows:
        source = definition(r)
        item = typed(binary, source)
        require(hashlib.sha256(item["canonical"].encode()).hexdigest() == r["canonicalSha256"], r)
        yield str(r["line"]), source, item["canonical"]
    for mode in ("", "STRICT"):
        name = "pairs" if not mode else "spairs"
        source = (f"CREATE FUNCTION {name}(a anyarray) RETURNS record LANGUAGE sql {mode} "
                  "AS 'SELECT 1 AS first, $1[1] AS item'")
        yield name, source, typed(binary, source)["canonical"]
    for typ in ("anyelement", "anycompatible"):
        name = "simple_row" if typ == "anyelement" else "common_row"
        source = (f"CREATE FUNCTION {name}(a {typ}, b {typ} DEFAULT NULL) RETURNS record "
                  "LANGUAGE sql AS 'SELECT $1 AS a, $2 AS b'")
        yield name, source, typed(binary, source)["canonical"]


def ranges(call):
    for suffix in ("", " AS r(i int,v int)", " AS (i bigint, v text)", " AS r(i int,v bool)",
                   " AS r(i int,v varchar(5))", " AS r(i int)", " AS r(i int,v int,z text)",
                   " AS r(i int,i text)", " WITH ORDINALITY AS t(i int,x int)"):
        yield "SELECT * FROM " + call + suffix
    yield f"SELECT * FROM LATERAL ROWS FROM ({call} AS (i int, v text)) WITH ORDINALITY AS q(a,b,n)"


def cases(key):
    if key in ("common_row", "simple_row"):
        for args in ("a=>1", "b=>NULL,a=>ARRAY[1]", "b=>1::bigint,a=>1", "a=>1,b=>true",
                     "a=>NULL, b=>NULL", "1,b=>1", "b=>2,a=>3", "a=>'v'::text", "a=>1,a=>1",
                     "a=>1,2", "missing=>1", "a=>true", "b=>1", "b=>ARRAY[1],a=>2"):
            call = f"public.{key}({args})"
            for suffix in (" AS t(a int,b int)", " AS t(a text,b text)", " AS t(a int,a text)"):
                yield f"SELECT * FROM {call}{suffix}"
        for args in ("a=>1", "b=>2,a=>1", "a=>true", "a=>'v'::text"):
            yield f"SELECT public.{key}({args})"
        return
    upstream = key in ("532", "550")
    name = "array_to_set" if upstream else key
    for arg in ("ARRAY[1,NULL]", "ARRAY['v']", "ARRAY[true]", "ARRAY[1::bigint]", "NULL::int[]",
                "ARRAY[]::integer[]", "NULL", "true"):
        call = f"public.{name}(" + ("" if upstream else "a=>") + arg + ")"
        yield from ranges(call)
        if arg.startswith("ARRAY"):
            yield "SELECT " + call
    if upstream:
        return
    call = f"public.{name}(a:=ARRAY[2])"
    for tail in (" AS (a SETOF int,b text)", " AS t(a int, b numeric(6,2))", " AS t(i,v)"):
        yield "SELECT * FROM " + call + tail
    for spec in (" AS q(a,b,c)", " AS q(a int,b text)", " WITH ORDINALITY AS q(x,y)"):
        yield f"SELECT * FROM ROWS FROM ({call} AS (k int,v text)){spec}"
    yield f"SELECT * FROM ROWS FROM ({call}) AS r(i int,v text)"


def field_types(db, source, call):
    """Read the OID of each record field directly from the native binary result."""
    with db.transaction(force_rollback=True):
        db.execute(source, prepare=False)
        query = "SELECT record_send(x) FROM (" + call + " AS x) AS t WHERE x IS DISTINCT FROM NULL"
        rows = db.execute(query).fetchall()
        result = []
        for value, in rows:
            count, = struct.unpack_from("!i", value)
            position = 4
            types = []
            for _ in range(count):
                oid, size = struct.unpack_from("!Ii", value, position)
                position += 8 + max(0, size)
                types.append(db.execute("SELECT format_type(%s::oid,NULL)", (oid,)).fetchone()[0])
            require(position == len(value), call)
            result.append(types)
        return result


def descriptor(db, source, call):
    """Include the typmods discarded by format_type(oid, NULL) in observe()."""
    with db.transaction(force_rollback=True):
        db.execute(source, prepare=False)
        cursor = db.execute(call, prepare=False)
        return [[col.name, db.execute("SELECT format_type(%s::oid,%s)",
                 (col.type_code, cursor.pgresult.fmod(i))).fetchone()[0]]
                for i, col in enumerate(cursor.description)]


def compare(args, db, path, key, forms, call):
    path.write_text(json.dumps(dict(tables=[], routineNamedCall=call)))
    pair = [observe(db, q, call) for q in forms]
    a, b = pair
    require(a == b, (call, pair))
    state = a["sqlstate"]
    ok = state == "00000"
    context = (key, call, a)
    docs = [assurance(args.binary, f, tier, path) for f in forms for tier in ("contract", "checked")]
    if args.baseline:
        require(all(d["status"] == "unsupported" and "recordCall" not in d for d in docs), (context, docs[0]))
        return state
    expected = ["valid", "checked"] if ok else ["invalid", "rejected"]
    require([d["status"] for d in docs] == expected * 2, (context, docs[0]))
    doc = docs[0]
    info = doc.get("recordCall")
    named = doc.get("namedCall")
    require(named and all(d.get("recordCall") == info and d.get("namedCall") == named for d in docs), context)
    if key == "pairs" and ("ARRAY[1,NULL]" in call or "a=>true" in call):
        for form in forms:
            script = typed(args.binary, form, path)["static"]
            body = script.get("bodyAssurance", script)
            require(body["status"] == doc["status"] and body.get("recordCall") == info and
                    body.get("namedCall") == named, (context, script))
    if ok:
        require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2,
                (context, doc))
    else:
        require(doc["diagnostic"]["code"] == "postgresql." + state and
                all(d["diagnostic"] == doc["diagnostic"] for d in docs), (context, doc))
    if named["stage"] != "bound":
        require(not ok and named["sqlstate"] == state and info is None, (context, doc))
        return state
    require(info, (context, doc))
    if state == "42P13":
        require("columns" in info, (context, doc))
    elif not ok:
        require(info.get("sqlstate") == state, (context, doc))
    elif call.startswith("SELECT *"):
        seen = [[c["name"], TYPES.get(c["type"], c["type"])] for c in info["visibleColumns"]]
        for form in forms:
            require(seen == descriptor(db, form, call), (context, info))
        if info["withOrdinality"]:
            require(info["visibleColumns"][-1] == {"name": "n" if "q(a,b,n)" in call else "ordinality",
                                                   "type": "bigint", "nullable": False}, info)
        if key in ("532", "spairs") and "NULL::int[]" in call:
            require(all(d.get("routineBodySkipped") for d in docs), (context, doc))
        else:
            require(all(d.get("routineOutputColumns") == info["columns"] and
                        not d.get("routineBodySkipped") for d in docs), (context, doc))
    else:
        require(a["fields"][0][1] == "record" and "inferredTypes" in info, (context, info))
        require(all(d.get("routineOutputColumns") in ([], None) for d in docs), (context, doc))
        for form in forms:
            native = field_types(db, form, call)
            require(len(native) == len(a["rows"]) and all(ts == info["inferredTypes"] for ts in native),
                    (context, info, native))
    return state


def boundaries(args, db, path, forms):
    call = "public.pairs(ARRAY[1])"
    query = "SELECT * FROM " + call + " AS t(i int,v int)"
    filter_control(args, db, path, forms, query + " WHERE false", "empty")
    order_control(args, db, path, forms, query + " WHERE false ORDER BY 1")
    order_control(args, db, path, forms, query + " ORDER BY 1")
    pagination_control(args, db, path, forms, query + " WHERE false ORDER BY 1 LIMIT 1")
    pagination_control(args, db, path, forms, query + " ORDER BY 1 LIMIT 1")
    bad = [dict(routineNamedCall=q) for q in (
        query.replace("public.", "other."), query.replace("public.", ""),
        query.replace("v int", "v local_type"), query.replace("v int", 'v text COLLATE "C"'),
        query + " ORDER BY 1 LIMIT 1+1", query + "; SELECT 1",
        f"SELECT * FROM ROWS FROM ({call} AS (i int,v int), {call} AS (j int,w int))",
        "SELECT public.pairs(a=>x)", "SELECT public.pairs(a=>ARRAY[1]), false",
    )]
    bad.extend([dict(routineNamedCall=query, plpgsqlExpectedRecord=[]),
                dict(routineNamedCall=query, routineInvocationTypes=["integer[]"])])
    for fields in bad:
        path.write_text(json.dumps(dict(tables=[], **fields)))
        for form in forms:
            for tier in ("contract", "checked"):
                doc = assurance(args.binary, form, tier, path)
                require(doc["status"] == "unsupported" and "recordCall" not in doc, (fields, doc))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    counts = Counter()
    inputs = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        path = Path(tmp) / "schema.json"
        for key, src, rendered in functions(args.binary):
            require(typed(args.binary, src)["ast"] == typed(args.binary, rendered)["ast"], key)
            if key == "pairs":
                boundaries(args, db, path, (src, rendered))
            for call in cases(key):
                inputs.append((key, call))
                state = compare(args, db, path, key, (src, rendered), call)
                counts[state] += 1
    require(len(inputs) == len(set(inputs)) and
            hashlib.sha256(json.dumps(sorted(inputs, key=lambda pair: pair[0])).encode()).hexdigest()
            == INPUTS, "record caller inputs changed")
    require(counts == EXPECTED, counts)
    print("PostgreSQL 16.15 SQL record caller pairs", len(inputs),
          "prior unsupported" if args.baseline else "decided", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
