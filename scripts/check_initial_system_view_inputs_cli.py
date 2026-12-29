#!/usr/bin/env python3
"""Measure native view descriptors and their FROM functions separately from static decisions."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_bootstrap_cli import fingerprint, sha, sources
from check_postgresql_grammar_cli import require

SOURCE = "system_views.sql"
LINES = {380, 400, 407, 649, 684, 844, 872, 911, 961, 974, 984, 1157, 1178, 1196, 1223, 1258, 1275, 1318}
PAIRS = "b43f7325c0e0af45ae698c55fde5c29b99303186e49835caa4c6fe720d98f89b"
NATIVE = "86113882f734db8ecd242d6f304f9fb5621f0f75de843f9817c6481d8d44fadb"


def range_calls(node):
    if isinstance(node, list):
        for child in node:
            yield from range_calls(child)
    elif isinstance(node, dict):
        if node.get("constructor") == "rangeFunction":
            call = node["call"]
            name, = call["name"]
            require(call["constructor"] == "call" and not node["ordinality"], node)
            yield name, len(call["args"])
        for child in node.values():
            yield from range_calls(child)


def pairs(binary, bins, path):
    rows = [r for r in sources(bins) if r["source"] == SOURCE and r["line"] in LINES]
    first = typed(binary, path, [r["sql"] for r in rows], None)
    second = typed(binary, path, [r["canonical"] for r in first], None)
    texts, calls = [], {}
    for r, a, b in zip(rows, first, second, strict=True):
        view = a["ast"]["view"]["command"]["create"]
        require(view["schema"] is None and a["ast"] == b["ast"] and a["canonical"] == b["canonical"], r)
        name = view["name"]
        texts.append((r["line"], name, r["sql"], a["canonical"]))
        calls[name] = list(range_calls(view["query"]))
    require(len(texts) == len(calls) == 18 and fingerprint(texts) == PAIRS, "unexpected view SQL")
    require(sum(bool(v) for v in calls.values()) == 16, calls)
    return texts, calls


def functions(db, calls):
    names = sorted({name for entries in calls.values() for name, _ in entries})
    rows = db.execute("""
        SELECT oid::int, proname, proargtypes::oid[]::int[], prorettype::int, proretset,
               pronargdefaults, proallargtypes::int[], proargmodes, proargnames
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND proname::text=ANY(%s)
        ORDER BY proname,oid""", (names,)).fetchall()
    require(len(rows) == len(names) == 9 and sorted(r[1] for r in rows) == names, names)
    result = {}
    for oid, name, args, ret, many, defaults, types, modes, labels in rows:
        require(ret == 2249 and defaults == 0 and set(modes) <= {"i", "o"}, name)
        require([t for t, m in zip(types, modes, strict=True) if m == "i"] == args, name)
        out = [dict(name=n, typeOid=t) for t, m, n in zip(types, modes, labels, strict=True) if m == "o"]
        require(all(v["name"] for v in out), name)
        result[name] = dict(oid=oid, inputs=args, result=ret, returnsSet=many, outputs=out)
    for entries in calls.values():
        for name, size in entries:
            require(len(result[name]["inputs"]) == size, (name, size))
    require(sum(len(r["outputs"]) for r in result.values()) == 129, "unexpected OUT fields")
    return result


def columns(db, schema, name):
    rows = db.execute("""
        SELECT a.attnum,a.attname,a.atttypid::int,a.atttypmod,a.attcollation::int,a.attnotnull
        FROM pg_class c JOIN pg_namespace n ON n.oid=c.relnamespace
        JOIN pg_attribute a ON a.attrelid=c.oid
        WHERE n.nspname=%s AND c.relname=%s AND c.relkind='v' AND a.attnum>0 AND NOT a.attisdropped
        ORDER BY a.attnum""", (schema, name)).fetchall()
    return [dict(number=i, name=n, typeOid=t, typmod=m, collationOid=c, attnotnull=b)
            for i, n, t, m, c, b in rows]


def replay(bins, texts, calls):
    records = []
    with local_cluster(bins) as db:
        require(db.execute("SELECT current_schema()='public' AND current_schemas(true)='{pg_catalog,public}'"
                           "::name[]").fetchone() == (True,), "unexpected creation schema")
        catalog = functions(db, calls)
        for line, name, sql, canonical in texts:
            expected = columns(db, "pg_catalog", name)
            require(expected and not columns(db, "public", name), name)
            for text in (sql, canonical):
                with db.transaction(force_rollback=True):
                    db.execute(text)
                    actual = columns(db, "public", name)
                    require(actual == expected, (name, actual, expected))
                require(not columns(db, "public", name), ("view leaked", name))
            records.append(dict(line=line, name=name, sqlSha256=sha(sql), canonicalSha256=sha(canonical),
                                functions=[n for n, _ in calls[name]], columns=expected))
    require(sum(len(r["columns"]) for r in records) == 224, "unexpected field count")
    stamp = fingerprint([catalog, records])
    require(stamp == NATIVE, ("unexpected native view descriptors", stamp))
    return catalog, records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres", Path(__file__)]
    hashes = [sha256(p.read_bytes()).hexdigest() for p in files]
    with TemporaryDirectory() as tmp:
        texts, calls = pairs(args.binary, args.local_bin, Path(tmp) / "empty.json")
        catalog, records = replay(args.local_bin, texts, calls)
    require(hashes == [sha256(p.read_bytes()).hexdigest() for p in files], "changed inputs")
    result = dict(source=SOURCE, binarySha256=hashes[0], postgresSha256=hashes[1], driverSha256=hashes[2],
                  serverVersion=160015, pairsSha256=PAIRS, nativeSha256=NATIVE,
                  scope="Native creation and output descriptors only. No static decisions counted.",
                  functions=catalog, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("PostgreSQL 16.15 matched 224 columns for both spellings of 18 views and 129 OUT fields in 9 routines.")


if __name__ == "__main__":
    main()
