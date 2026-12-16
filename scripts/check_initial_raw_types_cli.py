#!/usr/bin/env python3
"""Check the pinned raw type-name and assignment production pairs in explicit contexts."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_cli import ROOT, connection, sql_literal
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_typed_production_incidence_cli import EMPTY, server_headers
from check_typed_raw_modes_cli import typed

BRIDGE = ROOT / "fixtures/postgresql_grammar/oracle/type_lookup.c"
INPUTS = "20963dbe20521af4fe59881da94c6bc392aabbb5a6797f64164e8ba9c15d2f0e"
OID = {"bool": 16, "name": 19, "int64": 20, "smallInt": 21, "int32": 23, "text": 25,
       "json": 114, "real": 700, "doublePrecision": 701, "char": 1042, "varchar": 1043,
       "time": 1083, "timestamp": 1114, "timestampTZ": 1184, "interval": 1186, "intervalRange": 1186,
       "timeTZ": 1266, "bit": 1560, "varbit": 1562, "numeric": 1700}
ARRAY = {23: 1007, 1043: 1015, 1114: 1115, 1186: 1187, 1560: 1561}
# PostgreSQL datetime field masks, in the order admitted by the interval grammar.
MASK = {"year": 4, "month": 2, "yearToMonth": 6, "day": 8, "hour": 1024, "minute": 2048,
        "second": 4096, "dayToHour": 1032, "dayToMinute": 3080, "dayToSecond": 7176,
        "hourToMinute": 3072, "hourToSecond": 7168, "minuteToSecond": 6144}


def scalar(t):
    if isinstance(t, str):
        return OID[t], -1
    (name, args), = t.items()
    if name == "array":
        elem, mod = scalar(args["element"])
        return ARRAY[elem], mod
    mods = args["modifiers"]
    require(len(mods) <= 1 and (not mods or name != "numeric"), ("unexpected typmod", t))
    mod = mods[0] if mods else -1
    if name in ("varchar", "char") and mods:
        mod += 4
    if name == "intervalRange" or (name == "interval" and mods):
        mask = MASK[args["fields"]] if name == "intervalRange" else 0x7fff
        mod = (mask << 16) | (mod & 0xffff)
    return OID[name], mod


def outcome(result):
    if result["status"] == "invalid":
        require(result["evidence"] == "type-lookup-refutation", result)
        return result["code"].removeprefix("postgresql.")
    require(result["status"] == "valid" and result["evidence"] == "declarative-derivation", result)
    desc = result["result"]
    if "typeName" in desc:
        desc = desc["typeName"]
        oid, mod = scalar(desc["scalar"])
    else:
        oid, mod = desc["typeOid"], desc["typeModifier"]
    require(type(desc["setOf"]) is bool, result)
    return f"{oid}/{mod}/{int(desc['setOf'])}"


def supplied_contexts(binary, checked, tmp, db):
    """Replay every type in a separately supplied, closed type inventory."""
    import psycopg
    schema = tmp / "supplied.json"
    namespaces = [x[0] for x in db.execute("SELECT nspname FROM pg_namespace ORDER BY oid")]
    types = dict(searchPath=["pg_catalog", "public"], enums=[], relations=[],
                 closedNamespaces=["pg_catalog", "public"], database="postgres")
    schema.write_text(json.dumps(dict(EMPTY, typeCatalog=types, rawModeTypeNamespaces=namespaces)))
    empty = tmp / "explicit.json"
    empty.write_text(json.dumps(EMPTY))

    def pair(row):
        sql, rendered, expected = row
        first, second = [typed(binary, "type-name", spelling, "--schema", schema)["static"]
                         for spelling in [sql, rendered]]
        require(first == second and outcome(first) == expected, (row, first, second))
        prior = typed(binary, "type-name", sql, "--schema", empty)["static"]
        if expected == "42601":
            require(outcome(prior) == expected and not prior.get("externalConditions"), (sql, prior))
        elif first.get("profile") == "sqlean-pg16-supplied-typename-v0.1":
            require(first.get("externalConditions") and prior["status"] == "unsupported", (sql, first, prior))
        return prior["status"]

    with ThreadPoolExecutor(4) as pool:
        missing = Counter(pool.map(pair, filter(None, checked)))
    require(missing == {"valid": 103, "invalid": 7, "unsupported": 352}, missing)

    # Shadow a stock type with a user enum. Generated array identity is
    # observed from pg_type, never derived by adding an offset to the OID.
    db.execute("CREATE TYPE public.xml AS ENUM ('a', 'b')")
    db.execute("SET search_path = public, pg_catalog")
    oid, array = db.execute("SELECT oid, typarray FROM pg_type WHERE oid='public.xml'::regtype").fetchone()
    user = dict(schema="public", name="xml", labels=["a", "b"])
    types.update(searchPath=["public", "pg_catalog"], enums=[user],
                 otherTypes=[dict(schema="public", name="_xml")])
    schema.write_text(json.dumps(dict(EMPTY, typeCatalog=types)))
    for sql, expected in [
        ("xml", f"{oid}/-1/0"), ("SETOF xml", f"{oid}/-1/1"), ("public.xml[]", f"{array}/-1/0"),
        ("SETOF postgres.public.xml ARRAY", f"{array}/-1/1"), ("pg_catalog.xml", "142/-1/0"),
        ("xml(2)", "42601"), ("public.xml(DEFAULT)", "42601"), ("public.unknown_name", "42704")
    ]:
        first = typed(binary, "type-name", sql, "--schema", schema)
        for spelling in (sql, first["canonical"]):
            doc = typed(binary, "type-name", spelling, "--schema", schema)["static"]
            require(doc == first["static"], (sql, doc))
            if "enumSchema" in doc.get("result", {}):
                value = doc["result"]
                require(value["enumSchema"] == "public" and value["enumName"] == "xml"
                        and doc["evidence"] == "declarative-derivation", doc)
                observed = f"{array if value['array'] else oid}/{value['typeModifier']}/{int(value['setOf'])}"
            else:
                observed = outcome(doc)
            try:
                actual = db.execute("SELECT pg_temp.lookup(%s)", (spelling,)).fetchone()[0]
            except psycopg.Error as e:
                actual = e.sqlstate
            require(observed == actual == expected, (sql, spelling, doc, actual, expected))
    for sql, change in [
        ("xml", dict(closedNamespaces=["pg_catalog"])), ("unregistered.xml", {}),
        ("unseen", dict(closedNamespaces=["public"])), ("_xml", {}),
        ("pg_temp.unseen", {}), ("other.public.xml", dict(database=None)),
        ("opaque", dict(otherTypes=[dict(schema="public", name="opaque")])),
        ("table_row", dict(relations=[dict(schema="public", name="table_row")]))
    ]:
        partial = {**types, **change}
        if partial.get("database") is None:
            partial.pop("database", None)
        schema.write_text(json.dumps(dict(EMPTY, typeCatalog=partial)))
        doc = typed(binary, "type-name", sql, "--schema", schema)["static"]
        require(doc["status"] == "unsupported", (sql, doc))


def check(binary, bins, tmp):
    import psycopg
    rows = [(r["mode"], r["sql"]) for r in probes() + probes(True)
            if r["mode"] == "type-name" or r["mode"].startswith("plpgsql-assign")]
    require(hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest() == INPUTS,
            "unreviewed type input")
    schema = tmp / "initial.json"
    schema.write_text(json.dumps(dict(EMPTY, rawModeInitialTypes=True)))

    def inspect(row):
        mode, sql = row
        first = typed(binary, mode, sql, "--schema", schema)
        second = typed(binary, mode, first["canonical"], "--schema", schema)
        result = first["static"]
        require(first["canonical"] == second["canonical"] and result == second["static"], (row, first, second))
        if mode == "type-name":
            return sql, first["canonical"], outcome(result)
        require(result["status"] == "invalid" and result["code"] == "typed_mode.unbound_target"
                and result["evidence"] == "no-valid-output", (row, result))
        require(typed(binary, mode, sql)["static"]["status"] == "unsupported", row)
        return None

    with ThreadPoolExecutor(4) as pool:
        checked = list(pool.map(inspect, rows))
    require(checked.count(None) == 8, "assignment count changed")
    library = tmp / "lookup.so"
    subprocess.run(["cc", "-fPIC", "-shared", "-I", server_headers(bins), BRIDGE, "-o", library], check=True)
    counts = Counter()
    with connection(argparse.Namespace(local_bin=bins)) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        db.execute("CREATE FUNCTION pg_temp.lookup(text) RETURNS text AS "
                   + sql_literal(str(library)) + ",'sqlean_type_lookup' LANGUAGE C STRICT")
        for sql, rendered, expected in filter(None, checked):
            for spelling in (sql, rendered):
                try:
                    native = db.execute("SELECT pg_temp.lookup(%s)", (spelling,)).fetchone()[0]
                except psycopg.Error as error:
                    native = error.sqlstate
                require(native == expected, (sql, spelling, native, expected))
            counts["valid" if "/" in expected else expected] += 1
        supplied_contexts(binary, checked, tmp, db)
    require(counts == {"valid": 106, "42704": 340, "3F000": 8, "42601": 7, "0A000": 1}, counts)
    for name in ["absent_type", "trigger", "xml", "unknown"]:
        require(typed(binary, "type-name", name)["static"]["status"] == "unsupported", name)
    for name in ["pg_temp.absent_type", "pg_temp_4.absent_type", "pg_toast_temp_4.absent_type"]:
        require(typed(binary, "type-name", name, "--schema", schema)["static"]["status"] == "unsupported", name)
    for extra in [{"typeCatalog": {"searchPath": ["pg_catalog", "public"], "enums": [], "relations": []}},
                  {"tables": [{"name": "t", "columns": [{"name": "a", "type": "int"}]}]}]:
        schema.write_text(json.dumps({**EMPTY, **extra, "rawModeInitialTypes": True}))
        proc = subprocess.run([binary, "--postgres-typed", "--mode", "type-name", "--schema", schema],
                              input="absent_type", text=True, capture_output=True, timeout=10)
        require(proc.returncode != 0 and "rawModeInitialTypes needs" in proc.stdout + proc.stderr, proc)
    print("PASS: PostgreSQL 16.15 type names", dict(counts), "and eight unbound assignment targets, both spellings")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as temp:
        check(args.binary.resolve(), args.local_bin.resolve(), Path(temp))
