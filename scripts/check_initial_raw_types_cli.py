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


def lookup_plan(doc):
    node = doc["node"]["ast"]
    parsed = node.get("named", node.get("modified"))
    target = parsed["type"]
    identifier = target["base"]["name"]["named"]
    qualifiers = parsed.get("leadingNames", [])
    args = parsed.get("modifiers", [])
    require(len(qualifiers) <= 1 and all(a == {"constructor": "setToDefault"} for a in args), doc)
    return dict(name=identifier["identifier"], schema=identifier["schema"],
                database=qualifiers[0] if qualifiers else None, array=bool(target["bounds"] or target["arrayKeyword"]),
                setOf=target["setOf"], modifierCount=len(args))


def shadowed(binary, cases, tmp, pg, library):
    """Install each named type in isolation, including the qualified database case."""
    import psycopg
    from psycopg import sql
    with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                         dbname="postgres", autocommit=True) as setup:
        setup.execute("CREATE DATABASE witness_1")
    counts = Counter()
    path = tmp / "shadow.json"
    with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                         dbname="witness_1", autocommit=True) as db:
        db.execute("CREATE FUNCTION pg_temp.lookup(text) RETURNS text AS "
                   + sql_literal(str(library)) + ",'sqlean_type_lookup' LANGUAGE C STRICT")
        db.execute("SET search_path = public, pg_catalog")
        for source, canonical, plan in cases:
            ns, name = plan["schema"] or "public", plan["name"]
            require(plan["database"] in (None, "witness_1") and ns in ("public", "witness_1", "abort", "authorization"),
                    (source, plan))
            with db.transaction(force_rollback=True):
                if ns != "public":
                    db.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(ns)))
                db.execute(sql.SQL("CREATE TYPE {} AS ENUM ('a','b')").format(sql.Identifier(ns, name)))
                oid, array, generated = db.execute("""
                    SELECT t.oid, a.oid, a.typname
                    FROM pg_type t JOIN pg_namespace n ON t.typnamespace=n.oid
                         JOIN pg_type a ON a.oid=t.typarray
                    WHERE n.nspname=%s AND t.typname=%s
                """, (ns, name)).fetchone()
                scopes = [r[0] for r in db.execute("SELECT nspname FROM pg_namespace ORDER BY oid")]
                catalog = dict(searchPath=["public", "pg_catalog"], database="witness_1",
                               closedNamespaces=list(dict.fromkeys(["public", "pg_catalog", ns])),
                               enums=[dict(schema=ns, name=name, labels=["a", "b"])], relations=[],
                               otherTypes=[dict(schema=ns, name=generated)])
                path.write_text(json.dumps(dict(EMPTY, typeCatalog=catalog, rawModeTypeNamespaces=scopes)))
                expected = "42601" if plan["modifierCount"] else (
                    f"{array if plan['array'] else oid}/-1/{int(plan['setOf'])}")
                for text in (source, canonical):
                    result = typed(binary, "type-name", text, "--schema", path)["static"]
                    if plan["modifierCount"]:
                        require(outcome(result) == "42601", (text, result))
                    else:
                        require(result["status"] == "valid" and result["evidence"] == "declarative-derivation"
                                and result["result"] == dict(enumSchema=ns, enumName=name, array=plan["array"],
                                                             setOf=plan["setOf"], typeModifier=-1), (text, result))
                    try:
                        with db.transaction():
                            actual = db.execute("SELECT pg_temp.lookup(%s)", (text,)).fetchone()[0]
                    except psycopg.Error as exc:
                        actual = exc.sqlstate
                    require(actual == expected, (text, actual, expected))
                counts["invalid" if plan["modifierCount"] else "valid"] += 1
    require(counts == {"valid": 349, "invalid": 3}, counts)



def supplied_contexts(binary, checked, tmp, db, pg, library):
    """Replay every type in a separately supplied, closed type inventory."""
    import psycopg
    schema = tmp / "supplied.json"
    namespaces = [x[0] for x in db.execute("SELECT nspname FROM pg_namespace ORDER BY oid")]
    types = dict(searchPath=["pg_catalog", "public"], enums=[], relations=[],
                 closedNamespaces=["pg_catalog", "public"], database="postgres")
    schema.write_text(json.dumps(dict(EMPTY, typeCatalog=types, rawModeTypeNamespaces=namespaces)))
    empty = tmp / "explicit.json"
    empty.write_text(json.dumps(EMPTY))
    partial = tmp / "open.json"
    partial.write_text(json.dumps(dict(EMPTY, rawModeInitialTypes=False)))

    def pair(row):
        sql, rendered, expected = row
        first, second = [typed(binary, "type-name", spelling, "--schema", schema)["static"]
                         for spelling in [sql, rendered]]
        require(first == second and outcome(first) == expected, (row, first, second))
        doc = typed(binary, "type-name", sql, "--schema", empty)
        prior = doc["static"]
        if expected == "42601":
            require(outcome(prior) == expected and not prior.get("externalConditions"), (sql, prior))
        elif first.get("profile") == "sqlean-pg16-supplied-typename-v0.1":
            require(first.get("externalConditions"), (sql, first, prior))
            plan = lookup_plan(doc)
            require(typed(binary, "type-name", rendered, "--schema", empty)["static"] == prior, (sql, prior))
            fact = prior["staticContract"]
            require(fact["kind"] == "type-lookup" and fact["stage"] == "type-name"
                    and fact["obligations"] and fact["conditions"] and all(fact[k] == v for k, v in plan.items()),
                    (sql, plan, fact))
            if plan["modifierCount"]:
                require(prior["status"] == "invalid" and prior["code"] == "typed_mode.invalid_modifier"
                        and prior["evidence"] == "no-valid-output" and expected in ("42704", "3F000"),
                        (sql, prior, expected))
            else:
                require(outcome(prior) == expected and prior.get("externalConditions") and
                        prior.get("profile") == "sqlean-pg16-standalone-typename-v0.1", (sql, prior))
                for text in (sql, rendered):
                    conditional = typed(binary, "type-name", text, "--schema", partial)["static"]
                    require(conditional["status"] == "unsupported" and
                            conditional["code"] == "typed_mode.coverage" and
                            conditional["staticContract"] == fact and "result" not in conditional,
                            (text, conditional))
            return prior["status"], (sql, rendered, plan)
        return prior["status"], None

    with ThreadPoolExecutor(4) as pool:
        reports = list(pool.map(pair, filter(None, checked)))
    actual = Counter(status for status, _ in reports)
    require(actual == {"valid": 106, "invalid": 356}, actual)
    require(sum(1 for _, case in reports if case and not case[2]["modifierCount"]) == 349, actual)
    shadowed(binary, [case for _, case in reports if case], tmp, pg, library)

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


def standalone_controls(binary, tmp, db):
    """Check namespace order and aliases away from the grammar witnesses."""
    import psycopg
    stock, partial = tmp / "tables.json", tmp / "open-tables.json"
    stock.write_text(json.dumps(dict(tables=[])))
    partial.write_text(json.dumps(dict(tables=[], rawModeInitialTypes=False)))
    cases = {
        "missing_type": "42704", 'public."Odd name"[]': "42704",
        "SETOF public.x ARRAY[4]": "42704", "pg_catalog.missing": "42704",
        "missing_ns.t": "3F000", "postgres.missing_ns.t": "3F000",
        '"DB".pg_catalog.xml': "0A000", "other.missing_ns.ty": "0A000",
        "postgres.pg_catalog.unknown": "705/-1/0", "SETOF xml[]": "143/-1/1",
        "trigger[]": "42704", "unknown[]": "42704",
    }
    for text, expected in cases.items():
        source = typed(binary, "type-name", text, "--schema", stock)
        doc = source["static"]
        require(outcome(doc) == expected and doc["externalConditions"]
                and doc["profile"] == "sqlean-pg16-standalone-typename-v0.1", (text, doc))
        for sql in (text, source["canonical"]):
            require(typed(binary, "type-name", sql, "--schema", stock)["static"] == doc, sql)
            unresolved = typed(binary, "type-name", sql, "--schema", partial)["static"]
            require(unresolved["status"] == "unsupported" and
                    unresolved["staticContract"] == doc["staticContract"], (sql, unresolved))
            try:
                native = db.execute("SELECT pg_temp.lookup(%s)", (sql,)).fetchone()[0]
            except psycopg.Error as err:
                native = err.sqlstate
            require(native == expected, (sql, native, expected))
    for name in ("pg_temp.t", "pg_temp_7.t", "pg_toast_temp_7.t"):
        require(typed(binary, "type-name", name, "--schema", stock)["static"]["status"] ==
                "unsupported", name)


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
        standalone_controls(binary, tmp, db)
        supplied_contexts(binary, checked, tmp, db, pg, library)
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
