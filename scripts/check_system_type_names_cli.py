#!/usr/bin/env python3
"""System and array names checked against PostgreSQL 16.15 typenameTypeIdAndMod."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_raw_types_cli import BRIDGE
from check_postgresql_cli import sql_literal
from check_postgresql_grammar_cli import require
from check_typed_production_incidence_cli import server_headers
from check_typed_raw_modes_cli import typed

PROFILE = "sqlean-pg16-system-typename-v0.1"
REVIEWED = "f7db961fdb0072787e7d07a45bee41a864b95532fc929dc23c1bebe0109d952c"
# Separate the existing scalar and array derivations from the new lookups.
SCALARS = set("""bool char int8 int2 int2vector int4 oidvector float4 float8 macaddr8 money macaddr inet
    timestamptz timetz bit varbit regtype pg_lsn tsvector tsquery regconfig regdictionary int4range
    numrange tsrange tstzrange daterange int8range jsonpath int4multirange nummultirange tsmultirange
    tstzmultirange datemultirange int8multirange xid8""".split())
MIXED = ["2147483648,'x'", "'x',2147483648", "'x',1+2", "1+2,'x'", "2147483648,1+2",
         "'2147483648x'", "'2_3'", "'0x2'", "'+0x4','-0b10'", "'x',TRUE", "1,'x',1"]
PRIOR = {"xml", "trigger", "unknown"}
PATH = ["public", "pg_catalog", "information_schema"]
CATALOG = dict(database="postgres", searchPath=PATH, closedNamespaces=PATH,
               enums=[], relations=[], otherTypes=[])
NAMES = dict(namespaces=PATH, searchPath=PATH, creationSchema="public",
             createSchemas=["public"], relations=[], types=[])
CONTEXTS = {
    "initial": dict(tables=[], rawModeInitialTypes=True),
    "closed": dict(tables=[], typeCatalog=CATALOG),
    "qualified": dict(tables=[]),
    "names": dict(tables=[], tableNamespace=NAMES),
}


def installed(db):
    rows = db.execute("""
        SELECT n.nspname, t.typname, t.oid, t.typarray, a.typname, a.typelem, t.typisdefined
        FROM pg_type t JOIN pg_namespace n ON n.oid = t.typnamespace
        LEFT JOIN pg_type a ON a.oid = t.typarray AND a.typnamespace = t.typnamespace
        WHERE n.nspname IN ('pg_catalog','information_schema')
        ORDER BY n.nspname COLLATE "C", t.typname COLLATE "C"
    """).fetchall()
    types = {oid: (ns, name) for ns, name, oid, *_ in rows}
    names = set(types.values())
    require(len(names) == len(types) == len(rows) == 613, "changed stock type inventory")
    for ns, name, oid, array, companion, element, defined in rows:
        require(defined and (bool(array) == ((ns, "_" + name) in names)), (ns, name, array))
        if array:
            require(companion == "_" + name and element == oid and types[array] == (ns, companion),
                    (ns, name, array, companion, element))
    return types


def native(db, types, text):
    try:
        value, = db.execute("SELECT pg_temp.lookup(%s)", (text,)).fetchone()
    except psycopg.Error as exc:
        return exc.sqlstate, None
    oid, mod, many = map(int, value.split("/"))
    ns, name = types[oid]
    result = dict(schema=ns, name=name, setOf=bool(many), typeModifier=mod)
    # OIDs assigned by genbki and initdb can vary independently of the name.
    if oid < 10000:
        result["typeOid"] = oid
    return "00000", result


def stock(types):
    for ns, name in types.values():
        q = f'{ns}."{name}"'
        for array in [False, True]:
            before = ns == "pg_catalog" and name in SCALARS
            prior = ns == "pg_catalog" and name in PRIOR and not array
            if not before and not prior:
                yield "initial", q + ("[]" if array else "")
            if not prior:
                yield "closed", f'SETOF postgres.{q}' + ("[2][]" if array else "")
            if not before and ns == "pg_catalog":
                yield "qualified", q + (" ARRAY[3]" if array else "")
    for name in ["pg_type", "pg_attribute", "views", "columns", "_pg_foreign_tables",
                 "_pg_authid", "pg_ddl_command", "anycompatiblearray", "_numeric"]:
        for tail in ["", "[]"]:
            yield "names", f'SETOF "{name}"' + tail


def check(args, paths, case):
    key, sql = case
    path = paths[key]
    left = typed(args.binary, "type-name", sql, "--schema", path)
    right = typed(args.binary, "type-name", left["canonical"], "--schema", path)
    require(left["node"] == right["node"] and left["static"] == right["static"]
            and left["canonical"] == right["canonical"], (key, sql, left, right))
    return left["canonical"], left["static"]


def compare(sql, doc, state, result):
    require(doc.get("profile") == PROFILE and doc["externalConditions"], (sql, doc))
    if state == "00000":
        require(doc["status"] == "valid" and doc["result"] == result
                and doc["evidence"] == "declarative-derivation", (sql, result, doc))
    else:
        require(doc["status"] == "invalid" and doc["code"] == "postgresql." + state
                and doc["evidence"] == "type-lookup-refutation", (sql, state, doc))


def modifiers():
    # Additional lookups with supported integer typmod input. The explicit
    # database qualifier requires a matching registered database.
    examples = {"_numeric": ["10,2", "2,-3", "3,1100"],
                "interval": ["1", "2", "4", "5", "32767", "32767,-1", "32767,9"],
                "pg_type": ["1", "2,3"]}
    for name, values in examples.items():
        for args in values:
            yield "closed", f"postgres.pg_catalog.{name}({args})"
    for key in ["initial", "qualified"]:
        for name in ["_int8", "pg_authid", "_numeric", "_time", "_interval", "anyelement"]:
            for args in ["3", "2,3"]:
                yield key, f"pg_catalog.{name}({args})"
    for args in MIXED:
        yield "initial", f"pg_catalog._numeric({args})"


def corrections():
    for args in MIXED:
        yield f"pg_catalog._numeric({args})", "42704"
    for name in ["numeric", "varchar", "bpchar", "bit", "varbit", "time", "timetz",
                 "timestamp", "timestamptz", "interval"]:
        for args in ["2", "0", "4,2", "4,-2", "'x'", "2147483648"]:
            yield f"pg_catalog._{name}({args})", "42704"
    for name in ["pg_catalog.pg_type", "information_schema.views"]:
        for args in ["3", "'x'"]:
            yield f"{name}({args})", "42704"
    for text in ["_pg_foreign_tables(3)", "pg_catalog.trigger(3)", "pg_catalog.pg_type(7) ARRAY"]:
        yield text, "42704"
    for arg in ["0", "2", "3", "4", "2,3", "32767", "32767,4", "32767,9", "6144", "5"]:
        yield f"pg_catalog.interval({arg})", "22023" if "," in arg else "00000"


def existing(args, db, types, paths):
    # These 77 controls complete both initial-catalog forms of all 613 names.
    plain = dict(bool="bool", int2="smallInt", int4="int32", int8="int64",
                 float4="real", float8="doublePrecision")
    time = dict(timetz="timeTZ", timestamptz="timestampTZ", bit="bit", varbit="varbit")
    atoms = dict(char="internalChar", pg_lsn="pgLsn")
    for name in sorted(SCALARS | PRIOR):
        for array in ([False] if name in PRIOR else [False, True]):
            text = f'pg_catalog."{name}"' + ("[]" if array else "")
            canon, doc = check(args, paths, ("initial", text))
            state, desc = native(db, types, text)
            require(state == "00000" and (state, desc) == native(db, types, canon), text)
            require(desc["schema"] == "pg_catalog" and desc["name"] == ("_" if array else "") + name
                    and desc["typeModifier"] == -1 and not desc["setOf"], desc)
            if name in PRIOR:
                expected = dict(typeOid=desc["typeOid"], setOf=False, typeModifier=-1)
            else:
                scalar = plain.get(name, dict(catalogAtom=dict(atom=atoms.get(name, name))))
                if name in time:
                    scalar = {time[name]: dict(modifiers=[])}
                if array:
                    scalar = dict(array=dict(element=scalar))
                expected = dict(typeName=dict(scalar=scalar, setOf=False))
            require(doc["status"] == "valid" and doc["result"] == expected, (text, doc, expected))


def controls(args, db, root, types, paths):
    corrected = []
    for text, before in corrections():
        canon, doc = check(args, paths, ("closed", text))
        state, desc = native(db, types, text)
        require((state, desc) == native(db, types, canon), text)
        if args.baseline:
            if before == "00000":
                p = int(text.split("(")[1][:-1])
                require(doc["status"] == "valid" and
                        doc["result"]["typeName"]["scalar"] == {"interval": {"modifiers": [min(6, p)]}}, doc)
                require(state != "00000" or desc["typeModifier"] != (32767 << 16) + min(6, p), text)
            else:
                require(doc["status"] == "invalid" and doc["code"] == "postgresql." + before
                        and before != state, (text, doc, state))
        else:
            compare(text, doc, state, desc)
        corrected.append([text, canon, before, state, desc])
    for text in ["SETOF pg_catalog._numeric(4,2)[]", "pg_catalog.trigger(4)[]"]:
        canon, doc = check(args, paths, ("closed", text))
        require(doc["code"] == "postgresql.42704" and native(db, types, text) ==
                native(db, types, canon) == ("42704", None), doc)
    canon, doc = check(args, paths, ("closed", "INTERVAL(3)"))
    require(doc["result"]["typeName"]["scalar"] == {"interval": {"modifiers": [3]}}
            and native(db, types, canon)[1]["typeModifier"] == (32767 << 16) + 3, doc)
    # The conditional fallback must leave an explicit open path alone.
    paths["open"] = root / "open.json"
    paths["open"].write_text(json.dumps(dict(tables=[], rawModeInitialTypes=False)))
    for text in ["xml[]", "pg_type", "information_schema.views", "postgres.pg_catalog.pg_type"]:
        require(check(args, paths, ("open", text))[1]["status"] == "unsupported", text)
        canon, doc = check(args, paths, ("qualified", text))
        if args.baseline:
            require(doc["status"] == "unsupported", text)
            continue
        require(doc["profile"] == "sqlean-pg16-standalone-typename-v0.1" and doc["externalConditions"]
                and doc["staticContract"]["kind"] == "type-lookup", doc)
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL search_path = pg_catalog, public")
            require(native(db, types, text) == native(db, types, canon) ==
                    ("00000", doc["result"]), (text, doc))
    for ctx in [
            dict(typeCatalog=dict(CATALOG, closedNamespaces=["pg_catalog"])),
            dict(typeCatalog=dict(CATALOG, closedNamespaces=["public"])),
            dict(typeCatalog=dict(CATALOG, otherTypes=[dict(schema="public", name="pg_type")])),
            dict(typeCatalog=dict(CATALOG, relations=[dict(schema="public", name="pg_type")])),
            dict(tableNamespace=dict(NAMES, types=[["public", "pg_type"]])),
            dict(tableNamespace=dict(NAMES, relations=[["public", "pg_type"]]))]:
        paths["partial"] = root / "partial.json"
        paths["partial"].write_text(json.dumps(dict(tables=[], **ctx)))
        require(check(args, paths, ("partial", "pg_type[]"))[1]["status"] == "unsupported", ctx)
    return corrected


def verify(args, db, root, types):
    paths = {}
    for key, ctx in CONTEXTS.items():
        paths[key] = root / (key + ".json")
        paths[key].write_text(json.dumps(ctx))
    db.execute("SET search_path = public, pg_catalog, information_schema")
    existing(args, db, types, paths)
    corrected = controls(args, db, root, types, paths)
    work = list(stock(types)) + list(modifiers())
    require(len(set(work)) == len(work), "repeated stock case")
    require(len(SCALARS) * 2 + len(PRIOR) == 77 and
            sum(key == "initial" for key, _ in stock(types)) + 77 == len(types) * 2,
            "initial system coverage drift")
    seen = []
    counts = Counter()
    with ThreadPoolExecutor(3) as pool:
        for (key, sql), (rendered, doc) in zip(work, pool.map(lambda c: check(args, paths, c), work), strict=True):
            state, result = native(db, types, sql)
            require((state, result) == native(db, types, rendered), (key, sql, rendered))
            if args.baseline:
                require(doc["status"] == "unsupported", (key, sql, doc))
            else:
                compare(sql, doc, state, result)
            seen.append([key, sql, rendered, state, result])
            counts[state] += 1
    print("System type names", len(seen), dict(sorted(counts.items())),
          "corrections", len(corrected), digest([seen, corrected]))
    require(digest([seen, corrected]) == REVIEWED, "system type lookup drift")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        root = Path(tmp)
        library = root / "lookup.so"
        subprocess.run(["cc", "-fPIC", "-shared", "-I", server_headers(args.local_bin),
                        BRIDGE, "-o", library], check=True)
        db.execute("CREATE FUNCTION pg_temp.lookup(text) RETURNS text AS "
                   + sql_literal(str(library)) + ",'sqlean_type_lookup' LANGUAGE C STRICT")
        verify(args, db, root, installed(db))


if __name__ == "__main__":
    main()
