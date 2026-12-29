#!/usr/bin/env python3
"""Check independent registrations of stock PostgreSQL 16.15 internal functions."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_language_routines_cli import PROC_ROW
from check_postgresql_bootstrap_cli import sources, fingerprint, sha
from check_postgresql_grammar_cli import require

EMPTY = {"tables": []}
SOURCE = "system_functions.sql"
PAIRS = "7aa868cd34b32c3dde703b2a9b8e84bd74bb1a2ea30c53207d7e55f4c1906bdb"
NATIVE = "014aca7b1e369ca7d7c635eca588977e138d51bfca72dec01f77a9bc3f7d839f"
CONTROLS = [
    "CREATE FUNCTION public.gaussian(mean float8 DEFAULT 0.0, stddev double precision DEFAULT 1) "
    "RETURNS float8 LANGUAGE internal AS 'drandom_normal';",
    "CREATE FUNCTION public.sleep_copy(integer, int8 DEFAULT 6) RETURNS boolean "
    "LANGUAGE internal AS 'pg_terminate_backend';",
    "CREATE FUNCTION copy_path(jsonb,jsonpath,jsonb DEFAULT '{}',boolean DEFAULT false) "
    "RETURNS boolean LANGUAGE internal AS 'jsonb_path_exists';",
    "CREATE FUNCTION copy_form(text,text DEFAULT 'NFD') RETURNS text LANGUAGE internal AS 'unicode_normalize_func';",
    "CREATE FUNCTION copy_promote(boolean, int DEFAULT 42) RETURNS boolean LANGUAGE internal AS 'pg_promote';",
    "CREATE FUNCTION copy_json(anyelement,json,boolean) RETURNS SETOF anyelement "
    "LANGUAGE internal AS 'json_populate_recordset';",
    "CREATE FUNCTION public.copy_changes(name,pg_lsn,int,VARIADIC options text[] DEFAULT '{}',"
    "OUT lsn pg_lsn,OUT xid xid,OUT data text) RETURNS SETOF record "
    "LANGUAGE INTERNAL VOLATILE ROWS 1000 COST 1000 AS 'pg_logical_slot_get_changes';",
    "CREATE FUNCTION public.stop_copy(boolean DEFAULT true,OUT lsn pg_lsn,OUT labelfile text,OUT spcmapfile text) "
    "RETURNS record LANGUAGE internal AS 'pg_backup_stop';",
]


def pairs(binary, bins, path):
    # The link and literal defaults live in the parsed declaration. Pin the
    # exact source/rendered pairs separately before sending any SQL to PostgreSQL.
    all_rows = [r for r in sources(bins) if r["source"] == SOURCE]
    docs = typed(binary, path, [r["sql"] for r in all_rows], None)
    rows = []
    for r, doc in zip(all_rows, docs, strict=True):
        definition = doc["ast"].get("routineDeclaration", {}).get("definition", {})
        if {"language": {"name": "internal"}} in definition.get("clauses", []) and definition.get("defaults"):
            rows.append((r["line"], r["sql"]))
    require(len(rows) == 30, ("internal declarations", len(rows)))
    rows += [(-i, q) for i, q in enumerate(CONTROLS, 1)]
    first = typed(binary, path, [q for _, q in rows], None)
    texts = [(key, q, x["canonical"]) for (key, q), x in zip(rows, first, strict=True)]
    require(fingerprint(texts) == PAIRS, ("SQL pairs changed", fingerprint(texts)))
    return texts, first


def defaults(doc, row):
    ast = doc["ast"]["routineDeclaration"]["definition"]
    indices = [i for i, arg in enumerate(ast["arguments"]) if arg["mode"] != "output"]
    types = dict(zip(indices, row["args"], strict=True))
    values = ast["defaults"]
    require([i for i, _ in values] == indices[len(indices)-len(values):], ast)
    items, expressions = [], []
    for index, expr in values:
        oid = types[index]
        if expr["constructor"] == "decimal":
            raw = expr["lexeme"]
        else:
            require(expr["constructor"] == "literal", expr)
            kind, = expr["value"]
            value = expr["value"][kind]["value"]
            raw = str(value).lower() if kind == "bool" else str(value)
        items.append(dict(position=index + 1, typeOid=oid, value=raw))
        if oid in (25, 1009, 3802):
            cast = {25: "text", 1009: "text[]", 3802: "jsonb"}[oid]
            expressions.append("'" + raw.replace("'", "''") + "'::" + cast)
        else:
            expressions.append(raw)
    return items, ", ".join(expressions) or None


def observe(db, name, sql, doc):
    with db.transaction(force_rollback=True):
        db.execute(sql)
        where = " WHERE n.nspname='public' AND p.proname=%s"
        row, = db.execute(PROC_ROW + where, (name,)).fetchone()
        count, text = db.execute("""
            SELECT p.pronargdefaults,pg_get_expr(p.proargdefaults,0)
            FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
            """ + where, (name,)).fetchone()
        items, expected = defaults(doc, row)
        require((len(items), expected) == (count, text), (name, items, expected, text))
        return dict(row=row, defaults=items, storedDefaults=text)


def native(db, texts, docs):
    require(db.execute("""
        SELECT current_schemas(true)='{pg_catalog,public}'::name[] AND current_schema()='public'
            AND current_setting('check_function_bodies')='on' AND current_user='sqlean_test'
            AND (SELECT lanvalidator::oid=2246 FROM pg_language WHERE lanname='internal')
            AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
    """).fetchone() == (True,), "internal registration context")
    names = [doc["ast"]["routineDeclaration"]["definition"]["name"] for doc in docs]
    installed = [p for p, in db.execute(PROC_ROW + " WHERE p.proname::text=ANY(%s) ORDER BY p.oid",
                                        (names,)).fetchall()]
    require(len(installed) == len(set(names[:30])) == 30, "expect one stock overload per builtin")
    records = []
    for (key, source, canonical), name, doc in zip(texts, names, docs, strict=True):
        result = observe(db, name, source, doc)
        require(result == observe(db, name, canonical, doc), ("rendering changed registration", key))
        if key > 0:
            stock, = [r for r in installed if r["name"] == name]
            require(result["row"] == dict(stock, schema="public"), (key, result, stock))
        records.append(dict(line=key if key > 0 else None, control=-key if key < 0 else None,
                            sqlSha256=sha(source), canonicalSha256=sha(canonical), **result))
    require(not db.execute("SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchall(),
            "leaked registration")
    require(fingerprint(records) == NATIVE, ("native observations", fingerprint(records)))
    return records


def boundaries(binary, path):
    normal, slot = CONTROLS[0], CONTROLS[6]
    for q in [normal.replace("drandom_normal", "unregistered_symbol"),
              normal.replace("public.gaussian", "pg_catalog.gaussian"),
              normal.replace(" DEFAULT 1", ""), normal.replace("DEFAULT 1", "DEFAULT true"),
              normal.replace("mean float8", "mean integer"), slot.replace("OUT data text", "OUT data bytea"),
              slot.replace("SETOF record", "record"), slot.replace("VARIADIC ", ""),
              slot.replace("'{}'", "'malformed'")]:
        for schema in (None, EMPTY):
            item, = typed(binary, path, [q], schema)
            require("initialInternal" not in item["static"], q)
    for context in (dict(tables=[], languageRoutineState={}),
                    dict(tables=[dict(name="elsewhere", schema="public", columns=[])])):
        item, = typed(binary, path, [normal], context)
        require("initialInternal" not in item["static"], item)
        for tier in ("contract", "checked"):
            require("initialInternal" not in assurance(binary, normal, tier, path), context)


def replay(binary, bins, path):
    texts, first = pairs(binary, bins, path)
    originals, rendered = [q for _, q, _ in texts], [q for _, _, q in texts]
    second = typed(binary, path, rendered, None)
    compact = typed(binary, path, originals, EMPTY)
    roundtrip = typed(binary, path, rendered, EMPTY)
    with local_cluster(bins) as db:
        records = native(db, texts, first)
    for (key, sql, canonical), record, a, b, x, y in zip(texts, records, first, second, compact,
                                                          roundtrip, strict=True):
        require(a["ast"] and a["ast"] == b["ast"] == x["ast"] == y["ast"]
                and b["canonical"] == x["canonical"] == y["canonical"] == canonical, key)
        for query, default, explicit in [(sql, a, x), (canonical, b, y)]:
            for schema, entry in [(None, default), (path, explicit)]:
                for tier, status, evidence in [("contract", "valid", "declarative-derivation"),
                                                ("checked", "checked", "checker-acceptance")]:
                    result = assurance(binary, query, tier, schema)
                    require(result["status"] == status and result["evidence"] == evidence
                            and result["stage"] == "language-creation" and result["externalConditions"]
                            and result["outputColumns"] == [] and result["catalogUnchanged"] is False
                            and result["outputRoutine"] == record["row"], (key, result, record))
                    initial = result["initialInternal"]
                    require(initial["priorDiagnostic"]["code"] == "language_routine.catalog"
                            and initial["defaults"] == record["defaults"], (key, initial, record))
                    if tier == "contract":
                        require(result == entry["static"], key)
    boundaries(binary, path)
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres", Path(__file__)]
    hashes = [sha256(p.read_bytes()).hexdigest() for p in files]
    with TemporaryDirectory() as tmp:
        records = replay(args.binary, args.local_bin, Path(tmp) / "empty.json")
    require(hashes == [sha256(p.read_bytes()).hexdigest() for p in files], "changed inputs")
    counts = Counter(v["typeOid"] for r in records if r["line"] for v in r["defaults"])
    require(sum(counts.values()) == 51, counts)
    report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], driverSha256=hashes[2],
                  source=SOURCE, serverVersion=160015, pairsSha256=PAIRS, registrationsSha256=NATIVE,
                  inputs=30, controls=len(CONTROLS), defaultsByType=counts, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("PostgreSQL 16.15 verified 30 internal declarations, 51 defaults and 8 controls "
          "under both spellings, catalog profiles and assurance levels.")


if __name__ == "__main__":
    main()
