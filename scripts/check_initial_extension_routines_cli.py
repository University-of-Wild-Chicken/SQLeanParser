#!/usr/bin/env python3
"""Check PostgreSQL 16.15 extension function declarations as independent commands.

The only DDL executed is a pinned CREATE FUNCTION in a private cluster under
rollback. PostgreSQL's validator can load the shipped library at registration.
Verify the package and exports first. Never call a newly declared function.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import psycopg

from audit_postgresql_extension_statements import FILES, inventory
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_language_routines_cli import PROC_ROW
from check_postgresql_bootstrap_cli import fingerprint, sha
from check_postgresql_grammar_cli import require
from check_postgresql_raw_actions_cli import digest

EMPTY = {"tables": []}
LEAN = Path(__file__).resolve().parents[1] / "SQLean/InitialCatalog/ExtensionLibraries.lean"
MODULES = "eb350ab1a120c56bba20b28bff9c1c96d68148100c853efc9f442316e913db40"
EXPORTS = "0ec66d8f6bf16f39ef71f1c334add0de84a152823a5e25d61472bef5664413d2"
PAIRS = "9ca7862b23c1862d24ce6237ce67d0cbe0a8c3344f3d653eda29e664c19f01ea"
EXTRA = "0f3e15dba437b245e5a6119b68e09ce97c816e7d0397d8843e666f72c87c9e22"
NATIVE = "97c24fb66db05bf06c4b4c4c727d062b17647bb59db5526045e471cbbe56d78e"
PRIOR = {"code": "language_routine.catalog",
         "message": "Additional evidence is required for creation namespace and languages"}
# The cohort is frozen at the previous extension audit. Three C declarations
# already had a default judgment and only need a compact profile check.
OLD_DEFAULT = {("fuzzystrmatch--1.1.sql", 6), ("fuzzystrmatch--1.1.sql", 7), ("tablefunc--1.0.sql", 2)}
INTERNAL = {"adminpack--1.0.sql": {6, 8}, "citext--1.4.sql": {4, 7, 8, 9, 38, 39, 40, 41, 50, 51, 52, 53},
            "intagg--1.1.sql": {1, 2, 4}, "xml2--1.1.sql": {1}}
CONTROLS = [
    ("00000", "CREATE FUNCTION public.phones(text) RETURNS text LANGUAGE c "
     "AS '$libdir/fuzzystrmatch','dmetaphone' IMMUTABLE STRICT PARALLEL SAFE;"),
    ("00000", "CREATE FUNCTION phones(text) RETURNS text LANGUAGE c "
     "AS '$libdir/fuzzystrmatch','dmetaphone_alt' IMMUTABLE STRICT PARALLEL SAFE;"),
    ("00000", "CREATE FUNCTION copy_in(cstring) RETURNS extra_shell AS '$libdir/hstore','hstore_in' "
     "LANGUAGE C IMMUTABLE STRICT;"),
    ("00000", "CREATE FUNCTION b_text(boolean) RETURNS text AS 'booltext' LANGUAGE internal IMMUTABLE STRICT;"),
    ("00000", "CREATE FUNCTION alias_text(boolean) RETURNS extra_shell AS 'booltext' LANGUAGE internal IMMUTABLE;"),
    ("42704", "CREATE FUNCTION missing_arg(no_such_type) RETURNS int AS '$libdir/hstore','hstore_out' LANGUAGE C;"),
    ("42P13", "CREATE FUNCTION bad(int4) RETURNS internal AS 'array_agg_transfn' LANGUAGE internal;"),
    ("42704", "CREATE FUNCTION alias_out(hstore) RETURNS cstring AS '$libdir/hstore','hstore_out' LANGUAGE C STRICT;"),
    ("00000", "CREATE FUNCTION alias_items(boolean) RETURNS SETOF extra_shell AS 'booltext' LANGUAGE internal;"),
    ("42P13", "CREATE FUNCTION out_arg(boolean, OUT arg int) RETURNS extra_shell AS 'booltext' LANGUAGE internal;"),
]
OUTSIDE = [
    "CREATE FUNCTION wrong_path(text) RETURNS text LANGUAGE c AS '$libdir/unlisted_module','dmetaphone';",
    "CREATE FUNCTION wrong_path(unlisted_arg) RETURNS text LANGUAGE c AS '$libdir/unlisted_module','dmetaphone';",
    "CREATE FUNCTION wrong_symbol(text) RETURNS text LANGUAGE c AS '$libdir/fuzzystrmatch','unlisted_symbol';",
    "CREATE FUNCTION wrong_symbol(text) RETURNS text LANGUAGE internal AS 'unlisted_symbol';",
    "CREATE FUNCTION alias_items(boolean) RETURNS pg_catalog.new_shell AS 'booltext' LANGUAGE internal;",
    "CREATE FUNCTION alias_items(text) RETURNS pg_catalog.new_shell AS '$libdir/fuzzystrmatch','dmetaphone' LANGUAGE C;",
]


def declaration(doc):
    return doc["ast"]["routineDeclaration"]["definition"]


def links(d):
    src, = [c["source"]["value"] for c in d["clauses"] if "source" in c]
    language, = [c["language"]["name"] for c in d["clauses"] if "language" in c]
    if language == "internal":
        return language, src["first"], None
    require(language == "c", d)
    return language, src["second"] or d["name"], src["first"]


def pairs(binary, bins, path):
    candidates = [r for r in inventory(bins)[1] if re.match(r"CREATE\s+(?:OR\s+REPLACE\s+)?FUNCTION\b",
                                                            r["sql"], re.I)]
    docs = typed(binary, path, [r["sql"] for r in candidates], None)
    texts, first = [], []
    for r, doc in zip(candidates, docs, strict=True):
        file, i = r["source"], r["ordinal"]
        if "routineDeclaration" not in doc["ast"]:
            continue
        lang, = [c["language"]["name"] for c in declaration(doc)["clauses"] if "language" in c]
        if lang == "c" and not (file == "tablefunc--1.0.sql" and i in {6, 7, 8}) or (
                lang == "internal" and i in INTERNAL.get(file, ())):
            texts.append((file, i, r["line"], r["sql"], doc["canonical"]))
            first.append(doc)
    require(len(texts) == 974 and fingerprint(texts) == PAIRS, ("extension pairs", len(texts), fingerprint(texts)))
    more = typed(binary, path, [q for _, q in CONTROLS], None)
    extras = [(q, a["canonical"]) for (_, q), a in zip(CONTROLS, more, strict=True)]
    require(fingerprint(extras) == EXTRA, ("control pairs", fingerprint(extras)))
    texts += [(None, i, None, q, c) for i, (q, c) in enumerate(extras, 1)]
    return texts, first + more


def libraries(bins, docs):
    """Only the exact packaged V1 symbols are positive link facts."""
    paths = sorted({lib for a in docs if (lib := links(declaration(a))[2])})
    directory = bins.parent / "lib"
    hashes, symbols = {}, {}
    for name in paths:
        require(re.fullmatch(r"\$libdir/[a-z0-9_-]+", name), name)
        base = directory / name.split("/")[1]
        file = base.with_suffix(".so")
        require(not base.exists() and file.resolve().parent == directory.resolve(), file)
        hashes[name] = digest(file)
    require(len(paths) == 50 and fingerprint(hashes) == MODULES, ("package changed", fingerprint(hashes)))
    for name in paths:
        file = directory / (name.split("/")[1] + ".so")
        table = subprocess.check_output(["readelf", "-W", "--dyn-syms", file], text=True, timeout=20)
        names = {f[7] for line in table.splitlines() if len(f := line.split()) == 8
                 and f[3:6] == ["FUNC", "GLOBAL", "DEFAULT"] and f[6] != "UND"}
        require("Pg_magic_func" in names, file)
        symbols[name] = sorted(n for n in names if "pg_finfo_" + n in names)
    require(sum(map(len, symbols.values())) == 809 and fingerprint(symbols) == EXPORTS, "changed V1 exports")
    stock = LEAN.read_text()
    installed = stock.split("def installed : List Library :=", 1)[1].split("end SQLean", 1)[0].strip()
    expected = "[\n" + ",\n".join(f'    ⟨"{p}", {json.dumps(s)}, []⟩' for p, s in symbols.items()) + "\n  ]"
    require(installed == expected, "Lean extension inventory differs from shipped V1 exports")
    internal = sorted({sym for doc in docs for lang, sym, _ in [links(declaration(doc))] if lang == "internal"})
    require(len(internal) == 14 and json.dumps(internal) == stock.split("def internalSymbols : List String :=", 1)
            [1].split("def installed", 1)[0].strip(), "internal symbol inventory changed")
    for doc in docs:
        lang, symbol, lib = links(declaration(doc))
        if lang == "c":
            require(symbol in symbols[lib], (lib, symbol))
    return hashes, internal


def initial(db, docs, internal):
    require(db.execute("""
        SELECT current_schema()='public' AND current_schemas(true)='{pg_catalog,public}'::name[]
           AND current_setting('check_function_bodies')='on' AND current_setting('dynamic_library_path')='$libdir'
           AND NOT EXISTS (SELECT FROM pg_type WHERE NOT typisdefined)
           AND NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
        """).fetchone() == (True,), "unexpected initial catalog")
    found = db.execute("""
        SELECT DISTINCT prosrc FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace AND prolang=12
          AND prosrc=ANY(%s) ORDER BY 1""", (internal,)).fetchall()
    require([s for s, in found] == internal, found)
    qualified = sorted({declaration(a)["name"] for a in docs if declaration(a)["schema"] == "pg_catalog"})
    names = sorted({declaration(a)["name"] for a in docs})
    conflicts = db.execute("""
        SELECT n.nspname, p.proname, p.proargtypes::oid[]::int[]
          FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace
         WHERE p.proname::text=ANY(%s) ORDER BY 1,2,3""", (names,)).fetchall()
    require(conflicts == [("pg_catalog", n, args) for n, args in (
        ("gen_random_uuid", []), ("plpgsql_call_handler", []), ("plpgsql_inline_handler", [2281]),
        ("plpgsql_validator", [26]), ("querytree", [3615]), ("texticlike", [25, 25]),
        ("texticnlike", [25, 25]), ("texticregexeq", [25, 25]), ("texticregexne", [25, 25]))], conflicts)
    require(len(qualified) == 7 and not set(qualified).intersection(n for _, n, _ in conflicts), qualified)
    return dict(overloads=conflicts, freeQualifiedNames=qualified, internalSymbols=internal)


def defaults(d, row, stored):
    inputs = [i for i, arg in enumerate(d["arguments"]) if arg["mode"] != "output"]
    types = dict(zip(inputs, row["args"], strict=True))
    items, texts = [], []
    for i, expr in d["defaults"]:
        t = types[i]
        if expr["constructor"] == "null":
            require(t == 20, expr)
            value, rendered = "NULL", "NULL::bigint"
        else:
            require(expr["constructor"] == "literal", expr)
            k, = expr["value"]
            v = expr["value"][k]["value"]
            value = str(v).lower() if k == "bool" else str(v)
            rendered = "'" + value.replace("'", "''") + "'::text" if t == 25 else value
        items.append(dict(position=i + 1, typeOid=t, value=value))
        texts.append(rendered)
    require(stored == (len(items), ", ".join(texts) or None), (stored, items))
    return items


def observe(db, sql, d, notices):
    name, schema = d["name"], d["schema"] or "public"
    notices.clear()
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            # Require a fresh row from this transaction, not a same-named stock overload.
            where = " WHERE p.proname=%s AND n.nspname=%s AND p.xmin::text=pg_current_xact_id()::text"
            params = (name, schema)
            (row,), = db.execute(PROC_ROW + where, params).fetchall()
            stored, = db.execute("""SELECT p.pronargdefaults,pg_get_expr(p.proargdefaults,0)
                FROM pg_proc p JOIN pg_namespace n ON n.oid=p.pronamespace""" + where, params).fetchall()
            shells = db.execute("""
                SELECT t.oid::int,n.nspname,t.typname FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
                WHERE NOT t.typisdefined AND t.xmin::text=pg_current_xact_id()::text""").fetchall()
            shell = None
            if shells:
                (oid, namespace, shell), = shells
                require(oid >= 16384 and row["result"] == oid and namespace == "public"
                        and notices == [("42704", "NOTICE", f'type "{shell}" is not yet defined')],
                        (name, row, shells, notices))
                # Zero denotes this exact fresh shell only. Never normalize stock OIDs.
                row["result"] = 0
            else:
                require(row["result"] and not notices, (name, row, notices))
            return dict(sqlstate="00000", row=row, shellType=shell, notices=notices.copy(),
                        defaults=defaults(d, row, stored), storedDefaults=stored[1])
    except psycopg.Error as e:
        # A shell is provisionally created before the OUT/result check.
        expected = [("42704", "NOTICE", 'type "extra_shell" is not yet defined')] if name == "out_arg" else []
        require(e.sqlstate in {"42704", "42P13"} and notices == expected, (sql, e, notices))
        return dict(sqlstate=e.sqlstate, message=e.diag.message_primary, shellType=None,
                    notices=notices.copy(), defaults=[], row=None)


def native(bins, texts, first, internal):
    records, notices = [], []
    with local_cluster(bins) as db:
        snapshot = initial(db, first[:974], internal)
        db.add_notice_handler(lambda d: notices.append((d.sqlstate, d.severity_nonlocalized, d.message_primary)))
        for (file, i, line, sql, canonical), doc in zip(texts, first, strict=True):
            d = declaration(doc)
            a = observe(db, sql, d, notices)
            b = observe(db, canonical, d, notices)
            require(a == b, (file, i, a, b))
            if file is None:
                require(a["sqlstate"] == CONTROLS[i-1][0], (i, sql, a))
            language, symbol, library = links(d)
            records.append(dict(source=file, ordinal=i if file else None, line=line, control=None if file else i,
                                sqlSha256=sha(sql), canonicalSha256=sha(canonical), language=language,
                                name=d["name"], schema=d["schema"] or "public", symbol=symbol, library=library, **a))
        require(initial(db, first[:974], internal) == snapshot, "rollback mismatch")
    require(fingerprint(records) == NATIVE, ("native observations changed", fingerprint(records)))
    return records, snapshot


def judgment(result, record, tier, previous):
    key = (record["source"], record["ordinal"], record["control"], tier)
    valid = record["sqlstate"] == "00000"
    status = ("valid" if valid else "invalid") if tier == "contract" else ("checked" if valid else "rejected")
    require(result["status"] == status and result["externalConditions"] and result["stage"] == "language-creation"
            and result["profile"] == "sqlean-pg16-language-routines-v0.1", (key, record["sqlstate"], result))
    if valid:
        evidence = "declarative-derivation" if tier == "contract" else "checker-acceptance"
        require(result["evidence"] == evidence and result["outputColumns"] == []
                and result["outputRoutine"] == record["row"], (key, record["row"], result))
    else:
        require(result["evidence"] == "none" and result["diagnostic"]["code"] == "postgresql." + record["sqlstate"]
                and "outputRoutine" not in result and "outputColumns" not in result, (key, result))
    if previous:
        require(valid and "initialExtensionRoutine" not in result, (key, result))
        return
    facts = {k: record[k] for k in ("schema", "name", "language", "symbol", "library", "defaults", "shellType")}
    facts["priorDiagnostic"] = PRIOR
    require(result["initialExtensionRoutine"] == facts, (key, facts, result.get("initialExtensionRoutine")))
    if valid:
        require(result["catalogUnchanged"] is False, key)


def boundaries(binary, path):
    # These are parser-only probes. No unknown path or symbol is sent to the server.
    cases = [("missing-library", "58P01"), ("missing-input", "42704"),
             ("missing-export", "42883"), ("missing-internal", "42883"),
             ("catalog-shell", None), ("catalog-shell", None)]
    open_links = [OUTSIDE[0].replace("unlisted_module", "other_module"),
                  OUTSIDE[2].replace("unlisted_symbol", "other_export"),
                  OUTSIDE[3].replace("unlisted_symbol", "other_symbol")]
    for schema in (None, EMPTY):
        for sql, (rule, state), item in zip(OUTSIDE, cases, typed(binary, path, OUTSIDE, schema), strict=True):
            for tier in ("contract", "checked"):
                result = assurance(binary, sql, tier, path if schema else None)
                good, bad = ("valid", "invalid") if tier == "contract" else ("checked", "rejected")
                require(result["status"] == (bad if state else good) and "initialExtensionRoutine" not in result
                        and result["standaloneRoutine"]["rule"] == rule and result["priorDiagnostic"] == PRIOR
                        and (tier != "contract" or result == item["static"]), (sql, result))
                if state:
                    require(result["diagnostic"]["code"] == "postgresql." + state, result)
                else:
                    require(result["outputRoutine"]["result"] == dict(
                        schema="pg_catalog", name="new_shell", defined=False, allocation="fresh-shell"), result)
        for item in typed(binary, path, open_links, schema):
            require(item["static"]["status"] == "unsupported" and "standaloneRoutine" not in item["static"], item)
    sample = [CONTROLS[i][1] for i in (0, 2, 5, 6)]
    for context in (dict(tables=[], languageRoutineState={}),
                    dict(tables=[dict(name="other", schema="public", columns=[])])):
        for sql, item in zip(sample, typed(binary, path, sample, context), strict=True):
            require("initialExtensionRoutine" not in item["static"], (context, sql))
            for tier in ("contract", "checked"):
                require("initialExtensionRoutine" not in assurance(binary, sql, tier, path), (context, sql, tier))


def replay(args, path):
    binary, bins = args.binary, args.local_bin
    texts, first = pairs(binary, bins, path)
    hashes, internal = libraries(bins, first)
    records, catalog = native(bins, texts, first, internal)
    require(libraries(bins, first) == (hashes, internal), "changed libraries")
    previous = [doc["static"] for doc, row in zip(first, records, strict=True)
                if (row["source"], row["ordinal"]) in OLD_DEFAULT]
    require(len(previous) == 3 and fingerprint(previous) ==
            "adb759241f05be4b2dd0090006019521fe440fa26dea2597e593d1c6974c814f", "changed previous positives")
    queries = []
    for schema in (None, EMPTY):
        for form in (3, 4):
            statements = [t[form] for t in texts]
            docs = first if schema is None and form == 3 else typed(binary, path, statements, schema)
            for sql, a, b, record in zip(statements, first, docs, records, strict=True):
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], sql)
                prior = schema is None and (record["source"], record["ordinal"]) in OLD_DEFAULT
                judgment(b["static"], record, "contract", prior)
                queries.append((sql, path if schema else None, b["static"], record, prior))

    def both(query):
        sql, context, report, record, prior = query
        require(assurance(binary, sql, "contract", context) == report, ("standalone differs", sql))
        judgment(assurance(binary, sql, "checked", context), record, "checked", prior)

    # All jobs share the immutable table-list file written by the final typed batch.
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(both, queries))
    boundaries(binary, path)
    return records, catalog, hashes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    args.local_bin = args.local_bin.resolve()
    inputs = [args.binary, args.local_bin / "postgres", Path(__file__), LEAN,
              Path(__file__).with_name("audit_postgresql_extension_statements.py")]
    stamps = list(map(digest, inputs))
    with TemporaryDirectory() as tmp:
        records, catalog, files = replay(args, Path(tmp) / "tables.json")
    require(stamps == list(map(digest, inputs)), "changed inputs")
    originals = [r for r in records if r["source"]]
    counts = Counter(r["sqlstate"] for r in originals)
    shells = sum(bool(r["shellType"]) for r in originals)
    defaults_count = sum(len(r["defaults"]) for r in originals)
    require(counts == {"00000": 720, "42704": 254} and shells == 74 and defaults_count == 15,
            (counts, shells, defaults_count))
    require(Counter(r["language"] for r in originals) == {"c": 956, "internal": 18}, "wrong languages")
    report = dict(binarySha256=stamps[0], postgresSha256=stamps[1], driverSha256=stamps[2],
                  inventoryLeanSha256=stamps[3], inventoryDriverSha256=stamps[4], serverVersion=160015,
                  inventorySha256=FILES, modulesSha256=MODULES, exportsSha256=EXPORTS,
                  pairsSha256=PAIRS, controlPairsSha256=EXTRA, nativeSha256=NATIVE,
                  inputs=len(originals), controls=len(CONTROLS), counts=counts, shellResults=shells,
                  defaultExpressions=defaults_count, catalog=catalog, libraries=files, records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"PostgreSQL 16.15 verified {len(originals)} standalone extension declarations and {len(CONTROLS)} "
          f"controls in both spellings, profiles and assurance levels. {shells} fresh shells, "
          f"{defaults_count} defaults, {len(files)} packaged libraries. No linked function was invoked.")


if __name__ == "__main__":
    main()
