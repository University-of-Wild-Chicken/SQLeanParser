#!/usr/bin/env python3
"""Replay text search creation, token mappings and comments after PostgreSQL 16.15 initdb."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_language_routines_cli import PROC_ROW
from check_postgresql_bootstrap_cli import SNOWBALL, fingerprint, sha, sources
from check_postgresql_grammar_cli import require
from check_search_bindings_cli import registered

PAIRS = "ea68a976c6d2e9abdf13c6456568f3aa432d7fdd4dba7958a4530b2b3a7bb64f"
LIBRARY = "8b88c2fa392f911e8a40b6ba3b9550f1d772131fbf10fa1baf85b734e0aa58d3"
FILES = "ded7eb24f906e953cad2754cb0c6c17b1cfced4bb61b39c97b548b8737e00ffe"
CATALOG = "3df38cd2d72d174b37102bc2dc7261bf026f280707d359a3555fccd5c0756668"
EMPTY = {"tables": []}
TABLES = {"tsTemplate": ("pg_ts_template", "tmplname"), "tsConfig": ("pg_ts_config", "cfgname"),
          "tsDictionary": ("pg_ts_dict", "dictname"), "tsParser": ("pg_ts_parser", "prsname")}
REASONS = {"configuration": "textsearch.catalog", "description": "object_address.catalog",
           "definition": "create_text_search.catalog", "handler": "language_routine.catalog"}


def controls():
    for symbol, n in (("dsnowball_init", 1), ("dsnowball_lexize", 4)):
        args = ", ".join(["pg_catalog.internal"] * n)
        yield (f'CREATE FUNCTION public."Copy {symbol}"({args}) RETURNS pg_catalog.internal '
               f"AS '$libdir/dict_snowball','{symbol}' LANGUAGE C STRICT;")
    for methods in ("INIT=pg_catalog.dsnowball_init, LEXIZE=dsnowball_lexize",
                    "LEXIZE=dsnowball_lexize", "INIT=dsnowball_init", "LEXIZE=dsnowball_init",
                    "LEXIZE=public.dsnowball_lexize", "LEXIZE=missing.dsnowball_lexize"):
        yield f"CREATE TEXT SEARCH TEMPLATE public.stem ({methods});"
    for opts in ("language=porter", "language='ENgliSH'", "stopwords=french, language=hindi",
                 "language=english,stopwords=''", "language=english,stopwords='ENGLISH'",
                 "language=missing,stopwords=missing", "stopwords=missing,language=missing",
                 "stopwords=missing,language", "language=english,language=missing",
                 "language=english,stopwords=english,stopwords=missing", "language=english,stopwords",
                 "stopwords=english", "language=simple", "badopt=hello"):
        yield f"CREATE TEXT SEARCH DICTIONARY public.probe (template=pg_catalog.snowball,{opts});"
    for command in (
            "english DROP MAPPING FOR word, word", "english DROP MAPPING FOR word, blank",
            "english DROP MAPPING IF EXISTS FOR blank", "english DROP MAPPING IF EXISTS FOR notthere",
            "english ALTER MAPPING FOR blank WITH simple", "english ADD MAPPING FOR word WITH missing",
            'english ADD MAPPING FOR "Word" WITH missing', "english ALTER MAPPING FOR word WITH public.simple",
            "english ALTER MAPPING REPLACE simple WITH simple",
            "english ALTER MAPPING FOR word REPLACE english_stem WITH simple",
            "english ALTER MAPPING FOR blank REPLACE simple WITH english_stem",
            "pg_catalog.hindi ALTER MAPPING REPLACE english_stem WITH hindi_stem",
            "russian ALTER MAPPING FOR asciiword,word WITH simple, russian_stem",
            "arabic ADD MAPPING FOR blank,blank WITH simple, arabic_stem",
            "pg_catalog.simple ALTER MAPPING FOR word WITH simple,simple",
            "simple ADD MAPPING FOR tag, entity, protocol WITH pg_catalog.simple"):
        yield "ALTER TEXT SEARCH CONFIGURATION " + command + ";"
    for subject, value in (("CONFIGURATION pg_catalog.english", "'replacement'"),
                           ("DICTIONARY yiddish_stem", "NULL"), ("TEMPLATE snowball", "''"),
                           ('PARSER pg_catalog."default"', "'é''雪'"), ("CONFIGURATION simple", "NULL"),
                           ("DICTIONARY simple", "'new'"), ("TEMPLATE ispell", "'new'"),
                           ("TEMPLATE thesaurus", "'new'"), ("TEMPLATE synonym", "'new'"),
                           ("TEMPLATE simple", "'new'")):
        yield f"COMMENT ON TEXT SEARCH {subject} IS {value};"


def pairs(binary, bins, path):
    cases = [r for r in sources(bins) if r["source"] == SNOWBALL]
    origins = [r["sql"] for r in cases] + list(controls())
    keys = [r["line"] for r in cases] + [-(i+1) for i, _ in enumerate(controls())]
    first = typed(binary, path, origins, None)
    rendered = [doc["canonical"] for doc in first]
    second = typed(binary, path, rendered, None)
    require(all(x["ast"] and x["ast"] == y["ast"] and x["canonical"] == y["canonical"]
                for x, y in zip(first, second, strict=True)), "Snowball AST or rendering changed")
    texts = list(zip(keys, origins, rendered, strict=True))
    require(fingerprint(texts) == PAIRS, ("unexpected SQL pairs", fingerprint(texts)))
    return texts, first, second


def files(bins):
    library = bins.resolve().parent / "lib" / "dict_snowball"
    require(not library.exists() and sha256(library.with_suffix(".so").read_bytes()).hexdigest() == LIBRARY,
            "wrong Snowball module")
    data = bins.resolve().parents[3] / "share/postgresql/16/tsearch_data"
    inventory = {p.name: sha256(p.read_bytes()).hexdigest() for p in data.glob("*.stop")}
    require(len(inventory) == 15 and fingerprint(inventory) == FILES, ("stop lists", fingerprint(inventory)))
    return inventory


def snapshot(db):
    """Include all four namespaces, the existing comments and the installed method identities."""
    result = {}
    for table, name in TABLES.values():
        result[table] = db.execute(f"""
            SELECT {name},oid::int,obj_description(oid,'{table}'),{name[:-4]}namespace::regnamespace::text
            FROM {table} ORDER BY oid""").fetchall()
    result["methods"] = db.execute("""
        SELECT oid::int,proname,proargtypes::text,prorettype::int,prolang::int,probin,prosrc,proisstrict
        FROM pg_proc WHERE pronamespace='pg_catalog'::regnamespace
        AND proname IN ('dsnowball_init','dsnowball_lexize') ORDER BY oid""").fetchall()
    result["parents"] = db.execute("""
        SELECT oid::int,tmplinit::oid::int,tmpllexize::oid::int FROM pg_ts_template
        WHERE tmplname='snowball' AND tmplnamespace='pg_catalog'::regnamespace""").fetchall()
    result["tokens"] = db.execute("SELECT tokid,alias FROM ts_token_type('default') ORDER BY tokid").fetchall()
    result["chains"] = db.execute("""
        SELECT cfgname,cfgparser::int,maptokentype,mapseqno,mapdict::int FROM pg_ts_config
        JOIN pg_ts_config_map ON mapcfg=oid ORDER BY cfgname,maptokentype,mapseqno""").fetchall()
    require(fingerprint(result) == CATALOG, ("unexpected Snowball catalog", fingerprint(result)))
    return result


def chains(db, name):
    values = db.execute("""
        SELECT t.alias, array_agg(d.dictname::text ORDER BY m.mapseqno)
        FROM pg_ts_config c JOIN pg_ts_config_map m ON m.mapcfg=c.oid
        JOIN pg_ts_dict d ON d.oid=m.mapdict JOIN ts_token_type(c.cfgparser) t ON t.tokid=m.maptokentype
        WHERE c.cfgname=%s AND c.cfgnamespace='pg_catalog'::regnamespace
          AND d.dictnamespace='pg_catalog'::regnamespace
        GROUP BY t.tokid,t.alias ORDER BY t.tokid""", (name,)).fetchall()
    return [[key, chain] for key, chain in values]


def context(db):
    require(db.execute("""
        SELECT current_schemas(true)='{pg_catalog,public}'::name[] AND current_schema()='public'
          AND current_setting('check_function_bodies')='on'
          AND current_setting('server_encoding')='UTF8'
          AND NOT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
          AND NOT EXISTS (SELECT FROM pg_ts_dict WHERE dictnamespace='public'::regnamespace)
          AND NOT EXISTS (SELECT FROM pg_ts_config WHERE cfgnamespace='public'::regnamespace)
          AND NOT EXISTS (SELECT FROM pg_ts_template WHERE tmplnamespace='public'::regnamespace)
        """).fetchone() == (True,), "changed initial namespace")


def describe(db, catalog, oid):
    return db.execute("SELECT obj_description(%s,%s)", (oid, catalog)).fetchone()[0]


def observe(db, ast, sql):
    """Every spelling gets a separate transaction. Read back the changed object before rollback."""
    context(db)
    with db.transaction(force_rollback=True):
        if "textSearch" in ast:
            name = ast["textSearch"]["cmd"]["configuration"]["target"]["name"]
            before = chains(db, name)
            require(len(before) == 19, name)
            facts = dict(kind="configuration", name=name, schema="pg_catalog", parser="default",
                         dictionarySchema="pg_catalog", before=before)
        elif "catalogObject" in ast:
            target = ast["catalogObject"]["cmd"]["comment"]["target"]["named"]
            catalog, field = TABLES[target["kind"]]
            oid, = db.execute(f"SELECT oid FROM {catalog} WHERE {field}=%s "
                              f"AND {field[:-4]}namespace='pg_catalog'::regnamespace",
                              (target["path"][-1],)).fetchone()
            facts = dict(kind="description", path=target["path"], schema="pg_catalog", catalog=catalog,
                         oid=oid, subId=0, before=describe(db, catalog, oid))
        elif "routineDeclaration" in ast:
            name = ast["routineDeclaration"]["definition"]["name"]
            facts = dict(kind="handler", schema="public", name=name)
        elif "searchDefinition" in ast:
            command = ast["searchDefinition"]["command"]
            facts = dict(kind="definition", schema="public")
        else:
            require(sql.startswith("SET "), sql)
            facts = dict(kind="setting")
        code, routine = None, None
        try:
            with db.transaction():
                db.execute(sql)
        except psycopg.Error as error:
            code = error.sqlstate
            require(code and code in {"22023", "23505", "3F000", "42601", "42704", "42883", "42P17", "F0000"},
                    (sql, error))
            if code == "23505":
                require(error.diag.constraint_name == "pg_ts_config_map_index", (sql, error))
        if facts["kind"] == "configuration":
            facts.update(sqlstate=code, after=chains(db, name))
            require(not code or facts["before"] == facts["after"], facts)
        elif facts["kind"] == "description":
            facts["after"] = describe(db, catalog, oid)
        elif facts["kind"] == "handler":
            routine, = db.execute(PROC_ROW + " WHERE n.nspname='public' AND p.proname=%s", (name,)).fetchone()
        elif facts["kind"] == "definition":
            row = registered(db, command)
            require((row is None) == (code is not None), (command, code, row))
            facts.update(sqlstate=code, row=row)
    return dict(facts=facts, outputRoutine=routine, sqlstate=code)


def judgment(result, observed, tier, explicit, key):
    good, bad, assurance_level, evidence = (("valid", "invalid", "declarative", "declarative-derivation")
                                            if tier == "contract" else
                                           ("checked", "rejected", "executable", "checker-acceptance"))
    code, facts = observed["sqlstate"], observed["facts"]
    require(result["status"] == (bad if code else good) and result["assurance"] == assurance_level
            and result["evidence"] == ("none" if code else evidence)
            and ((result.get("diagnostic") or {}).get("code") == "postgresql." + code
                 if code else "diagnostic" not in result), (key, explicit, result))
    # The SET and 28 parser-only CREATEs already had certificates. One negative
    # control already had an explicit profile for the missing namespace.
    kind = facts["kind"]
    if kind == "setting":
        require("initialTextSearch" not in result and result["commandTag"] == "SET", result)
        return
    if kind == "definition" and ((facts["row"] or {}).get("kind") == "configuration"
                                 or (explicit and key == -8)):
        require("initialTextSearch" not in result, result)
        if explicit:
            require(dict(result["searchBinding"], kind=kind) == facts, result)
        else:
            row = facts["row"]
            require(row["parent"] == 3722 and row["mapping"] == [] and result["outputInitialObject"] ==
                    dict(detail="default", kind="configuration-parser", name=row["name"], skipped=False), result)
        return
    claim = dict(result["initialTextSearch"])
    prior = claim.pop("priorDiagnostic")
    require(prior["code"] == REASONS[kind] and prior["message"] and result["externalConditions"]
            and fingerprint(claim) == fingerprint(facts), (key, facts, result))
    require(("staticContract" in result) == (explicit and kind != "handler"), (key, result))
    if "staticContract" in result:
        original = result["staticContract"]
        expected = {"definition": "search-definition-prerequisites", "description": "object-address-prerequisites",
                    "configuration": "text-search-prerequisites"}[kind]
        require(original["kind"] == expected and original["obligations"]
                and (original["command"]["name"] if kind == "definition" else original["status"] == "unsupported"),
                original)
    if kind == "handler":
        require(result["stage"] == "language-creation" and result["outputRoutine"] == observed["outputRoutine"],
                (key, observed, result))
    if code:
        require("outputRoutine" not in result and "outputColumns" not in result, result)
    else:
        unchanged = kind in ("configuration", "description") and facts["before"] == facts["after"]
        require(result["catalogUnchanged"] is unchanged and result["outputColumns"] == [], result)


def boundaries(binary, path, examples):
    # Even an incomplete caller-supplied inventory takes precedence. No
    # stock certificate may fill a hole in a custom snapshot.
    for index, field in [(1, "languageRoutineState"), (3, "searchDefinitionState"),
                         (4, "catalogObjects"), (9, "textSearchState")]:
        text = examples[index][1]
        for extra in ({"tables": [], field: {}},
                      {"tables": [{"name": "other", "schema": "public", "columns": []}]}):
            item, = typed(binary, path, [text], extra)
            require("initialTextSearch" not in item["static"], item)
            for tier in ("contract", "checked"):
                require("initialTextSearch" not in assurance(binary, text, tier, path), text)
    # Changing a library, a handler symbol, or an argument is outside the
    # registration theorem. None of these statements is executed.
    original = examples[1][1]
    for query in (original.replace("dict_snowball", "other_library"),
                  original.replace("'dsnowball_init'", "'other_symbol'"),
                  original.replace("(INTERNAL)", "(text)"),
                  "ALTER TEXT SEARCH CONFIGURATION english ADD MAPPING FOR tag WITH app.custom;",
                  "COMMENT ON TEXT SEARCH CONFIGURATION app.english IS 'x';"):
        require(query != original, query)
        for schema in (None, EMPTY):
            item, = typed(binary, path, [query], schema)
            require("initialTextSearch" not in item["static"], query)


def replay(binary, bins, path):
    texts, first, second = pairs(binary, bins, path)
    empty_first = typed(binary, path, [q for _, q, _ in texts], EMPTY)
    empty_second = typed(binary, path, [q for _, _, q in texts], EMPTY)
    records = []
    with local_cluster(bins) as db:
        inventory = snapshot(db)
        for (key, original, canonical), a, b, x, y in zip(texts, first, second, empty_first, empty_second,
                                                          strict=True):
            require(a["ast"] == x["ast"] == y["ast"] and x["canonical"] == y["canonical"] == canonical, key)
            left = observe(db, a["ast"], original)
            right = observe(db, b["ast"], canonical)
            require(left == right, (key, left, right))
            for query, doc, compact in [(original, a, x), (canonical, b, y)]:
                for schema, entry in [(None, doc), (path, compact)]:
                    for tier in ("contract", "checked"):
                        result = assurance(binary, query, tier, schema)
                        if tier == "contract":
                            require(entry["static"] == result, (key, entry["static"], result))
                        judgment(result, left, tier, schema is not None, key)
            records.append(dict(line=key if key > 0 else None, control=-key if key < 0 else None,
                                sqlSha256=sha(original), canonicalSha256=sha(canonical), **left))
        context(db)
        require(snapshot(db) == inventory, "Snowball catalog differs after rollback")
    boundaries(binary, path, texts)
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binaries = [args.binary, args.local_bin / "postgres"]
    hashes = [sha256(p.read_bytes()).hexdigest() for p in binaries]
    stops = files(args.local_bin)
    with TemporaryDirectory() as tmp:
        records = replay(args.binary, args.local_bin, Path(tmp) / "empty.json")
    counts = [Counter(r["sqlstate"] or "00000" for r in records if (r["line"] is None) == extra)
              for extra in (False, True)]
    require(counts == [{"00000": 117, "23505": 84},
                       {"00000": 29, "22023": 7, "42704": 5, "42883": 2, "F0000": 2,
                        "42P17": 1, "3F000": 1, "42601": 1}], counts)
    require(hashes == [sha256(p.read_bytes()).hexdigest() for p in binaries] and files(args.local_bin) == stops,
            "changed binary or stop list")
    report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], serverVersion=160015,
                  driverSha256=sha256(Path(__file__).read_bytes()).hexdigest(), librarySha256=LIBRARY,
                  stopLists=stops, pairsSha256=PAIRS, catalogSha256=CATALOG, source=SNOWBALL,
                  inputs=counts[0], controls=counts[1], records=records)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("PostgreSQL 16.15 verified 201 Snowball commands and 48 controls in both spellings, "
          "catalog profiles and assurance levels.")


if __name__ == "__main__":
    main()
