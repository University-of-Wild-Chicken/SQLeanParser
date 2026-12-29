#!/usr/bin/env python3
"""Check initial catalog DDL and its PostgreSQL 16.15 effects in individual rollbacks."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_create_table_initial_cli import inventory as check_collations
from check_initial_definitions_cli import fingerprint, sha, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PROFILE = "sqlean-pg16-initial-objects-v0.1"
REVIEWED = "9c24389c2d4bde64a9e06b35f7df2d79cf8802c9bce8a7ec1aa13f051423fb24"
OBSERVATIONS = "f1f25b39f498b9b8f40b0449b383fc5ea5e77eec53110cbb5f9c580cc4754d5d"
CONTROL_HASH = "be3d0dfc8215cd7f1e42875bc39882ab8ca4936ec45a31add01d75022c4a510a"


def applies(row):
    return row.get("emptyCatalogContract", {}).get("profile") == PROFILE


def authorize(rows):
    pairs = [(r["nativeNodeOrState"], r["sql"], r["canonical"]) for r in rows
             if r["native"] == "accepted" and applies(r)]
    require(len(pairs) == 516 and fingerprint(pairs) == REVIEWED, "changed catalog object replay cohort")
    return {q: node for node, s, c in pairs for q in (s, c)}


# Bind each sample file independently of its observed initialization result.
# The server in this replay is a private cluster started from --local-bin.
SAMPLE_FILES = {
    "english.stop": "b3f772a000465cb76e23adb03b47073c591c156fad8f7af09c8b8e80d6bd8eac",
    "hunspell_sample.affix": "0f1fb5943562c9523d010780b61784c147b49e57596b2497d1396d31c5214aaf",
    "hunspell_sample_long.affix": "2132c84f2453d7c3d8bc6b5598a57afe4f9c4aca04d886f46308a070a86df217",
    "hunspell_sample_long.dict": "1926afe91b724eb2a3bcd6dd3a03ae3d46691d3246a597d2682a209eb3ada459",
    "hunspell_sample_num.affix": "5c2eeed5197453472cc4f918d556a8d092b3b8891579dc8cc0b3db939da52364",
    "hunspell_sample_num.dict": "dc6e8fcfaf5bc2b93cd58e8273cae625107ba02dace80061bb6c765ec97dea6f",
    "ispell_sample.affix": "3a5a3e7a54acd42c27d3c231526ccf8ccf7f29f688ef6ad74dbd04af11309d8f",
    "ispell_sample.dict": "e913216b14f04ebfe390f8f6048c408aebab7fe7ff313d61a0d2355146d83397",
    "synonym_sample.syn": "59a46c3c25c2b5a1fe174de62bf2f53ce46021e3831eec0eb62d9301ea327e49",
    "thesaurus_sample.ths": "346954eaf1def3007ad848731b3c26c203ed12923911b6a0ac198604831f7dc4"
}


def check_samples(conn):
    share, = conn.execute("SELECT setting FROM pg_config WHERE name='SHAREDIR'").fetchone()
    directory = Path(share) / "tsearch_data"
    for filename, expected in SAMPLE_FILES.items():
        require(hashlib.sha256((directory / filename).read_bytes()).hexdigest() == expected,
                ("changed text search sample", filename))
    installed = dict(conn.execute("""
        SELECT tmplname, tmplinit::regproc::text FROM pg_ts_template
        WHERE tmplnamespace='pg_catalog'::regnamespace AND tmplname IN ('ispell','synonym','thesaurus')
    """).fetchall())
    require(installed == {"ispell": "dispell_init", "synonym": "dsynonym_init", "thesaurus": "thesaurus_init"},
            ("changed dictionary handlers", installed))


def check_initial(conn):
    require(conn.info.server_version == 160015, "wrong native server")
    check_collations(conn)
    check_samples(conn)
    require(conn.execute("""
        SELECT EXISTS (SELECT FROM pg_operator WHERE oprname='&' AND oprleft=1560 AND oprright=1560
                       AND oprnamespace='pg_catalog'::regnamespace)
          AND NOT EXISTS (SELECT FROM pg_operator WHERE oprname='@-@' AND oprleft=23 AND oprright=23)
          AND current_setting('allow_system_table_mods')='off'
          AND (SELECT count(*)=2 AND bool_and(collversion=pg_collation_actual_version(oid))
               FROM pg_collation WHERE collnamespace='pg_catalog'::regnamespace AND collencoding IN (-1,6)
                 AND collname IN ('en-x-icu', 'en_US'))
        """).fetchone() == (True,), "unexpected operator or collation catalog")
    source = (Path(__file__).resolve().parents[1] / "SQLean/InitialCatalog/Objects.lean").read_text()
    for key, table, col in (
        ("tsDictionary", "pg_ts_dict", "dictname"), ("tsConfig", "pg_ts_config", "cfgname"),
        ("tsParser", "pg_ts_parser", "prsname"), ("tsTemplate", "pg_ts_template", "tmplname"),
        ("conversion", "pg_conversion", "conname"), ("operatorNames", "pg_operator", "oprname"),
    ):
        projection = source.split(f"private def {key} : List Name :=", 1)[1].split("\n\n", 1)[0]
        names = re.findall(r'"([^"]+)"', projection)
        native = conn.execute(f"SELECT DISTINCT {col}, {col[:-4]}namespace::regnamespace::text FROM {table}")
        require(sorted(native) == [(n, "pg_catalog") for n in names], ("unexpected initial inventory", table))
    require(conn.execute("""
        SELECT NOT EXISTS(SELECT FROM pg_transform) AND NOT EXISTS(SELECT FROM pg_event_trigger)
           AND NOT EXISTS(SELECT FROM pg_rewrite WHERE ev_class='pg_description'::regclass)
           AND NOT EXISTS(SELECT FROM pg_trigger WHERE tgrelid='pg_description'::regclass)
           AND current_user='sqlean_test' AND current_database()='postgres'
           AND current_setting('server_encoding')='UTF8'
    """).fetchone() == (True,), "unexpected catalog or database context")


def address_source(casts, descriptions):
    def sections(label, typ, entries, width):
        chunks = []
        output = []
        for i in range(0, len(entries), 48):
            name = label + str(i // 48)
            chunks.append(name)
            block = entries[i:i+48]
            lines = [", ".join(block[j:j+width]) for j in range(0, len(block), width)]
            output.append(f"private def {name} : List {typ} :=\n  [" + ",\n   ".join(lines) + "]")
        output.append(f"private def {label} : List {typ} :=\n  " + " ++ ".join(chunks))
        return "\n\n".join(output)
    return (sections("casts", "CatalogObjectContract.TypePair",
                     [f"⟨{oid},{src},{dst}⟩" for oid, src, dst in casts], 4) +
            "\n\n" + sections("typeDescriptions", "(Nat × String)",
                                [f"({oid},{json.dumps(v)})" for oid, v in descriptions], 1) + "\n")


def check_addresses(conn, pg):
    from check_initial_creation_cli import inventory as check_types
    from check_initial_operators_cli import inventory as check_operators

    check_types(pg, write=False)
    check_operators(conn)
    require(conn.execute("""
        SELECT session_user=current_user AND current_role=current_user
           AND current_setting('is_superuser')='on'
           AND current_schemas(true)='{pg_catalog,public}'::name[]
           AND NOT EXISTS (SELECT FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace
                           AND (typtype='d' OR NOT typisdefined))
           AND NOT EXISTS (SELECT FROM pg_largeobject_metadata)
           AND NOT EXISTS (SELECT FROM pg_statistic_ext)
           AND NOT EXISTS (SELECT FROM pg_publication)
           AND NOT EXISTS (SELECT FROM pg_subscription)
           AND NOT EXISTS (SELECT FROM pg_foreign_data_wrapper)
           AND NOT EXISTS (SELECT FROM pg_foreign_server)
           AND NOT EXISTS (SELECT FROM pg_description WHERE classoid='pg_cast'::regclass)
    """).fetchone() == (True,), "unexpected object address inventory")
    require(sorted(lan for lan, in conn.execute("SELECT lanname FROM pg_language")) ==
            ["c", "internal", "plpgsql", "sql"], "unexpected languages")
    casts = conn.execute("SELECT oid, castsource, casttarget FROM pg_cast ORDER BY oid").fetchall()
    descriptions = conn.execute("""
        SELECT objoid, description FROM pg_description WHERE classoid='pg_type'::regclass
          AND objsubid=0 AND objoid IN (SELECT oid FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace)
        ORDER BY objoid
    """).fetchall()
    source = (Path(__file__).resolve().parents[1] / "SQLean/InitialCatalog/Descriptions.lean").read_text()
    actual = source.split("-- BEGIN verified by scripts/check_initial_objects_cli.py\n", 1)[1].split("-- END verified", 1)[0]
    require(len(casts) == 229 and len(descriptions) == 106 and
            actual == address_source(casts, descriptions), "changed pg_cast or pg_type descriptions")


def check_drop_targets(conn):
    # In PostgreSQL 16, type and operator OIDs below FirstUnpinnedObjectId
    # are system pins. Check every lookup key before running these probes.
    require(conn.execute("""
        SELECT current_setting('allow_system_table_mods')='off'
          AND NOT EXISTS (SELECT FROM pg_namespace WHERE nspname='absent_schema')
          AND NOT EXISTS (SELECT FROM pg_proc WHERE proname IN ('absent_a','absent_b','witness_1'))
          AND NOT EXISTS (SELECT FROM pg_type WHERE typname='absent_t')
          AND NOT EXISTS (SELECT FROM pg_operator WHERE oid >= 12000
                           OR oprnamespace <> 'pg_catalog'::regnamespace)
    """).fetchone() == (True,), "unverified drop targets")
    require(conn.execute("""
        SELECT typname, oid, typarray FROM pg_type WHERE typnamespace='pg_catalog'::regnamespace
          AND typname IN ('int2','int4','int8','text') ORDER BY oid
    """).fetchall() == [("int8", 20, 1016), ("int2", 21, 1005), ("int4", 23, 1007), ("text", 25, 1009)],
            "unexpected stock types")
    widths = (20, 21, 23)
    keys = {(0, oid, name) for oid in widths for name in ["+", "-", "@", "~"]}
    for left in widths:
        for right in widths:
            names = ["*", "+", "-", "/", "<", "<=", "<>", "=", ">", ">="]
            if left == right:
                names += ["#", "%", "&", "|"]
            if right == 23:
                names += ["<<", ">>"]
            keys.update((left, right, name) for name in names)
    actual = set(conn.execute("""
        SELECT oprleft, oprright, oprname FROM pg_operator
        WHERE oprleft IN (0,20,21,23,1005,1007,1016) AND oprright IN (20,21,23,1005,1007,1016)
    """))
    require(keys == actual, "changed integer operator keys")


def check_handler_targets(conn, pg):
    from check_handler_cli import check_encoding_names
    check_encoding_names(pg)
    require(conn.execute("""
        SELECT NOT EXISTS (SELECT FROM pg_namespace WHERE nspname IN ('unavailable','witness_1','absent_schema'))
           AND NOT EXISTS (SELECT FROM pg_proc WHERE proname IN ('witness_1','absent_f')
                            OR pronamespace='public'::regnamespace)
           AND NOT EXISTS (SELECT FROM pg_am WHERE amname IN ('witness_1','absent_am'))
           AND pg_char_to_encoding('value_1')=-1 AND pg_char_to_encoding('no_such_encoding')=-1
    """).fetchone() == (True,), "unexpected handler, namespace or encoding")


def description_snapshot(conn):
    return {(catalog, oid, sub): value for catalog, oid, sub, value in conn.execute("""
        SELECT classoid::regclass::text, objoid, objsubid, description FROM pg_description
    """)}


def observe_comment(conn, before, result):
    change = result["outputInitialDescription"]
    addr = change["address"]
    key = (addr["catalog"], addr["oid"], addr["subId"])
    require(key[0] in ("pg_type", "pg_cast") and key[2] == 0 and
            change["before"] == before.get(key), ("bad original comment", key, change))
    expected = before.copy()
    if change["after"] is None:
        expected.pop(key, None)
    else:
        expected[key] = change["after"]
    require(description_snapshot(conn) == expected, ("unexpected pg_description changes", change))
    require(result.get("catalogUnchanged", False) is (expected == before), ("comment change flag", change))
    return change


def observe(conn, row):
    kind, name, detail = row["kind"], row["name"], row["detail"]

    def single(sql, value=name):
        stored, = conn.execute(sql, (value,)).fetchall()
        return stored

    owner = "sqlean_test"
    if kind == "configuration":
        def config(key):
            return single("""
                SELECT pg_get_userbyid(cfgowner), cfgparser::int,
                       ARRAY(SELECT ARRAY[maptokentype,mapseqno,mapdict::int] FROM pg_ts_config_map
                             WHERE mapcfg=oid ORDER BY maptokentype,mapseqno)
                FROM pg_ts_config WHERE oid=%s::regconfig
            """, key)
        stored = config("public." + '"' + name.replace('"', '""') + '"')
        require(stored == config("pg_catalog." + detail), ("mismatched config copy", row))
    elif kind == "dictionary":
        stored = single("""
            SELECT pg_get_userbyid(dictowner), tmplname, dictinitoption FROM pg_ts_dict
            JOIN pg_ts_template ON dicttemplate=pg_ts_template.oid
            WHERE dictnamespace='public'::regnamespace AND dictname=%s
              AND tmplnamespace='pg_catalog'::regnamespace
        """)
        # pg_ts_dict preserves option order and literal values. Bind both
        # to the structured result along with the resolved template identity.
        options = row.get("initOptions", [])
        require(all(re.fullmatch("[a-z]+", k) and re.fullmatch("[a-z_]+", v) for k, v in options),
                ("unexpected dictionary argument", options))
        rendered = ", ".join(f"{k} = '{v}'" for k, v in options) or None
        require(stored == (owner, detail, rendered), (row, stored))
    elif kind == "template":
        stored = single("""
            SELECT tmpllexize::regproc::text, tmplinit::oid FROM pg_ts_template
            WHERE tmplnamespace='public'::regnamespace AND tmplname=%s
        """)
        require(stored == (detail, 0), (row, stored))
    elif kind == "parser":
        stored = single("""
            SELECT prsstart::regproc::text, prstoken::regproc::text, prsend::regproc::text,
                   prsheadline::oid, prslextype::regproc::text FROM pg_ts_parser
            WHERE prsnamespace='public'::regnamespace AND prsname=%s
        """)
        require(detail == "default" and stored == ("prsd_start", "prsd_nexttoken", "prsd_end", 0, "prsd_lextype"),
                (row, stored))
    elif kind == "transform":
        stored = single("""
            SELECT t.typname, l.lanname, x.trffromsql::regprocedure::text, x.trftosql::regprocedure::text
            FROM pg_transform x JOIN pg_type t ON x.trftype=t.oid JOIN pg_language l ON x.trflang=l.oid
            WHERE t.typnamespace='pg_catalog'::regnamespace AND t.typname=%s
        """)
        require(stored == (name, detail, "prsd_lextype(internal)", "int4recv(internal)"), (row, stored))
    elif kind == "refresh":
        stored = single("""
            SELECT pg_get_userbyid(collowner), collprovider, collencoding, collversion,
                   pg_collation_actual_version(oid)
            FROM pg_collation WHERE collnamespace='pg_catalog'::regnamespace AND collname=%s
              AND collencoding IN (-1, 6)
        """)
        provider, encoding = {"en-x-icu": ("i", -1), "en_US": ("c", 6)}[name]
        require(stored == (owner, provider, encoding, detail, detail), (row, stored))
    elif kind == "collation":
        stored = single("""
            SELECT pg_get_userbyid(collowner), collprovider, collcollate, collctype, collisdeterministic,
                   collencoding FROM pg_collation WHERE collnamespace='public'::regnamespace AND collname=%s
        """)
        require(stored[:-1] == (owner, "c", detail, detail, True) and stored[-1] in (-1, 6), (row, stored))
    elif kind in ("table", "index"):
        stored = single("SELECT amtype, amhandler::regproc::text FROM pg_am WHERE amname=%s")
        require(stored == (kind[0], detail), (row, stored))
    elif kind == "language":
        stored = single("""
            SELECT pg_get_userbyid(lanowner), lanplcallfoid::regproc::text, lanpltrusted,
                   laninline::oid, lanvalidator::oid FROM pg_language WHERE lanname=%s
        """)
        require(stored == (owner, detail, False, 0, 0), (row, stored))
    else:
        require(kind in ("conversion", "default-conversion"), row)
        stored = single("""
            SELECT pg_get_userbyid(conowner), condefault, conproc::regproc::text,
                   pg_encoding_to_char(conforencoding), pg_encoding_to_char(contoencoding)
            FROM pg_conversion WHERE connamespace='public'::regnamespace AND conname=%s
        """)
        require(stored == (owner, kind == "default-conversion", detail, "LATIN1", "UTF8"), (row, stored))
    return [row, stored]


def probe(conn, approved, text, result, expected, notice_count=None):
    import psycopg
    require(text in approved and result["profile"] == PROFILE, "unreviewed initial object command")
    stored, skipped, notices = None, False, []

    def notice(diag):
        if diag.severity_nonlocalized == "NOTICE":
            notices.append(diag.sqlstate)

    conn.add_notice_handler(notice)
    try:
        with conn.transaction(force_rollback=True):
            before = description_snapshot(conn) if "outputInitialDescription" in result else None
            conn.execute(text, prepare=False)
            require(expected == "00000", ("unexpected native success", text, expected))
            if before is not None:
                require(approved[text] == "CommentStmt", "expected COMMENT")
                stored = observe_comment(conn, before, result)
            else:
                row = result["outputInitialObject"]
                skipped = row["skipped"]
                require(skipped is result.get("catalogUnchanged", False), (row, result))
                if row["kind"] == "refresh":
                    require(notices == ["00000"], "expected unchanged collation version")
                if skipped:
                    require(approved[text] == "DropStmt" and row["kind"] == "absent" and notices, (row, text))
                    if notice_count is not None:
                        require(notices == ["00000"] * notice_count, ("unexpected skipped target count", notices))
                    stored = [row, notices]
                else:
                    stored = observe(conn, row)
    except psycopg.Error as exc:
        require(exc.sqlstate == expected != "00000", (text, exc.sqlstate, expected, str(exc)))
    finally:
        conn.remove_notice_handler(notice)
    digest = sha(json.dumps(stored, sort_keys=True)) if stored is not None else None
    return {"initialCatalogObject": {"sqlstate": expected, "skipped": skipped, "catalogSha256": digest}}


def validate(receipt, row):
    item = receipt.get("initialCatalogObject", {})
    code = receipt["sourceSqlstate"]
    stored = item.get("catalogSha256")
    require(applies(row) and item.get("sqlstate") == code and "catalogSha256" in item and
            item.get("skipped") is (row["nativeNodeOrState"] == "DropStmt" and code == "00000") and
            ((receipt["status"] == "valid" and code == "00000" and isinstance(stored, str)
              and re.fullmatch("[0-9a-f]{64}", stored)) or
             (receipt["status"] == "invalid" and code != "00000" and stored is None)),
            "wrong catalog object observation")


def validate_observations(rows):
    items = sorted((r["sqlSha256"], r["canonicalSha256"], r["node"], r["initialCatalogObject"])
                   for r in rows if "initialCatalogObject" in r)
    require(len(items) == 516 and sha(json.dumps(items, sort_keys=True)) == OBSERVATIONS,
            "changed catalog object observations")
    return len(items)


CASES = [
    ("DefineStmt", 'CREATE COLLATION demo FROM "C"', "00000"),
    ("DefineStmt", "CREATE COLLATION demo (locale='POSIX')", "00000"),
    ("DefineStmt", 'CREATE COLLATION demo FROM "default"', "42P17"),
    ("DefineStmt", 'CREATE COLLATION unavailable.demo FROM "C"', "3F000"),
    ("DefineStmt", 'CREATE COLLATION demo (locale="C", deterministic=false)', "0A000"),
    ("DefineStmt", "CREATE TEXT SEARCH CONFIGURATION demo (COPY=english)", "00000"),
    ("DefineStmt", "CREATE TEXT SEARCH CONFIGURATION demo (COPY=public.simple)", "42704"),
    ("DefineStmt", "CREATE TEXT SEARCH DICTIONARY demo (template=pg_catalog.simple)", "00000"),
    ("DefineStmt", "CREATE TEXT SEARCH TEMPLATE demo (lexize=dsimple_lexize)", "00000"),
    ("DefineStmt", "CREATE TEXT SEARCH PARSER demo (start=prsd_start, gettoken=prsd_nexttoken, "
                   "end=prsd_end, lextypes=prsd_lextype)", "00000"),
    ("AlterTSDictionaryStmt", "ALTER TEXT SEARCH DICTIONARY demo (CaseSensitive = off)", "42704"),
    ("CreateConversionStmt", "CREATE DEFAULT CONVERSION demo FOR 'LATIN1' TO 'UTF8' FROM iso8859_1_to_utf8", "00000"),
    ("CreatePLangStmt", "CREATE LANGUAGE demo HANDLER plpgsql_call_handler", "00000"),
    ("CreateAmStmt", "CREATE ACCESS METHOD demo TYPE INDEX HANDLER bthandler", "00000"),
    ("CreateAmStmt", "CREATE ACCESS METHOD demo TYPE TABLE HANDLER gisthandler", "42809"),
    ("DropStmt", "DROP COLLATION IF EXISTS public.missing", "00000"),
    ("DropStmt", "DROP TEXT SEARCH TEMPLATE IF EXISTS absent.demo", "00000"),
    ("DropStmt", "DROP OPERATOR IF EXISTS ###(int4, int4)", "00000"),
    ("DropStmt", "DROP CAST IF EXISTS (text AS text)", "00000"),
    ("DropStmt", "DROP TRANSFORM IF EXISTS FOR int4 LANGUAGE plpgsql", "00000"),
    ("DropStmt", "DROP OPERATOR ###(int4, NONE)", "42601"),
    ("DropStmt", "DROP OPERATOR IF EXISTS ###(int4, NONE)", "00000"),
    ("CommentStmt", "COMMENT ON OPERATOR ###(missing, NONE) IS NULL", "42704"),
    ("AlterObjectSchemaStmt", "ALTER OPERATOR absent.###(int4, int4) SET SCHEMA public", "42883"),
    ("CommentStmt", "COMMENT ON OPERATOR ###(int4, int4) IS NULL", "42883"),
    ("AlterObjectSchemaStmt", "ALTER OPERATOR ###(int4, int4) SET SCHEMA absent", "42883"),
    ("RenameStmt", "ALTER CONVERSION absent RENAME TO demo", "42704"),
    ("CreateEventTrigStmt", "CREATE EVENT TRIGGER demo ON ddl_command_end EXECUTE FUNCTION pg_backend_pid()", "42P17"),
    ("AlterEventTrigStmt", "ALTER EVENT TRIGGER missing ENABLE", "42704"),
    ("AlterObjectDependsStmt", "ALTER INDEX missing DEPENDS ON EXTENSION absent", "42P01"),
    ("AlterExtensionContentsStmt", "ALTER EXTENSION missing ADD TYPE integer", "42704"),
    ("CreateCastStmt", "CREATE CAST (integer AS date) WITH FUNCTION absent(integer)", "42883"),
]
ADDITIONAL = [
    ("AlterObjectSchemaStmt", 'ALTER OPERATOR @-@(integer, integer) SET SCHEMA public', "42883"),
    ("AlterOpFamilyStmt", 'ALTER OPERATOR FAMILY unavailable USING btree ADD OPERATOR 2 < (int4,int4) FOR ORDER BY integer_ops', "42704"),
    ("AlterOperatorStmt", 'ALTER OPERATOR & (bit,bit) SET ("Join" = missing_estimator)', "42601"),
    ("CreateTransformStmt", 'CREATE TRANSFORM FOR integer LANGUAGE sql (FROM SQL WITH FUNCTION pg_catalog.prsd_lextype(internal), TO SQL WITH FUNCTION pg_catalog.int4recv(internal))', "00000"),
    ("AlterCollationStmt", 'ALTER COLLATION pg_catalog."en-x-icu" REFRESH VERSION', "00000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=ispell_sample, dictfile=ispell_sample)', "00000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=hunspell_sample, dictfile=ispell_sample)', "00000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=hunspell_sample_long, dictfile=ispell_sample)', "F0000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=hunspell_sample_num, dictfile=ispell_sample)', "F0000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=ispell_sample, dictfile=hunspell_sample_long)', "00000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=hunspell_sample, dictfile=hunspell_sample_long)', "00000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=hunspell_sample_long, dictfile=hunspell_sample_long)', "00000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=hunspell_sample_num, dictfile=hunspell_sample_long)', "00000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=ispell_sample, dictfile=hunspell_sample_num)', "00000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=hunspell_sample, dictfile=hunspell_sample_num)', "00000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=hunspell_sample_long, dictfile=hunspell_sample_num)', "F0000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, afffile=hunspell_sample_num, dictfile=hunspell_sample_num)', "00000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, "dictFile"=ispell_sample, afffile=ispell_sample)', "22023"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=ispell, dictfile=ispell_sample, "AffFile"=ispell_sample)', "22023"),
    ("DefineStmt", "CREATE TEXT SEARCH DICTIONARY t (template=pg_catalog.synonym, synonyms='synonym_sample')", "00000"),
    ("DefineStmt", 'CREATE TEXT SEARCH DICTIONARY t (template=thesaurus, dictionary=english_stem, dictfile=thesaurus_sample)', "00000"),
]
ADDITIONAL_HASH = "ab371f4c3d55ab940d2fddc92c6c12ed072542f8af23d3b299583954ebba05dd"


def address_cases():
    # Spell both unqualified and qualified targets. Operator groups first
    # bind the index access method, even if the target schema is missing.
    namespaced = ["COLLATION", "CONVERSION", "DOMAIN", "TYPE", "STATISTICS",
                  "TEXT SEARCH DICTIONARY", "TEXT SEARCH CONFIGURATION"]
    simple = ["LANGUAGE", "SCHEMA", "FOREIGN DATA WRAPPER", "SERVER",
              "EVENT TRIGGER", "PUBLICATION", "SUBSCRIPTION"]
    for name in namespaced + simple:
        for role in ("CURRENT_ROLE", "CURRENT_USER", "SESSION_USER"):
            yield "AlterOwnerStmt", f"ALTER {name} witness_1 OWNER TO {role}", "3F000" if name == "SCHEMA" else "42704"
        if name in namespaced:
            yield "AlterOwnerStmt", f"ALTER {name} witness_1 . witness_1 OWNER TO CURRENT_ROLE", "3F000"
    for name in ("OPERATOR CLASS", "OPERATOR FAMILY"):
        for path, role in [("witness_1", "CURRENT_ROLE"), ("witness_1", "CURRENT_USER"),
                           ("witness_1", "SESSION_USER"), ("witness_1 . witness_1", "CURRENT_ROLE")]:
            yield "AlterOwnerStmt", f"ALTER {name} {path} USING witness_1 OWNER TO {role}", "42704"
    for kind in ("FUNCTION", "PROCEDURE", "ROUTINE"):
        yield "AlterOwnerStmt", f"ALTER {kind} witness_1 ( ) OWNER TO CURRENT_ROLE", "42883"
    yield "AlterOwnerStmt", "ALTER PROCEDURAL LANGUAGE witness_1 OWNER TO CURRENT_ROLE", "42704"
    for oid, role in [("1.25", "CURRENT_ROLE"), ("1.25", "CURRENT_USER"), ("1.25", "SESSION_USER"),
                      ("+ 1.25", "CURRENT_ROLE"), ("- 1.25", "CURRENT_ROLE"), ("1", "CURRENT_ROLE")]:
        yield "AlterOwnerStmt", f"ALTER LARGE OBJECT {oid} OWNER TO {role}", "42704" if oid == "1" else "22P02"
    types = ["INT", "SETOF INT", "INT ARRAY [ 1 ]", "SETOF INT ARRAY [ 1 ]", "INT ARRAY", "SETOF INT ARRAY"]
    for kind, code in [("TYPE", "00000"), ("DOMAIN", "42809")]:
        for typ in types:
            yield "CommentStmt", f"COMMENT ON {kind} {typ} IS NULL", code
        yield "CommentStmt", f"COMMENT ON {kind} INT IS 'value_1'", code
    for source, target in [(t, "INT") for t in types] + [("INT", t) for t in types[1:]]:
        yield "CommentStmt", f"COMMENT ON CAST ( {source} AS {target} ) IS NULL", "42704"
    yield "CommentStmt", "COMMENT ON CAST ( INT AS INT ) IS 'value_1'", "42704"
    for oid in ["1.25", "+ 1.25", "- 1.25"]:
        yield "CommentStmt", f"COMMENT ON LARGE OBJECT {oid} IS NULL", "22P02"
    yield "CommentStmt", "COMMENT ON LARGE OBJECT 1.25 IS 'value_1'", "22P02"


ADDRESS_CASES = list(address_cases()) + [
    ("AlterOwnerStmt", "ALTER EVENT TRIGGER demo OWNER TO CURRENT_USER", "42704"),
    ("AlterOwnerStmt", "ALTER DOMAIN public.absent OWNER TO SESSION_USER", "42704"),
    ("AlterOwnerStmt", "ALTER FUNCTION absent.f(int) OWNER TO CURRENT_ROLE", "3F000"),
    ("AlterOwnerStmt", "ALTER PROCEDURE public.f(integer, text[]) OWNER TO CURRENT_USER", "42883"),
    ("AlterOwnerStmt", "ALTER ROUTINE absent.f(no_type) OWNER TO SESSION_USER", "42704"),
    ("AlterOwnerStmt", "ALTER OPERATOR FAMILY absent.f USING btree OWNER TO CURRENT_ROLE", "3F000"),
    ("AlterOwnerStmt", "ALTER OPERATOR CLASS absent.c USING heap OWNER TO SESSION_USER", "55000"),
    ("AlterOwnerStmt", "ALTER OPERATOR CLASS public.int4_ops USING btree OWNER TO CURRENT_USER", "42704"),
    ("AlterOwnerStmt", "ALTER LARGE OBJECT -1 OWNER TO CURRENT_ROLE", "42704"),
    ("AlterOwnerStmt", "ALTER LARGE OBJECT 4294967296 OWNER TO SESSION_USER", "22003"),
    ("CommentStmt", "COMMENT ON LARGE OBJECT -2147483649 IS NULL", "22003"),
    ("CommentStmt", "COMMENT ON LARGE OBJECT 4294967295 IS NULL", "42704"),
    ("CommentStmt", "COMMENT ON LARGE OBJECT 1e2 IS NULL", "22P02"),
    ("CommentStmt", "COMMENT ON TYPE pg_catalog.int4[] IS 'array comment'", "00000"),
    ("CommentStmt", "COMMENT ON TYPE text IS ''", "00000"),
    ("CommentStmt", "COMMENT ON TYPE pg_catalog.pg_class IS 'row type'", "00000"),
    ("CommentStmt", "COMMENT ON TYPE SETOF bigint[][] IS 'quoted '' text'", "00000"),
    ("CommentStmt", "COMMENT ON DOMAIN pg_catalog.text IS 'wrong kind'", "42809"),
    ("CommentStmt", "COMMENT ON CAST (integer AS bigint) IS 'widen'", "00000"),
    ("CommentStmt", "COMMENT ON CAST (text AS integer) IS NULL", "42704"),
    ("CommentStmt", "COMMENT ON CAST (numeric AS numeric) IS 'typmod'", "00000"),
    ("CommentStmt", "COMMENT ON CAST (absent.t AS missing) IS NULL", "3F000"),
]
ADDRESS_HASH = "709450c19312b5560dc38e4775265b2c2f9767bcc821d314c0c7dc3fc9013b19"


def drop_cases():
    for kind, code in [("TYPE", "2BP01"), ("DOMAIN", "42809")]:
        for guard in ["", "IF EXISTS "]:
            for suffix in ["", " , INT", " CASCADE", " RESTRICT"]:
                yield "DropStmt", f"DROP {kind} {guard}INT{suffix}", code
    variants = ["SETOF INT", "INT ARRAY [ 1 ]", "SETOF INT ARRAY [ 1 ]", "INT ARRAY", "SETOF INT ARRAY"]
    for typ in variants:
        yield "DropStmt", "DROP TYPE " + typ, "2BP01"
        yield "DropStmt", "DROP TYPE INT , " + typ, "2BP01"
    yield "DropStmt", "DROP TYPE INT , INT , INT", "2BP01"
    for count, guard in [(2, ""), (3, ""), (2, "IF EXISTS ")]:
        names = " , ".join(["witness_1 ( * )"] * count)
        yield "DropStmt", f"DROP AGGREGATE {guard}{names}", "00000" if guard else "42883"
    for typ in ["INT", *variants]:
        yield "DropStmt", f"DROP OPERATOR ~ ( {typ} , INT )", "42883"
        yield "DropStmt", f"DROP OPERATOR ~ ( NONE , {typ} )", "42883" if "ARRAY" in typ else "2BP01"
        if typ != "INT":
            yield "DropStmt", f"DROP OPERATOR ~ ( INT , {typ} )", "42883"
        if typ.startswith("SETOF"):
            yield "DropStmt", f"DROP OPERATOR ~ ( {typ} , NONE )", "42601"


DROP_CASES = list(drop_cases()) + [
    ("DropStmt", "DROP TYPE integer, absent_t", "42704"),
    ("DropStmt", "DROP TYPE IF EXISTS integer, absent_t", "2BP01"),
    ("DropStmt", "DROP TYPE IF EXISTS absent_t, int4[]", "2BP01"),
    ("DropStmt", "DROP DOMAIN int, absent_t", "42809"),
    ("DropStmt", "DROP DOMAIN IF EXISTS absent_t, text", "42809"),
    ("DropStmt", "DROP TYPE integer, absent_schema.t", "3F000"),
    ("DropStmt", "DROP OPERATOR IF EXISTS +(int4, int4)", "2BP01"),
    ("DropStmt", "DROP OPERATOR IF EXISTS !=(int4, int4)", "2BP01"),
    ("DropStmt", "DROP OPERATOR ~ (NONE,smallint)", "2BP01"),
    ("DropStmt", "DROP OPERATOR ~ (NONE,bigint[])", "42883"),
    ("DropStmt", "DROP OPERATOR + (smallint,bigint)", "2BP01"),
    ("DropStmt", "DROP OPERATOR << (bigint,integer)", "2BP01"),
    ("DropStmt", "DROP OPERATOR << (integer,bigint)", "42883"),
    ("DropStmt", "DROP OPERATOR IF EXISTS ~ (int[],int)", "00000"),
    ("DropStmt", "DROP OPERATOR public.+ (integer,integer)", "42883"),
    ("DropStmt", "DROP AGGREGATE IF EXISTS absent_a(*), absent_b(int)", "00000"),
]
DROP_HASH = "4198410f0387169c8339a4e6b40269d71821aa158a26b872a9fd826456a4392b"


# Each missing access method, handler or encoding precedes member processing
# and invocation. The native run checks for absence before either spelling.
HANDLER_CASES = [
    ("CreateOpClassStmt",
     "CREATE OPERATOR CLASS witness_1 FOR TYPE SETOF INT USING witness_1 AS STORAGE INT", "42704"),
    ("CreateOpClassStmt",
     "CREATE OPERATOR CLASS witness_1 FOR TYPE SETOF INT ARRAY [ 1 ] USING witness_1 AS STORAGE INT", "42704"),
    ("CreateOpClassStmt",
     "CREATE OPERATOR CLASS witness_1 FOR TYPE SETOF INT ARRAY USING witness_1 AS STORAGE INT", "42704"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD FUNCTION 1 AUTHORIZATION", "42704"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD FUNCTION 1 ( INT ) AUTHORIZATION", "42704"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD STORAGE INT , FUNCTION 1 AUTHORIZATION", "42704"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD STORAGE INT , FUNCTION 1 ( INT ) AUTHORIZATION", "42704"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD OPERATOR 1 ~ FOR ORDER BY witness_1", "42704"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD FUNCTION 1 witness_1 ( )", "42704"),
    ("AlterOpFamilyStmt", "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD FUNCTION 1 witness_1", "42704"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD FUNCTION 1 ( INT , INT ) AUTHORIZATION", "42704"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD FUNCTION 1 ( INT ) witness_1 ( )", "42704"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD FUNCTION 1 ( INT ) witness_1", "42704"),
    ("AlterOpFamilyStmt", "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD STORAGE SETOF INT", "42704"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD STORAGE SETOF INT ARRAY [ 1 ]", "42704"),
    ("AlterOpFamilyStmt", "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD STORAGE SETOF INT ARRAY", "42704"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY witness_1 USING witness_1 ADD OPERATOR 1 ~ FOR ORDER BY witness_1 . witness_1", "42704"),
    ("CreateConversionStmt", "CREATE CONVERSION witness_1 FOR 'value_1' TO 'value_1' FROM witness_1", "42704"),
    ("CreatePLangStmt", "CREATE LANGUAGE witness_1 HANDLER witness_1", "42883"),
    ("CreatePLangStmt", "CREATE OR REPLACE LANGUAGE witness_1 HANDLER witness_1", "42883"),
    ("CreatePLangStmt", "CREATE TRUSTED LANGUAGE witness_1 HANDLER witness_1", "42883"),
    ("CreatePLangStmt", "CREATE PROCEDURAL LANGUAGE witness_1 HANDLER witness_1", "42883"),
    ("CreatePLangStmt", "CREATE LANGUAGE witness_1 HANDLER witness_1 . witness_1", "3F000"),
    ("CreatePLangStmt", "CREATE LANGUAGE witness_1 HANDLER witness_1 INLINE witness_1", "42883"),
    ("CreatePLangStmt", "CREATE LANGUAGE witness_1 HANDLER witness_1 NO VALIDATOR", "42883"),
    ("CreatePLangStmt", "CREATE LANGUAGE witness_1 HANDLER witness_1 . witness_1 . witness_1", "0A000"),
    ("CreatePLangStmt", "CREATE LANGUAGE witness_1 HANDLER witness_1 INLINE witness_1 . witness_1", "42883"),
    ("CreatePLangStmt", "CREATE LANGUAGE witness_1 HANDLER witness_1 VALIDATOR witness_1", "42883"),
    ("CreatePLangStmt", "CREATE LANGUAGE witness_1 HANDLER witness_1 VALIDATOR witness_1 . witness_1", "42883"),
    ("CreateAmStmt", "CREATE ACCESS METHOD witness_1 TYPE INDEX HANDLER witness_1 . witness_1", "3F000"),
    ("CreateConversionStmt",
     "CREATE DEFAULT CONVERSION witness_1 FOR 'value_1' TO 'value_1' FROM witness_1", "42704"),
    ("CreateConversionStmt",
     "CREATE CONVERSION witness_1 FOR 'value_1' TO 'value_1' FROM witness_1 . witness_1", "42704"),
    ("CreateOpClassStmt",
     "CREATE OPERATOR CLASS fresh FOR TYPE SETOF integer USING absent_am AS STORAGE text", "42704"),
    ("CreateOpClassStmt",
     "CREATE OPERATOR CLASS absent_schema.fresh FOR TYPE SETOF int USING absent_am AS STORAGE int", "3F000"),
    ("AlterOpFamilyStmt",
     "ALTER OPERATOR FAMILY absent_schema.f USING absent_am ADD STORAGE SETOF integer", "42704"),
    ("CreatePLangStmt", "CREATE LANGUAGE demo HANDLER public.plpgsql_call_handler", "42883"),
    ("CreatePLangStmt", "CREATE LANGUAGE demo HANDLER unavailable.f VALIDATOR unavailable.g", "3F000"),
    ("CreateConversionStmt",
     "CREATE CONVERSION demo FOR 'LATIN1' TO 'no_such_encoding' FROM unavailable.f", "42704"),
    ("CreateConversionStmt", "CREATE CONVERSION demo FOR 'LATIN1' TO 'UTF8' FROM absent_f", "42883"),
    ("CreateAmStmt", "CREATE ACCESS METHOD demo TYPE TABLE HANDLER public.heap_tableam_handler", "42883"),
]
HANDLER_HASH = "743324c8cba6bdc5c3bb6358d8f4ec09669b3ce519457e64e0f165b125fb9793"

# Newly decided operator and count signatures have paired native
# coverage in check_initial_operator_ddl_cli.py.
# Resolved stock controls have paired native checks in check_initial_stock_actions_cli.py.
ADDITIONAL_DECISIONS = [
    ('CREATE OPERATOR CLASS keyset FOR TYPE date USING gist AS OPERATOR 1 <', '00000'),
    ('CREATE LANGUAGE pg_new HANDLER int4in', '42883'),
    ("CREATE CONVERSION x FOR 'UTF8' TO 'LATIN1' FROM iso8859_1_to_utf8", 'XX000'),
    ('DROP COLLATION IF EXISTS "en-x-icu"', '00000'),
    ('DROP OPERATOR IF EXISTS - (float8,float8), public.%##(NONE,int)', '2BP01'),
    ('DROP TYPE pg_catalog.pg_roles CASCADE', '2BP01'),
    ('DROP AGGREGATE count(anyelement), absent_name(int)', '42883'),
    ('DROP TEXT SEARCH DICTIONARY english_stem', '2BP01'),
    ('DROP CONVERSION iso_8859_1_to_utf8,missing', '42704'),
    ('ALTER LANGUAGE plpgsql OWNER TO pg_monitor', '00000'),
    ('ALTER TYPE pg_catalog.int4 OWNER TO pg_monitor', '00000'),
    ('ALTER SCHEMA public OWNER TO pg_monitor', '00000'),
    ('ALTER OPERATOR FAMILY integer_ops USING btree OWNER TO pg_monitor', '00000'),
    ('ALTER FUNCTION pg_catalog.abs(int) OWNER TO pg_monitor', '00000'),
    ('COMMENT ON TYPE information_schema.unknown IS NULL', '42704'),
]


# In the initial database both names are absent. With only tables supplied,
# IF EXISTS can still encounter a live object or fail a permission check.
CONDITIONAL_DROPS = {
    "DROP COLLATION IF EXISTS public.missing": ("pg_collation", ["public", "missing"]),
    "DROP TEXT SEARCH TEMPLATE IF EXISTS absent.demo": ("pg_ts_template", ["absent", "demo"]),
}


def check_registration(report, native):
    from check_handler_registration_cli import inspect
    from transition_replay import verdict
    require(report["externalConditions"] and
            (report["status"], report.get("diagnostic", {}).get("code")) == verdict(native["state"]),
            (native, report))
    inspect(report, native)


def record_binding(observations, source, report, sqlstate):
    """Record both spellings before comparing the compact projection with its pin."""
    key = "searchBinding" if "searchBinding" in report else "collationBinding"
    require(report[key] and report["externalConditions"] and
            report["status"] == ("valid" if sqlstate == "00000" else "invalid") and
            report.get("diagnostic", {}).get("code") == (None if sqlstate == "00000" else "postgresql." + sqlstate),
            (source, sqlstate, report))
    observations.setdefault(source, []).append(report)


def check_bindings(observations, count, pin):
    from check_domain_production_pairs_cli import digest
    require(len(observations) == count and all(len(v) == 2 and v[0] == v[1] for v in observations.values()),
            "compact search or collation control coverage changed")
    require(digest([(q, v[0]) for q, v in observations.items()]) == pin, "compact catalog binding drift")


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    pairs = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in CASES]
    require(fingerprint(pairs) == CONTROL_HASH, "changed catalog object controls")
    additional = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in ADDITIONAL]
    require(fingerprint(additional) == ADDITIONAL_HASH, "changed additional native controls")
    pairs.extend(additional)
    addresses = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in ADDRESS_CASES]
    require(len(addresses) == 119 and fingerprint(addresses) == ADDRESS_HASH, "changed owner or address controls")
    pairs.extend(addresses)
    drops = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in DROP_CASES]
    require(len(drops) == 66 and fingerprint(drops) == DROP_HASH, "changed pinned or absent DROP controls")
    pairs.extend(drops)
    handlers = [(node, sql, typed(args.binary, sql)[1]) for node, sql, _ in HANDLER_CASES]
    require(len(handlers) == 40 and fingerprint(handlers) == HANDLER_HASH, "changed handler or operator controls")
    pairs.extend(handlers)
    approved = {q: node for node, s, c in pairs for q in (s, c)}
    with connection(args) as pg, TemporaryDirectory() as tmp:
        explicit = Path(tmp) / "schema.json"
        explicit.write_text('{"tables":[]}')
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                             dbname="postgres", autocommit=True) as conn:
            check_initial(conn)
            check_addresses(conn, pg)
            check_drop_targets(conn)
            check_handler_targets(conn, pg)
            original = description_snapshot(conn)
            transitions = []
            projected_owners = set()
            bindings = {}
            for (node, source, canonical), (_, _, code) in zip(
                    pairs, CASES + ADDITIONAL + ADDRESS_CASES + DROP_CASES + HANDLER_CASES, strict=True):
                results = []
                for text in (source, canonical):
                    result, _ = typed(args.binary, text)
                    supplied = typed(args.binary, text, explicit)[0]
                    if source.startswith(("ALTER LARGE OBJECT ", "COMMENT ON LARGE OBJECT ")) and code in {"22003","22P02"}:
                        require(supplied["status"] == "invalid" and supplied["diagnostic"]["code"] == "postgresql."+code,
                                ("large object input", text, supplied))
                    elif re.fullmatch(r"COMMENT ON DOMAIN (?:SETOF )?INT ARRAY(?: \[ 1 \])? IS NULL", source):
                        require(supplied["status"] == "invalid" and
                                supplied["diagnostic"]["code"] == "object_address.array_domain", (text, supplied))
                    elif source == "DROP TRANSFORM IF EXISTS FOR int4 LANGUAGE plpgsql":
                        from check_initial_standalone_objects_cli import restore as prior_object
                        prior = prior_object(supplied, code, fresh=result)
                        require(prior["diagnostic"]["code"] == "conversion.catalog"
                                and supplied["catalogUnchanged"], supplied)
                    elif source in CONDITIONAL_DROPS:
                        catalog, path = CONDITIONAL_DROPS[source]
                        effect = supplied.get("objectEffect", {})
                        require(supplied["status"] == "valid" and effect.get("kind") == "conditional-object-removal"
                                and effect["catalog"] == catalog and effect["paths"] == [path]
                                and effect["ifExists"] and effect["whenAbsent"] == "skip"
                                and effect["whenPresent"] == "resolve-authorize-delete"
                                and not {"catalogUnchanged", "removedAddresses", "skipped"} & supplied.keys(),
                                ("conditional object drop", text, supplied))
                    elif re.fullmatch(r"DROP TYPE (?:SETOF )?INT ARRAY(?: \[ 1 \])?", source):
                        require(supplied["status"] == "invalid" and
                                supplied["diagnostic"]["code"] == "object_drop.impossible", (text, supplied))
                    elif source.startswith(("DROP TYPE ", "DROP DOMAIN ")):
                        from check_object_visibility_cli import restore
                        require(restore(supplied, code)["status"] == "unsupported", text)
                    elif node == "CreateConversionStmt" and code == "42704":
                        require(supplied["status"] == "invalid" and
                                supplied["diagnostic"]["code"] == "handler.encoding" and
                                supplied.get("refutation") == "all-handler-catalogs",
                                ("unknown conversion encoding", text, supplied))
                    elif node in ("CreateConversionStmt", "CreatePLangStmt", "CreateAmStmt"):
                        # The initial projection checks names. Verify the conditional
                        # registration's OIDs and full added row in a second rollback.
                        native = dict(state=code)
                        if code == "00000":
                            from check_domain_production_pairs_cli import typed as documents
                            from check_handler_registration_cli import observe as registration
                            doc, = documents(args.binary, explicit, [text], dict(tables=[]))
                            require(doc["static"] == supplied and text in approved, text)
                            native = registration(conn, doc["ast"], text)
                            require(native["state"] == code, (text, native))
                        check_registration(supplied, native)
                    elif source.startswith("DROP OPERATOR ") and code == "42601":
                        require(supplied["status"] == "invalid" and
                                supplied["diagnostic"]["code"] == "operator_object.postfix" and
                                supplied["staticContract"]["resolution"] == "postfix", (text, supplied))
                    elif node == "AlterObjectDependsStmt" and source == "ALTER INDEX missing DEPENDS ON EXTENSION absent":
                        proof = supplied["staticContract"]
                        require(code == "42P01" and supplied["status"] == "invalid" and
                                supplied["diagnostic"]["code"] == "alter_object.missing_relation" and
                                supplied["refutation"] == "closed-alter-relation" and
                                proof["resolution"] == "closed-relations" and proof["missingRelation"] == ["missing"] and
                                proof["operation"] == "extensionDependency" and proof["targetKind"] == "index" and
                                proof["extensionName"] == "absent" and not proof["skipIfAbsent"],
                                ("missing index dependency", text, supplied))
                    elif node == "AlterOpFamilyStmt" and (" ADD STORAGE " in source or " ADD OPERATOR 1 ~ FOR ORDER BY " in source):
                        issue = "family_storage" if " ADD STORAGE " in source else "operator_types"
                        require(supplied["status"] == "invalid" and supplied["diagnostic"]["code"] == "opfamily."+issue
                                and supplied.get("refutation") == "operator-family-members",
                                ("family member declaration", text, supplied))
                    elif node == "AlterOwnerStmt" and "objectTransition" in supplied:
                        projected_owners.add(source)
                        action = supplied["objectTransition"]
                        missing = source.startswith("ALTER STATISTICS ")
                        require(code in {"42704", "3F000", "42883"} and
                                action["sqlstate"] == ("42704" if missing else None) and
                                supplied["status"] == ("invalid" if missing else "valid") and
                                action["before"] == action["after"] and
                                (missing or action["after"]["owner"] == "sqlean_test"), (text, action))
                    elif source == "ALTER CONVERSION absent RENAME TO demo":
                        change = supplied["objectTransition"]
                        require(code == "42704" and supplied["status"] == "valid" and
                                change["before"]["catalog"] == "pg_conversion" and
                                change["before"]["name"] == "absent" and
                                change["after"] == dict(change["before"], name="demo"), (text, supplied))
                    elif source == "DROP CAST IF EXISTS (text AS text)":
                        action = supplied["conversionTransition"]
                        require(code == "00000" and supplied["status"] == "valid" and supplied["catalogUnchanged"]
                                and action["before"] == action["after"] and action["before"]["casts"] == []
                                and supplied["externalConditions"], supplied)
                    elif node == "CreateCastStmt":
                        action = supplied["conversionTransition"]
                        # The fresh catalog has no application routine. The compact
                        # inventory specifies the exact unary function it requires.
                        require(code == "42883" and supplied["status"] == "valid" and supplied["externalConditions"]
                                and action["after"]["casts"][0]["function"] == action["before"]["functions"][0]["oid"]
                                and action["before"]["functions"][0]["name"] == "absent", supplied)
                    elif node == "CreateTransformStmt":
                        action = supplied["conversionTransition"]
                        trf, = action["after"]["transforms"]
                        require(code == "00000" and supplied["status"] == "valid" and supplied["externalConditions"]
                                and (trf["type"], trf["language"], trf["fromSql"], trf["toSql"]) ==
                                (23, 14, 3721, 2406), supplied)
                    elif node == "AlterObjectSchemaStmt":
                        # The initial catalog lacks the operator. The conditional move
                        # gives it a stable address and one ordinary namespace edge.
                        old, new = {
                            "ALTER OPERATOR absent.###(int4, int4) SET SCHEMA public": (16390, 2200),
                            "ALTER OPERATOR ###(int4, int4) SET SCHEMA absent": (2200, 16391),
                            "ALTER OPERATOR @-@(integer, integer) SET SCHEMA public": (2200, 2200),
                        }[source]
                        move = supplied["moveTransition"]
                        address = dict(catalog="pg_operator", oid=16384, subId=0)
                        require(code == "42883" and supplied["status"] == "valid" and
                                supplied["externalConditions"] and move["sqlstate"] is None and
                                move["address"] == address, (text, supplied))
                        for phase, oid in (("before", old), ("after", new)):
                            location = [dict(address=address, schemaOid=oid)]
                            require(move[phase] == dict(locations=location, dependencies=location), (text, move))
                    elif any(k in supplied for k in ("operatorTransition", "familyTransition", "addressTransition")):
                        # Keep the initial SQLSTATE below independent of the conditional inventory.
                        # Both spellings must agree on the entire compact report.
                        transition, = (supplied[k] for k in ("operatorTransition", "familyTransition", "addressTransition")
                                       if k in supplied)
                        state = transition["sqlstate"]
                        require(supplied["externalConditions"] and
                                (supplied["status"], supplied.get("diagnostic", {}).get("code")) ==
                                (("invalid", "postgresql." + state) if state else ("valid", None)), text)
                        if not results:
                            transitions.append((source, supplied))
                        else:
                            require(transitions[-1] == (source, supplied), text)
                    elif source == "DROP AGGREGATE IF EXISTS witness_1 ( * ) , witness_1 ( * )":
                        from check_role_routine_lookup_cli import restore
                        restore(supplied, code)
                        require(code == "00000" and supplied["roleRoutineLookup"]["skipped"] == 2, text)
                    elif source == "DROP AGGREGATE IF EXISTS absent_a(*), absent_b(int)":
                        # The stock projection skips both targets. The original
                        # overload and dependency requirements remain attached.
                        prior = dict(assurance="declarative", status="unsupported", evidence="none",
                                     profile="sqlean-pg16-operator-aggregate-ddl-v0.1",
                                     diagnostic=supplied["priorDiagnostic"], staticContract=supplied["staticContract"])
                        require(sha(json.dumps(prior, sort_keys=True, separators=(",", ":"))) ==
                                "266d8b836fabe3f1603412116d5d4b9a4398447b00e7bbcff2f15ca5099ca484",
                                ("aggregate prerequisites changed", text, prior))
                        require(code == "00000" and supplied["status"] == "valid" and
                                supplied["profile"] == "sqlean-pg16-control-definitions-v0.1" and
                                supplied["controlDefinition"] == dict(rule="guarded-aggregate", sqlstate=None, effect=None)
                                and supplied["externalConditions"] and supplied["catalogUnchanged"] and
                                result["outputInitialObject"]["skipped"], (text, supplied))
                    elif "addressLookup" in supplied:
                        from check_stock_addresses_cli import restore
                        restore(supplied, code)
                        if code == "00000":
                            lookup = supplied["addressLookup"]
                            change = result["outputInitialDescription"]
                            require(lookup["kind"] == "description" and
                                    all(lookup[k] == v for k, v in change["address"].items()) and
                                    (lookup["before"], lookup["after"]) == (change["before"], change["after"])
                                    and supplied["catalogUnchanged"] == (change["before"] == change["after"]),
                                    (text, lookup, change))
                    elif "maintenanceLookup" in supplied:
                        lookup = supplied["maintenanceLookup"]
                        require(lookup["kind"] == "collation" and supplied["externalConditions"]
                                and (lookup["sqlstate"] or "00000") == code, (text, supplied))
                        if code == "00000":
                            from check_maintenance_lookup_cli import version
                            before = version(conn, lookup["name"])
                            require(before[2] == before[3] == lookup["stored"], (text, supplied, before))
                    elif "definitionLookup" in supplied:
                        from check_definition_lookup_cli import refusal
                        require(node == "AlterTSDictionaryStmt" and code == "42704", (node, text, code))
                        require(refusal(supplied, "dictionary", code)["status"] == "unsupported", text)
                    elif "eventRegistration" in supplied:
                        from check_event_registration_cli import inspect, observe
                        event = json.loads(subprocess.run([args.binary, "--postgres-typed"], input=text, text=True,
                                                          capture_output=True, check=True).stdout)["statements"][0]
                        inspect(supplied, observe(conn, event["ast"], text))
                    elif "searchBinding" in supplied or "collationBinding" in supplied:
                        # The compact declaration presumes its target schema exists.
                        if source == 'CREATE COLLATION unavailable.demo FROM "C"':
                            require(code == "3F000", source)
                            with conn.transaction(force_rollback=True):
                                conn.execute("CREATE SCHEMA unavailable")
                                conn.execute(text)
                            record_binding(bindings, source, supplied, "00000")
                        else:
                            record_binding(bindings, source, supplied, code)
                    else:
                        require(supplied["status"] == "unsupported", text)
                    expected = "valid" if code == "00000" else "invalid"
                    require(result["status"] == expected and
                            (expected == "valid" or result["diagnostic"]["code"] == "postgresql." + code), result)
                    # A missing array comment leaves no visible delta. Verify
                    # the exact key even when deleting an absent description.
                    if node == "CommentStmt" and code == "00000" and "ARRAY" in source and "IS NULL" in source:
                        addr = result["outputInitialDescription"]["address"]
                        require(addr == {"catalog": "pg_type", "oid": 1007, "subId": 0}, ("array address", addr))
                    count = 2 if source.startswith("DROP AGGREGATE IF EXISTS") else None
                    results.append(probe(conn, approved, text, result, code, count))
                require(results[0] == results[1], (node, source, results))
            require(len(transitions) == 46 and sha(json.dumps(transitions, separators=(",", ":"))) ==
                    "0a282d4aef2969157762170cf3df87a11a4e341a22036ff0fc785f56fd2a6765",
                    "compact address, operator or family controls changed")
            check_bindings(bindings, 26, "9aa40b607e599ac6174a0da0ed62fce848016d7ba356e46727ce731cef878b74")
            require(len(projected_owners) == 42, "owner projection changed")
            check_initial(conn)
            check_drop_targets(conn)
            require(description_snapshot(conn) == original, "rollback left a changed pg_description")
    from check_initial_type_inputs_cli import check_control
    for sql, code in ADDITIONAL_DECISIONS:
        check_control(args.binary, sql, code)
    print(f"Passed {len(pairs)} paired catalog object commands and {len(ADDITIONAL_DECISIONS)} additional controls")


if __name__ == "__main__":
    main()
