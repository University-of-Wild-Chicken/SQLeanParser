#!/usr/bin/env python3
"""PG16.15 range, domain, handler, text-search and locale inputs.

The paired commands are pinned before a disposable local cluster starts.
Every command runs inside forced rollback and no filesystem path is
derived from a command or a rendering.
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_definitions_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


CASES = [
    ('CREATE TYPE r AS RANGE (subtype=time)', '00000'),
    ('CREATE TYPE r AS RANGE (subtype=time,canonical=f)', '42P17'),
    ("CREATE COLLATION c_local (provider=icu, locale='unprobed')", '00000'),
    ('CREATE LANGUAGE pg_new HANDLER int4in', '42883'),
    ("CREATE CONVERSION x FOR 'UTF8' TO 'LATIN1' FROM iso8859_1_to_utf8", 'XX000'),
    ('CREATE TYPE r AS RANGE (subtype=int,subtype_diff=pg_temp.no_such)', '42883'),
    ('CREATE TYPE r AS RANGE (subtype=int,subtype_diff=pg_catalog.int4eq)', '42P17'),
    ('CREATE TYPE pg_catalog.c AS (t polygon)', '42501'),
    ('CREATE TYPE c AS (f text COLLATE information_schema.unknown)', '42704'),
    ('CREATE TEXT SEARCH TEMPLATE s (lexize=upper)', '42883'),
    ('CREATE TEXT SEARCH PARSER s (headline=upper)', '42883'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=ispell,dictfile=unreviewed)', 'F0000'),
    ('CREATE TEXT SEARCH TEMPLATE s (lexize=information_schema.unverified)', '42883'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=french)', '00000'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=unverified_file,accept=false)', 'F0000'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=italian)', '00000'),
    ('CREATE DOMAIN pg_catalog.nosuch AS int DEFAULT 2', '00000'),
]
REVIEWED = "872257d1a1b99cba7b061bcf5b838445031dce478e7d5abd1b27653b9afbfd45"
NATIVE = "2473850a3123088f6d339efe4770dde52fd207555c9bd956ff216629db432690"

# These additional boundaries have independent coverage in the environment
# and domain replays. Keep the old probes and compare both spellings here.
EXPECTED = dict(CASES)
EXPECTED.update({
    'CREATE DOMAIN d AS integer DEFAULT 1.25e-3': '00000',
    'CREATE DOMAIN d AS integer CHECK (absent_column AT TIME ZONE absent_zone)': '42703',
    'CREATE DOMAIN public.line AS box CHECK (area(VALUE)>0)': '00000',
    'CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=custom)': 'F0000',
    'CREATE DOMAIN pg_catalog.box AS text CHECK (VALUE IS NOT NULL)': '42710',
})


def check_control(binary, source, code):
    original, canonical = typed(binary, source)
    rendered, again = typed(binary, canonical)
    require(again == canonical, (source, canonical, again))
    for result in (original, rendered):
        require(result["status"] == ("valid" if code == "00000" else "invalid") and
                (code == "00000" or result["diagnostic"]["code"] == "postgresql." + code),
                (source, code, result))


def files(conn):
    path = Path(conn.execute("SELECT setting FROM pg_config WHERE name='SHAREDIR'").fetchone()[0]) / "tsearch_data"
    dictionaries = {"ispell_sample", "hunspell_sample_long", "hunspell_sample_num"}
    stops = {"danish", "dutch", "english", "finnish", "french", "german", "hungarian", "italian",
             "nepali", "norwegian", "portuguese", "russian", "spanish", "swedish", "turkish"}
    for suffix, expected in ((".dict", dictionaries), (".stop", stops)):
        actual = {p.stem for p in path.glob("*" + suffix)}
        require(actual == expected, ("changed dictionary file inventory", suffix,
                                     {"missing": sorted(expected - actual), "extra": sorted(actual - expected)}))
    require(not any(os.path.lexists(path / f) for f in ("unreviewed.dict", "unverified_file.stop", "custom.stop")),
            "expected missing dictionary input")
    for name, pin in (
        ("french.stop", "6ca60ffd4257c35cc3981d0e923881c3d8b85c8c0f6ef7a6697bd4ae97200fd8"),
        ("italian.stop", "293d7841f198e4012f49e8e5653c3bfd073a58cea1259fa2c0fcec894167b628"),
    ):
        target = path / name
        require(not target.is_symlink() and digest(target.read_bytes()) == pin, ("changed stop list", name))


def snapshot(conn):
    from check_initial_catalog_inputs_cli import snapshot as stock, input_catalog
    stock(conn)
    input_catalog(conn)
    require(conn.execute("""
        SELECT oid, proname, proargtypes::text, prorettype, provolatile, prosrc, probin
          FROM pg_proc WHERE proname IN ('upper','int4eq','int4in','iso8859_1_to_utf8')
            AND pronamespace='pg_catalog'::regnamespace ORDER BY oid
        """).fetchall() == [
            (42, 'int4in', '2275', 23, 'i', 'int4in', None),
            (65, 'int4eq', '23 23', 16, 'i', 'int4eq', None),
            (871, 'upper', '25', 25, 'i', 'upper', None),
            (3849, 'upper', '3831', 2283, 'i', 'range_upper', None),
            (4236, 'upper', '4537', 2283, 'i', 'multirange_upper', None),
            (4374, 'iso8859_1_to_utf8', '23 23 2275 2281 23 16', 23, 'i', 'iso8859_1_to_utf8',
             '$libdir/utf8_and_iso8859_1')], "unexpected initial support signatures")
    require(conn.execute("""
        SELECT pg_my_temp_schema()=0
          AND NOT EXISTS(SELECT FROM pg_collation WHERE collnamespace='information_schema'::regnamespace)
          AND NOT EXISTS(SELECT FROM pg_proc WHERE proname='unverified')
          AND NOT EXISTS(SELECT FROM pg_type WHERE typname IN ('nosuch','_nosuch','c','_c'))
          AND EXISTS(SELECT FROM pg_type WHERE oid=604 AND typname='polygon' AND typtype='b')
          AND EXISTS(SELECT FROM pg_type WHERE oid=1083 AND typname='time' AND typalign='d'
                     AND typcategory='D' AND typcollation=0 AND NOT typispreferred)
          AND EXISTS(SELECT FROM pg_opclass WHERE oid=10038 AND opcintype=1083 AND opcmethod=403 AND opcdefault)
          AND current_setting('icu_validation_level')='warning'
        """).fetchone() == (True,), "unexpected type, schema or ICU inventory")
    files(conn)


def observe(conn, text):
    import psycopg
    from check_initial_administration_cli import created_type
    from check_initial_catalog_inputs_cli import dictionary
    with conn.transaction(force_rollback=True):
        try:
            conn.execute(text, prepare=False)
        except psycopg.Error as exc:
            return exc.sqlstate, exc.diag.source_function, None
        if text.startswith("CREATE TYPE "):
            value = {"typeCreation": {"created": created_type(conn, "CreateRangeStmt")}}
        elif text.startswith("CREATE COLLATION "):
            row, = conn.execute("""
                SELECT collname,collprovider,collisdeterministic,
                       CASE WHEN collencoding >= 0 THEN pg_encoding_to_char(collencoding) END,
                       collcollate,collctype,colliculocale,collicurules,collversion FROM pg_collation
                 WHERE collnamespace='public'::regnamespace AND collowner=10
            """).fetchall()
            keys = ("provider", "deterministic", "encoding", "collate", "ctype", "icu", "rules", "version")
            value = {"collation": {"name": row[0], "locale": dict(zip(keys, row[1:], strict=True))}}
        elif text.startswith("CREATE DOMAIN "):
            row, = conn.execute("""
                SELECT n.nspname,t.typname,pg_get_userbyid(t.typowner),b.typname,t.typnotnull,t.typtypmod,
                       t.typndims,t.typdefault FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
                  JOIN pg_type b ON b.oid=t.typbasetype JOIN pg_type a ON a.oid=t.typarray
                 WHERE t.typname='nosuch' AND t.typtype='d' AND t.typcollation=0 AND a.typelem=t.oid
                   AND b.typnamespace='pg_catalog'::regnamespace AND a.typnamespace=n.oid AND a.typname='_nosuch'
                   AND NOT EXISTS(SELECT FROM pg_constraint WHERE contypid=t.oid)
            """).fetchall()
            ns, name, owner, base, not_null, modifier, dims, default = row
            value = [dict(id=dict(schema=ns, name=name), owner=owner, base=dict(schema="pg_catalog", name=base),
                          notNull=not_null, modifier=modifier, dimensions=dims, defaultValue=default,
                          constraints=[], expressionChecks=[], values=[], collation=None)]
        else:
            require(text.startswith("CREATE TEXT SEARCH DICTIONARY "), ("unexpected successful command", text))
            value = dictionary(conn)
        return "00000", None, value


def replay(bins, pairs):
    from check_initial_database_transitions_cli import local_cluster
    require(digest(encoded(pairs)) == REVIEWED, "changed type inputs or rendered commands")
    rows = []
    with local_cluster(bins) as conn:
        snapshot(conn)
        for source, canonical, code in pairs:
            a, b = [observe(conn, text) for text in (source, canonical)]
            require(a == b and a[0] == code, (source, code, a, b))
            rows.append(a)
        snapshot(conn)
    require(digest(encoded(rows)) == NATIVE, "changed PG16.15 effects or first errors")
    return rows


def compare(result, row, text, executable):
    code, _, value = row
    ok = code == "00000"
    status = ("checked" if executable else "valid") if ok else ("rejected" if executable else "invalid")
    require(result["status"] == status and result.get("externalConditions"), (text, result))
    if not ok:
        require(result["diagnostic"]["code"] == "postgresql." + code and
                not any(k in result for k in ("outputDomainState", "initialAdministration", "outputInitialObject")),
                (text, result))
        return
    require(result["evidence"] == ("checker-acceptance" if executable else "declarative-derivation"), result)
    if text.startswith("CREATE DOMAIN "):
        actual = result["outputDomainState"]["domains"]
    elif text.startswith("CREATE TEXT SEARCH "):
        actual = result["outputInitialObject"]
    else:
        actual = result["initialAdministration"]
    require(encoded(value) == encoded(actual), (text, value, actual))


def main():
    from check_initial_objects_cli import check_bindings, check_registration, record_binding
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = [(text, typed(args.binary, text)[1], code) for text, code in CASES]
    rows = replay(args.local_bin, pairs)
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        bindings = {}
        for (source, canonical, _), row in zip(pairs, rows, strict=True):
            for text in (source, canonical):
                result, stable = typed(args.binary, text)
                require(stable == canonical, ("rendering", text))
                compare(result, row, text, False)
                for tier in ("contract", "checked"):
                    compare(assurance(args.binary, text, tier), row, text, tier == "checked")
                compact = typed(args.binary, text, empty)[0]
                from check_initial_standalone_ddl_cli import previous as before_ddl
                compact = before_ddl(compact, result, text)
                if source.startswith("CREATE TYPE "):
                    from check_type_transitions_cli import stock_report
                    stored = row[2]["typeCreation"]["created"] if row[2] else None
                    stock_report(compact, row[0], stored)
                elif source.startswith("CREATE LANGUAGE "):
                    check_registration(compact, dict(state=row[0]))
                elif source.startswith("CREATE CONVERSION ") and row[0] == "XX000":
                    from check_initial_standalone_objects_cli import restore as prior_object
                    old = prior_object(compact, row[0], fresh=result)
                    require(old["diagnostic"]["code"] == "handler.catalog", (text, old))
                elif "stopwords=unverified_file" in source:
                    proof = compact["utilityState"]
                    require(row[0] == proof["sqlstate"] == "F0000" and proof["file"] == "unverified_file.stop"
                            and compact["status"] == "invalid" and compact["externalConditions"] and
                            compact["diagnostic"]["code"] == "postgresql.F0000" and
                            compact["staticContract"]["kind"] == "search-definition-prerequisites", compact)
                elif "searchBinding" in compact or "collationBinding" in compact:
                    # The compact search inventory omits information_schema.
                    # The stock replay above still checks the missing function.
                    state = "3F000" if "information_schema.unverified" in source else row[0]
                    record_binding(bindings, source, compact, state)
                else:
                    require(compact["status"] == "unsupported",
                            ("explicit catalog inherited initial inputs", text))
        check_bindings(bindings, 7, "34609bef76a9849844612bc9f015c03e26f5d02b7cdec0045f46cc43f9683de9")
    counts = dict(Counter(code for code, _, _ in rows))
    require([digest(p.read_bytes()) for p in inputs] == hashes, "binary changed during replay")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "counts": counts, "pairs": pairs, "observations": rows,
                  "reviewedSha256": REVIEWED, "nativeSha256": NATIVE}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(rows)} paired PG16.15 type, method, locale and handler checks {counts}")


if __name__ == "__main__":
    main()
