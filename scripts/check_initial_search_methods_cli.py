#!/usr/bin/env python3
"""Check text-search support signatures and file-independent simple dictionaries."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_definitions_cli import typed
from check_initial_objects_cli import PROFILE, check_initial
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


# The input pin includes the expected SQLSTATE and both spellings. Only CREATE
# runs in a transaction. We never use a newly defined parser or template.
CASES = [
    ('CREATE TEXT SEARCH TEMPLATE x (init=dsimple_init,lexize=dsimple_lexize)', '00000'),
    ('CREATE TEXT SEARCH TEMPLATE x (init=dsimple_init)', '42P17'),
    ('CREATE TEXT SEARCH TEMPLATE x (lexize=absent)', '42883'),
    ('CREATE TEXT SEARCH PARSER x (start=prsd_start,gettoken=prsd_nexttoken,end=prsd_end,headline=prsd_headline,lextypes=prsd_lextype)', '00000'),
    ('CREATE TEXT SEARCH PARSER x (lextypes=bad)', '42883'),
    ('CREATE TEXT SEARCH PARSER x (gettoken=prsd_nexttoken)', '42P17'),
    ('CREATE TEXT SEARCH CONFIGURATION x (parser=pg_catalog."default",copy=english)', '42601'),
    ('CREATE TEXT SEARCH DICTIONARY x (template=mytemplate)', '42704'),
    ('CREATE TEXT SEARCH DICTIONARY x (template=mytemplate,a=1)', '42704'),
    ('CREATE TEXT SEARCH DICTIONARY x (template=simple,accept=true)', '00000'),
    ('CREATE TEXT SEARCH DICTIONARY x (template=simple,accept=true,accept=false)', '22023'),
    ('CREATE TEXT SEARCH DICTIONARY x (template=simple,bogus=1)', '22023'),
    ('CREATE TEXT SEARCH DICTIONARY x (template=absent)', '42704'),
    ('CREATE TEXT SEARCH TEMPLATE public.a (lexize=pg_catalog.dsimple_lexize,init=pg_catalog.dsimple_init)', '00000'),
    ('CREATE TEXT SEARCH TEMPLATE p (init=prsd_end,lexize=dsimple_lexize)', '42P17'),
    ('CREATE TEXT SEARCH TEMPLATE p (lexize=dsimple_init)', '42883'),
    ('CREATE TEXT SEARCH TEMPLATE p (init=absent,lexize=dsimple_lexize)', '42883'),
    ('CREATE TEXT SEARCH TEMPLATE p (lexize=public.dsimple_lexize)', '42883'),
    ('CREATE TEXT SEARCH PARSER s (start=prsd_start,gettoken=prsd_nexttoken,end=prsd_end,lextypes=prsd_lextype,headline=prsd_headline)', '00000'),
    ('CREATE TEXT SEARCH PARSER s (start=prsd_start,gettoken=prsd_nexttoken,end=prsd_end,lextypes=prsd_lextype,headline=absent)', '42883'),
    ('CREATE TEXT SEARCH PARSER s (gettoken=prsd_nexttoken,end=prsd_end,lextypes=prsd_lextype)', '42P17'),
    ('CREATE TEXT SEARCH PARSER s (lextypes=pg_catalog.prsd_lextype,end=prsd_end,start=prsd_start,gettoken=prsd_nexttoken)', '00000'),
    ('CREATE TEXT SEARCH PARSER s (start=prsd_end)', '42883'),
    ('CREATE TEXT SEARCH PARSER s (lextypes=prsd_end)', '42P17'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,accept=false)', '00000'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,accept=off)', '00000'),
    ("CREATE TEXT SEARCH DICTIONARY d (template=simple,accept='false')", '00000'),
    ("CREATE TEXT SEARCH DICTIONARY d (template=simple,accept='1')", '42601'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,accept=yes)', '42601'),
    ('CREATE TEXT SEARCH DICTIONARY d (accept=true,template=pg_catalog.simple)', '00000'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,accept=0)', '00000'),
    ("CREATE TEXT SEARCH DICTIONARY d (template=simple,accept='notboolean')", '42601'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=public.simple)', '42704'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=pg_catalog.missing,extra=1)', '42704'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,other=1,accept=true)', '22023'),
    ("CREATE TEXT SEARCH DICTIONARY d (template=simple,accept=true,accept='false')", '22023'),
    ('CREATE TEXT SEARCH CONFIGURATION cfg (copy=french,parser=pg_catalog."default")', '42601'),
    ('CREATE TEXT SEARCH CONFIGURATION cfg (copy=no_such,parser=pg_catalog."default")', '42704'),
    ('CREATE TEXT SEARCH CONFIGURATION cfg (parser=missing,copy=english)', '42704'),
    ('CREATE TEXT SEARCH CONFIGURATION cfg (copy=english,parser=public."default")', '42704'),
    ('CREATE TEXT SEARCH TEMPLATE s (lexize=dsimple_lexize, init=dsimple_init, init=dsimple_init)', '00000'),
    ('CREATE TEXT SEARCH TEMPLATE s (lexize=dsimple_lexize,init=prsd_lextype)', '00000'),
    ('CREATE TEXT SEARCH PARSER s (start=prsd_start,end=prsd_end,gettoken=prsd_nexttoken,lextypes=dsimple_init)', '00000'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,accept=00)', '00000'),
    ('CREATE TEXT SEARCH DICTIONARY d (template=simple,accept=01)', '00000'),
    ("CREATE TEXT SEARCH DICTIONARY d (template=simple,accept='TRUE')", '00000'),
    ("CREATE TEXT SEARCH DICTIONARY d (template=simple,accept='Off')", '00000'),
]
# Stock English stopwords, lower and a fresh pg_temp lookup are now
# replayed with PostgreSQL in check_initial_catalog_inputs_cli.py.
ADDITIONAL = [
    'CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=french)',
    'CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=unverified_file,accept=false)',
    'CREATE TEXT SEARCH TEMPLATE s (lexize=upper)',
    'CREATE TEXT SEARCH PARSER s (headline=upper)',
    'CREATE TEXT SEARCH DICTIONARY d (template=ispell,dictfile=unreviewed)',
    'CREATE TEXT SEARCH DICTIONARY d (template=simple,stopwords=italian)',
    'CREATE TEXT SEARCH TEMPLATE s (lexize=information_schema.unverified)',
]
REVIEWED = "d441866561ef90ab38aa9aa40fb4acf234e0dbba14996c8870b02c630eee8cbe"
OBSERVATIONS = "3f7b5323fc632ae6bed8914f28a7ab2b3ea1d9736bb30348d21cdd407c686924"


def reviewed(binary):
    pairs = [(q, typed(binary, q)[1], code) for q, code in CASES]
    require(len(pairs) == len(set(pairs)) == 47 and digest(encoded(pairs)) == REVIEWED,
            "changed text search commands or rendering")
    return pairs


def initial(conn):
    check_initial(conn)
    require(conn.execute("""
        SELECT current_schemas(true)='{pg_catalog,public}'::name[]
          AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
          AND EXISTS(SELECT FROM pg_ts_template WHERE oid=3727 AND tmplname='simple'
                     AND tmplinit=3725 AND tmpllexize=3726)
        """).fetchone() == (True,), "unexpected simple template or lookup path")
    methods = conn.execute("""
        SELECT oid, proname, proargtypes::text, prorettype, prokind FROM pg_proc
        WHERE pronamespace='pg_catalog'::regnamespace AND proname IN
          ('prsd_start','prsd_nexttoken','prsd_end','prsd_headline','prsd_lextype','dsimple_init','dsimple_lexize')
        ORDER BY oid
        """).fetchall()
    require(methods == [
        (3717, "prsd_start", "2281 23", 2281, "f"), (3718, "prsd_nexttoken", "2281 2281 2281", 2281, "f"),
        (3719, "prsd_end", "2281", 2278, "f"), (3720, "prsd_headline", "2281 2281 3615", 2281, "f"),
        (3721, "prsd_lextype", "2281", 2281, "f"), (3725, "dsimple_init", "2281", 2281, "f"),
        (3726, "dsimple_lexize", "2281 2281 2281 2281", 2281, "f"),
    ], "changed stock text search function signatures")


def observe(conn, text):
    import psycopg
    with conn.transaction(force_rollback=True):
        conn.execute("SET LOCAL statement_timeout='3s'")
        try:
            conn.execute(text, prepare=False)
        except psycopg.Error as exc:
            return exc.sqlstate, exc.diag.message_primary
        templates = conn.execute("""
            SELECT tmplname,tmplinit::regproc::text,tmpllexize::regproc::text
            FROM pg_ts_template WHERE tmplnamespace='public'::regnamespace
            """).fetchall()
        parsers = conn.execute("""
            SELECT prsname,prsstart::regproc::text,prstoken::regproc::text,prsend::regproc::text,
                   prsheadline::regproc::text,prslextype::regproc::text
            FROM pg_ts_parser WHERE prsnamespace='public'::regnamespace
            """).fetchall()
        dictionaries = conn.execute("""
            SELECT dictname,pg_get_userbyid(dictowner),dicttemplate::integer,dictinitoption
            FROM pg_ts_dict WHERE dictnamespace='public'::regnamespace
            """).fetchall()
        return "00000", templates + parsers + dictionaries


def native(conn, pairs):
    initial(conn)
    records = []
    for sql, rendered, expected in pairs:
        a, b = [observe(conn, form) for form in (sql, rendered)]
        require(a == b and a[0] == expected, (sql, a, b, expected))
        records.append(a)
    initial(conn)
    require(digest(encoded(records)) == OBSERVATIONS, "changed text search metadata or first error")
    return records


def row_for(native):
    row, = native
    name = row[0]
    expected = {"name": name, "skipped": False}
    if len(row) == 3:
        _, init, lexize = row
        expected.update(kind="template", detail=lexize, methods=[["init", init], ["lexize", lexize]])
    elif len(row) == 6:
        methods = [[key, handler] for key, handler in
                   zip(("start", "gettoken", "end", "headline", "lextypes"), row[1:], strict=True)
                   if handler != "-"]
        expected.update(kind="parser")
        if row[1:] == ("prsd_start", "prsd_nexttoken", "prsd_end", "-", "prsd_lextype"):
            expected["detail"] = "default"
        else:
            expected.update(detail="methods", methods=methods)
    else:
        _, owner, template, option = row
        match = re.fullmatch("accept = (?:'([a-zA-Z]+)'|([01]))", option)
        require(owner == "sqlean_test" and template == 3727 and match, row)
        expected.update(kind="dictionary", detail="simple", initOptions=[["accept", match[1] or match[2]]])
    return expected


def compare(result, code, native_row, checked=False):
    status = ("checked" if checked else "valid") if code == "00000" else ("rejected" if checked else "invalid")
    require(result["status"] == status and result["profile"] == PROFILE, (code, result))
    if code == "00000":
        require(result["outputInitialObject"] == row_for(native_row) and
                result["evidence"] == ("checker-acceptance" if checked else "declarative-derivation"),
                (result, native_row))
    else:
        require(result["diagnostic"]["code"] == "postgresql." + code and "outputInitialObject" not in result,
                (code, result))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = reviewed(args.binary)
    with connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as conn:
        records = native(conn, pairs)
    with TemporaryDirectory() as tmp:
        schema = Path(tmp) / "empty.json"
        schema.write_text('{"tables":[]}')
        from check_initial_objects_cli import record_binding, check_bindings
        bindings = {}
        for (sql, rendered, expected), (_, row) in zip(pairs, records, strict=True):
            for form in (sql, rendered):
                result, again = typed(args.binary, form)
                require(again == rendered, ("text search rendering", sql))
                compare(result, expected, row)
                for tier in ("contract", "checked"):
                    compare(assurance(args.binary, form, tier), expected, row, tier == "checked")
                compact = typed(args.binary, form, schema)[0]
                if "searchBinding" in compact:
                    record_binding(bindings, sql, compact, expected)
                else:
                    require(compact["externalConditions"] and compact["priorDiagnostic"]["code"] ==
                            "create_text_search.catalog" and compact["staticContract"]["kind"] ==
                            "search-definition-prerequisites", (form, compact))
                    compare(compact, expected, row)
                    require(assurance(args.binary, form, "contract", schema) == compact, form)
                    compare(assurance(args.binary, form, "checked", schema), expected, row, True)
        check_bindings(bindings, 33, "615423e5409275e86485a405e21c345cae92bafd7b9a554443cb1351bd7b5c43")
        # Recheck these formerly deferred probes against their paired
        # PG16.15 outcomes in the type-input and domain replays.
        from check_initial_type_inputs_cli import EXPECTED, check_control
        for sql in ADDITIONAL:
            check_control(args.binary, sql, EXPECTED[sql])
    require([digest(p.read_bytes()) for p in inputs] == hashes, "binary changed during replay")
    counts = dict(Counter(code for code, _ in records))
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "counts": counts, "pairs": pairs, "observations": records,
                  "reviewedSha256": REVIEWED, "nativeSha256": OBSERVATIONS}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(records)} paired initial text search transitions against PostgreSQL 16.15 {counts}")


if __name__ == "__main__":
    main()
