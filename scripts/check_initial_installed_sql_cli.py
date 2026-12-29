#!/usr/bin/env python3
"""Compare SQL-standard inline definitions and stored bodies, without invoking any user function."""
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
LINES = {"system_functions.sql": {100, 253, 259, 265, 285, 291, 303, 314, 322, 331, 372},
         "information_schema.sql": {54, 63, 70, 79, 94, 109, 129, 140, 155, 170}}
PAIRS = "1e7f786473443b177af27b2b3651c3c37ad116a7a374040b386cfbd50a5c038d"
NATIVE = "f82944d5d7ed178ab2f1a8d95bc5ba1b90e9f140781310a17c6517d54b717a25"
CONTROLS = [
    ("wal_delta(pg_lsn,pg_lsn) RETURNS numeric LANGUAGE SQL IMMUTABLE STRICT COST 2 RETURN $1-$2", "00000"),
    ("project_oid(pg_attribute,pg_type) RETURNS oid LANGUAGE SQL "
     "RETURN CASE WHEN $2.typtype='d' THEN $2.typbasetype ELSE $1.atttypid END", "00000"),
    ("tokens(regconfig,text,OUT k int,OUT t text) RETURNS SETOF record LANGUAGE SQL BEGIN ATOMIC "
     "SELECT * FROM ts_parse((SELECT cfgparser FROM pg_ts_config WHERE oid=$1),$2) AS x; END", "00000"),
    ("read_note(target oid) RETURNS text LANGUAGE SQL BEGIN ATOMIC "
     "SELECT description FROM pg_description WHERE objoid=target; END", "00000"),
    ("bad_inet(inet,inet) RETURNS inet LANGUAGE SQL RETURN $1+$2", "42883"),
    ("bad_field(pg_type) RETURNS oid LANGUAGE SQL RETURN $1.no_field", "42703"),
    ("bad_arity(oid) RETURNS text LANGUAGE SQL BEGIN ATOMIC "
     "SELECT description FROM pg_description WHERE objoid=$2; END", "42P02"),
    ("bad_extent(regconfig,text,OUT a text,OUT b int) RETURNS SETOF record LANGUAGE SQL BEGIN ATOMIC "
     "SELECT * FROM ts_debug($1,$2); END", "42P13"),
    ("bad_xml(text,xml) RETURNS xml[] LANGUAGE SQL RETURN xpath($1,$2,'not_an_array'::text[])", "22P02"),
]


def pairs(binary, bins, path):
    inputs = [(r["source"], r["line"], r["sql"], "00000") for r in sources(bins)
              if r["line"] in LINES.get(r["source"], ())]
    require(len(inputs) == 21, inputs)
    inputs += [("control", n, "CREATE FUNCTION public." + body + ";", code)
               for n, (body, code) in enumerate(CONTROLS, 1)]
    first = typed(binary, path, [sql for _, _, sql, _ in inputs], None)
    texts = [(f, n, q, x["canonical"], code) for (f, n, q, code), x in zip(inputs, first, strict=True)]
    require(fingerprint(texts) == PAIRS, ("unreviewed SQL pair", fingerprint(texts)))
    return texts, first


def observations(db, schema, name):
    where = " WHERE n.nspname=%s AND p.proname=%s ORDER BY p.oid"
    fields = (schema, name)
    rows = db.execute(PROC_ROW + where, fields).fetchall()
    bodies = db.execute("SELECT pg_get_function_sqlbody(p.oid) FROM pg_proc p "
                        "JOIN pg_namespace n ON n.oid=p.pronamespace" + where, fields).fetchall()
    return [(p, body) for (p,), (body,) in zip(rows, bodies, strict=True)]


def observe(db, name, sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
            (row, body), = observations(db, "public", name)
            require(body and row["source"] == "" and row["language"] == 14, (name, row))
            return "00000", row, body
    except psycopg.Error as error:
        return error.sqlstate, None, None


def native(db, texts, docs):
    require(db.execute("""
        SELECT current_schemas(true)='{pg_catalog,public}'::name[] AND current_schema()='public'
            AND current_setting('check_function_bodies')='on' AND current_user='sqlean_test'
            AND (SELECT lanvalidator::oid=2248 FROM pg_language WHERE lanname='sql')
            AND NOT EXISTS(SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)
    """).fetchone() == (True,), "unexpected validator or creation context")
    records = []
    for (file, number, sql, canonical, expected), doc in zip(texts, docs, strict=True):
        name = doc["ast"]["routine"]["definition"]["name"]
        code, row, body = observe(db, name, sql)
        rendered_code, rendered, rendered_body = observe(db, name, canonical)
        require(code == expected == rendered_code and row == rendered, (name, expected, code, rendered_code))
        # ts_debug's comma-separated ranges render as an explicit CROSS JOIN.
        # Preserve both native deparses and do not claim text equality for that pair.
        different = file == "system_functions.sql" and number == 331
        require((body != rendered_body) == different, (file, number, body, rendered_body))
        if different:
            require(" CROSS JOIN " not in body and " CROSS JOIN " in rendered_body, name)
        if file != "control":
            schema = "pg_catalog" if file == "system_functions.sql" else "information_schema"
            matches = [(dict(p, schema="public"), b) for p, b in observations(db, schema, name)
                       if p["args"] == row["args"]]
            require(matches == [(row, body)], (name, matches, row, body))
        records.append(dict(source=file, line=number if file != "control" else None,
                            control=number if file == "control" else None, name=name, sqlstate=code, row=row,
                            sqlSha256=sha(sql), canonicalSha256=sha(canonical),
                            deparsedBodySha256=sha(body) if body else None,
                            canonicalDeparsedBodySha256=sha(rendered_body) if rendered_body else None))
    require(not db.execute("SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace").fetchall(),
            "surviving public function")
    require(fingerprint(records) == NATIVE, ("native inline rows changed", fingerprint(records)))
    return records


def boundaries(binary, path):
    normal = "CREATE FUNCTION public." + CONTROLS[1][0] + ";"
    for query in [normal.replace("public.", "pg_catalog."), normal.replace("pg_type", "nonstock_type"),
                  normal.replace("oid LANGUAGE", "text LANGUAGE"), normal.replace("public.", "another_schema.")]:
        item, = typed(binary, path, [query], EMPTY)
        require("initialSql" not in item["static"], (query, item))
    for context in [dict(tables=[], languageRoutineState={}),
                    dict(tables=[dict(name="another", schema="public", columns=[])]),
                    dict(tables=[], parameterTypes=[])]:
        item, = typed(binary, path, [normal], context)
        require("initialSql" not in item["static"], (context, item))
        for tier in ("contract", "checked"):
            require("initialSql" not in assurance(binary, normal, tier, path), context)


def compare(result, doc, tier, compact, record):
    ok = record["sqlstate"] == "00000"
    if tier == "contract":
        require(result == doc["static"], (record["name"], result, doc["static"]))
    require(result["status"] == (("valid" if ok else "invalid") if tier == "contract"
                                 else ("checked" if ok else "rejected")), (record["name"], result))
    require(result["externalConditions"] and result["stage"] == ("sql-creation" if ok and compact else "sql-body")
            and ("initialSql" in result) == compact, (record["name"], result))
    if ok:
        require(result["evidence"] == ("declarative-derivation" if tier == "contract" else "checker-acceptance")
                and result["outputColumns"] == [], result)
    else:
        require(result["evidence"] == "none" and result["diagnostic"]["code"] == "postgresql." + record["sqlstate"]
                and "outputRoutine" not in result, result)
    if not compact:
        require("outputRoutine" not in result, result)
        return
    facts = result["initialSql"]
    form = "atomic" if "atomic" in doc["ast"]["routine"]["definition"]["body"] else "return"
    require(facts["body"] == form and facts["validator"] == 2248
            and facts["priorDiagnostic"]["code"] in ("routine_signature", "operator_signature"), facts)
    if record["source"] != "control":
        require(facts["analysis"] == ("catalog" if record["source"] == "system_functions.sql" else "information"),
                facts)
    if ok:
        row = record["row"]
        require(result["catalogUnchanged"] is False and result["outputRoutine"] == row
                and facts["inputs"] == row["args"] and facts["result"] == row["result"]
                and facts["setResult"] == row["setResult"], (record, result))


def replay(binary, bins, path):
    texts, first = pairs(binary, bins, path)
    originals, rendered = [t[2] for t in texts], [t[3] for t in texts]
    second = typed(binary, path, rendered, None)
    compact = typed(binary, path, originals, EMPTY)
    roundtrip = typed(binary, path, rendered, EMPTY)
    with local_cluster(bins) as db:
        records = native(db, texts, first)
    for text, r, a, b, x, y in zip(texts, records, first, second, compact, roundtrip, strict=True):
        require(a["ast"] == b["ast"] == x["ast"] == y["ast"]
                and b["canonical"] == x["canonical"] == y["canonical"] == text[3], r)
        for query, default, explicit in [(text[2], a, x), (text[3], b, y)]:
            for schema, item in [(None, default), (path, explicit)]:
                for tier in ("contract", "checked"):
                    compare(assurance(binary, query, tier, schema), item, tier, schema is not None, r)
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
        records = replay(args.binary, args.local_bin, Path(tmp) / "schema.json")
    require(hashes == [sha256(p.read_bytes()).hexdigest() for p in files], "inputs changed")
    if args.report_json:
        require(args.report_json.resolve() not in [p.resolve() for p in files], "report overwrites input")
        result = dict(serverVersion=160015, binarySha256=hashes[0], postgresSha256=hashes[1],
                      driverSha256=hashes[2], inputs=21, controls=len(CONTROLS), pairsSha256=PAIRS,
                      nativeSha256=NATIVE, counts=dict(Counter(r["sqlstate"] for r in records)), records=records)
        args.report_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("PostgreSQL 16.15 verified 21 inline SQL registrations and 9 controls "
          "in both spellings, catalog profiles and assurance levels. "
          "One deparsed body changes comma syntax to CROSS JOIN.")


if __name__ == "__main__":
    main()
