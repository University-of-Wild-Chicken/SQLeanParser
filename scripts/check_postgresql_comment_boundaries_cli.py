#!/usr/bin/env python3
"""Keep PostgreSQL line comments consistent across outer SQL and routine parsers."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import assurance
from check_plpgsql_signature_entry_cli import stock
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from plpgsql_composite_context import composite_caller


def program(kind, expression):
    if kind == "query":
        return f"SELECT {expression};"
    if kind == "sql":
        return f"CREATE FUNCTION probe() RETURNS int LANGUAGE sql AS $$SELECT {expression}$$;"
    result = "pair_result" if kind == "row" else "int"
    value = f"ROW({expression}, 'abc'::varchar)" if kind == "row" else expression
    return f"CREATE FUNCTION probe() RETURNS {result} LANGUAGE plpgsql AS $$BEGIN RETURN {value}; END;$$;"


def native(db, kind, source):
    with db.transaction(force_rollback=True):
        if kind == "row":
            db.execute("CREATE TYPE public.pair_result AS (x integer, y varchar)")
        if kind != "query":
            db.execute(source)
            source = "SELECT * FROM public.probe()"
        try:
            return dict(sqlstate="00000", rows=[list(row) for row in db.execute(source).fetchall()])
        except psycopg.Error as exc:
            return dict(sqlstate=exc.sqlstate)


def check_row(binary, source, empty, expected, script):
    require(script["diagnostic"]["code"] == "postgresql.42704", script)
    for tier in ("contract", "checked"):
        body = assurance(binary, source, tier)
        explicit = assurance(binary, source, tier, empty)
        facts = body["compositeReturn"]
        result = {k: facts[k] for k in ("rows", "sqlstate") if k in facts}
        require(composite_caller(body)["status"] == "unsupported"
                and encoded(facts) == encoded(script["bodyAssurance"]["compositeReturn"])
                and encoded(facts) == encoded(explicit["bodyContext"]["facts"])
                and encoded(expected) == encoded(result),
                ("wrong integer field", source, body))


def run(db, binary, empty):
    observations = []
    for boundary in ("\r", "\n", "\r\n", " ", "\t", "\f"):
        ends = boundary in ("\r", "\n", "\r\n")
        # Keep the second LF so the control cases have a complete statement.
        expr = "1 -- note" + boundary + " + 1\n"
        for kind in ("query", "sql", "plpgsql", "row"):
            source = program(kind, expr)
            expected = program(kind, "1 + 1" if ends else "1")
            baseline = typed(binary, expected)
            item = typed(binary, source)
            canonical = item["canonical"]
            value = [2 if ends else 1]
            if kind == "row":
                value.append("abc")
            result = dict(sqlstate="00000", rows=[value])
            for text in (source, canonical):
                parsed = typed(binary, text)
                require(all(encoded(parsed[k]) == encoded(baseline[k]) for k in ("ast", "canonical")),
                        ("lost or invented expression", text, expected, canonical))
                require(encoded(native(db, kind, text)) == encoded(result), ("native result", text, result))
                if kind == "row":
                    check_row(binary, text, empty, result, parsed["static"])
                else:
                    require(parsed["static"]["status"] == "valid", parsed)
            observations.append(dict(boundary=boundary, kind=kind, sql=source, canonical=canonical,
                                     **result))
        literal = "left--" + boundary + "right"
        query = f"SELECT '{literal}'::text;"
        for text in (query, typed(binary, query)["canonical"]):
            require(native(db, "query", text) == dict(sqlstate="00000", rows=[[literal]]),
                    ("literal altered", text, boundary))
    # Form feed is whitespace between tokens, but stays inside a line comment.
    for kind in ("query", "sql", "plpgsql", "row"):
        source = program(kind, "1\f+\f1")
        item = typed(binary, source)
        expected = dict(sqlstate="00000", rows=[[2, "abc"]] if kind == "row" else [[2]])
        for text in (source, item["canonical"]):
            require(native(db, kind, text) == expected, ("form feed", text))
            if kind == "row":
                check_row(binary, text, empty, expected, typed(binary, text)["static"])
        observations.append(dict(boundary="form-feed-whitespace", kind=kind, sql=source,
                                 canonical=item["canonical"], **expected))
    for start, expected in [(2147483646, dict(sqlstate="00000", rows=[[2147483647, "abc"]])),
                            (2147483647, dict(sqlstate="22003"))]:
        source = program("row", f"{start} -- note\r + 1\n")
        item = typed(binary, source)
        for text in (source, item["canonical"]):
            require(native(db, "row", text) == expected, ("sum at int4 boundary", text))
            check_row(binary, text, empty, expected, typed(binary, text)["static"])
        observations.append(dict(kind="limit", sql=source, canonical=item["canonical"], **expected))
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    files = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in files]
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        stock(db)
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        observations = run(db, args.binary, empty)
        stock(db)
    require(hashes == [digest(p.read_bytes()) for p in files], "changed executable")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in files}, "report overwrites executable")
        report = dict(binarySha256=hashes[0], postgresSha256=hashes[1], serverVersion=160015,
                      observations=observations, literalPairs=6)
        args.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print("PostgreSQL comments verified in 24 query and routine pairs, 4 whitespace pairs, "
          "6 literals and 2 int4 boundary pairs")


if __name__ == "__main__":
    main()
