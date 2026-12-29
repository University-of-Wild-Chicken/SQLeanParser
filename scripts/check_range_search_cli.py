#!/usr/bin/env python3
"""Check SELECT range, full-text and concatenation contracts against PostgreSQL 16.15.

Each source query and its public --postgres rendering are analyzed as view
definitions. This checks the native result descriptor or analysis SQLSTATE
without evaluating the expressions (for example, a disjoint range union).
"""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, PROFILES, invoke
from check_create_schema_cli import canonical, native
from check_postgresql_cli import connection
from check_postgresql_raw_actions_cli import digest


@dataclass(frozen=True)
class Probe:
    expr: str
    status: str = "valid"
    diagnostic: str | None = None
    sqlstate: str | None = None


def ranges():
    for prefix, bounds, elem in [
        ("int4", "1,5", "3"),
        ("int8", "1,5", "3::bigint"),
        ("num", "1,5", "3::numeric"),
        ("date", "'2020-01-01','2021-01-01'", "'2020-06-01'::date"),
        ("ts", "NULL,NULL", "NULL::timestamp"),
        ("tstz", "NULL,NULL", "NULL::timestamptz"),
    ]:
        r, m = prefix + "range", prefix + "multirange"
        x = f"{r}({bounds})"
        y = f"{m}({x})"
        for expr in (x, y, f"{m}()", f"multirange({x})", f"range_merge({y})",
                     f"range_merge({x},{x})",
                     f"lower({x})", f"upper({y})", f"isempty({y})",
                     f"{x} @> {elem}", f"{elem} <@ {y}", f"{y} @> {x}",
                     f"{x} <@ {y}", f"{x} && {y}", f"{y} && {x}"):
            yield Probe(expr)
        for ns in ("", "pg_catalog."):
            yield Probe(f"'empty'::{ns}{r}")
            yield Probe(f"'{{}}'::{ns}{m}")
            yield Probe(f"{x}::{ns}{m}")
            yield Probe(f"('empty'::{ns}{r})::{ns}{m}")
            yield Probe(f"'empty'::{ns}{r} && {x}")
            yield Probe(f"'{{}}'::{ns}{m} + '{{}}'::{ns}{m}")
        yield Probe(f"{y}::{r}", "invalid", "cast_signature", "42846")
        for op in ("<<", ">>", "&<", "&>", "-|-"):
            yield Probe(f"{x} {op} {y}")
        for value, literal in [(x, "'empty'"), (y, "'{}'")]:
            for op in ("+", "-", "*"):
                yield Probe(f"{value} {op} {value}")
            yield Probe(f"{value} = {literal}")
            yield Probe(f"{value} = {value}")
            yield Probe(f"{value} IS DISTINCT FROM {value}")
        if prefix in ("int4", "int8", "num"):
            yield Probe(f"'{{[1,5), [7,9)}}'::{m}")
            yield Probe(f"'{{[1,5),[3,7)}}'::pg_catalog.{m}")
            yield Probe(f"'[5,1)'::{r}", "invalid", "postgresql.22000", "22000")
            for literal in ("[1,8)", "(-12,+42]", "(,]", "[1,)", "(,5]"):
                yield Probe(f"{x} @> '{literal}'")
                yield Probe(f"'{literal}'::pg_catalog.{r} * {x}")

    x = "int4range(1,5)"
    y = f"int4multirange({x})"
    for value, literal in [(x, "'[1,5)'"), (y, "'{}'")]:
        for op in ("@>", "<@", "&&", "+", "-", "*"):
            for unknown in ("NULL", literal):
                yield Probe(f"{value} {op} {unknown}")
                yield Probe(f"{unknown} {op} {value}")
        for op in ("<>", "<", "<=", ">", ">="):
            yield Probe(f"{value} {op} {value}")
        yield Probe(f"{value} = NULL")
        yield Probe(f"{value} IS DISTINCT FROM NULL")
        for expr in ("{v} IN (SELECT {v})", "{v} = ANY(SELECT {v})",
                     "{v} = ANY(ARRAY[{v}])", "ROW({v},1) = ROW({v},1)",
                     "ROW({v},1) IS DISTINCT FROM ROW({v},1)", "NULLIF({v},{v})",
                     "CASE {v} WHEN {v} THEN 1 END"):
            yield Probe(expr.format(v=value))
    # A string literal here is unknown and must be converted before its
    # comparison. An array or subquery resolves a lone literal to TEXT first.
    for expr in (f"{x} IS DISTINCT FROM {{}}", f"NULLIF({x},{{}})",
                 f"CASE {x} WHEN {{}} THEN 2 END", f"ROW({x},1) = ROW({{}},1)",
                 f"ROW({x},1) IS DISTINCT FROM ROW({{}},1)"):
        yield Probe(expr.format("'[1,5)'"))
        yield Probe(expr.format("'1'"), "invalid", "postgresql.22P02", "22P02")
    yield Probe(f"{x} @> '[-999999999,+999999999)'")
    yield Probe(f"{x} && '(1,5]'::int4range")
    yield Probe(f"{x} = ' EMPTY '")
    for ch in ("\v", "\f"):
        yield Probe(f"{x} @> '{ch}[1,5){ch}'")
    for expr, code in [
        (f"{x} @> int8range(1,5)", "json_containment_signature"),
        (f"{x} @> 1::bigint", "json_containment_signature"),
        (f"{x} <@ 1", "json_containment_signature"),
        (f"{x} && int8range(1,5)", "array_overlap_signature"),
        (f"{y} && 1", "array_overlap_signature"),
        (f"{x} + int8range(1,5)", "operator_signature"),
        (f"{x} * {y}", "operator_signature"),
        (f"{x} || {x}", "concatenation_signature"),
        (f"{x} = ANY(ARRAY['[1,5)'])", "quantified_comparison_signature"),
        (f"{x} IN (SELECT '[1,5)')", "in_subquery_signature"),
    ]:
        yield Probe(expr, "invalid", code, "42883")
    yield Probe("int4range('abc',3)", "invalid", "postgresql.22P02", "22P02")
    yield Probe("int4range('2147483648',3)", "invalid", "postgresql.22003", "22003")
    yield Probe(f"{x} @> '1'", "invalid", "postgresql.22P02", "22P02")
    for ns in ("", "pg_catalog."):
        yield Probe(f"'junk'::{ns}int4range", "invalid", "postgresql.22P02", "22P02")
        yield Probe(f"'junk'::{ns}int4range && {x}", "invalid", "postgresql.22P02", "22P02")
    yield Probe(f"{x}::int8multirange", "invalid", "cast_signature", "42846")
    yield Probe(f"{x} @> '[5,1)'", "invalid", "postgresql.22000", "22000")
    yield Probe("'{[-4,-2), [1,5)}'::nummultirange @> '{[1,5)}'")
    yield Probe("'{[1,5)}' <@ '{[1,5), [8,9)}'::nummultirange")
    yield Probe("'{(10,20),(30,40),(50,60)}'::nummultirange && '(42,92)'::numrange")
    yield Probe("'{ [1,2) , empty , [7,8) }'::int4multirange")
    yield Probe("'{,}'::int4multirange", "invalid", "postgresql.22P02", "22P02")
    yield Probe(f"{x} @> '[-2147483648,2147483647]'", "invalid", "postgresql.22003", "22003")


def search_and_concat():
    v = "to_tsvector('english','foo bar')"
    q = "plainto_tsquery('english','foo bar')"
    for expr in (
        "'foo & bar'::tsquery", "'foo bar'::pg_catalog.tsvector",
        f"length({v})", f"{v} || strip({v})", f"{v} || NULL", f"NULL || {v}",
        f"{v} || 'foo'", f"{v} || NULL::tsvector", f"{q} || 'foo'::pg_catalog.tsquery",
        f"{q} = 'foo'",
        f"{q} || {q}", f"{q} && {q}", f"{q} && 'asd | fg'", f"'asd & fg' || {q}",
        f"{q} @> {q}", f"{q} <@ {q}", f"{q} && NULL", f"NULL || {q}",
        f"numnode({q})", f"querytree({q})", f"ts_headline('english','foo',{q})",
        "ts_headline('english','foo'::text,'bar')", "ts_headline('english','foo','bar'::tsquery)",
        "ts_headline('foo','bar')", "ts_headline('english','foo','bar','baz')",
        "ts_lexize('english_stem','foo')", "tsvector_to_array(array_to_tsvector(ARRAY['foo']))",
        f"ts_rank_cd({v} || strip({v}),to_tsquery('foo'))",
        f"{q} || 'bar'::text", f"'bar'::text || {v}", "int4range(1,5) || NULL",
        "1 || 'a'::text", "'a'::text || 1", "'a' || 'b'", "'a'::bytea || 'b'::bytea",
        "'{}'::jsonb || '[]'::jsonb", "1 || ARRAY[2]", "ARRAY[1] || 2",
        "ARRAY[1] || ARRAY[2]", "ARRAY[1,2] @> ARRAY[2]", "ARRAY[1] && ARRAY[2]",
        "'{}'::jsonb @> '{}'::jsonb",
    ):
        yield Probe(expr)
    for name in ("ts_rank", "ts_rank_cd"):
        for weights in ("", "ARRAY[1,2,3,4]::real[],"):
            for norm in ("", ",1"):
                yield Probe(f"{name}({weights}{v},{q}{norm})")
    for expr in (f"{v} || {q}", f"{q} || {v}", "1 || 2"):
        yield Probe(expr, "invalid", "concatenation_signature", "42883")
    yield Probe(f"{v} && {q}", "invalid", "array_overlap_signature", "42883")
    yield Probe(f"{q} || 'bad &'", "invalid", "postgresql.42601", "42601")
    for expr in ("ts_lexize('no_dict','word')", "pg_catalog.ts_lexize('NO_DICT','word')",
                 "to_tsquery('no_cfg','word')", "to_tsvector('no_cfg','word')"):
        yield Probe(expr, "invalid", "postgresql.42704", "42704")
    yield Probe("ts_lexize('public.no_dict','word')", "invalid", "postgresql.42704", "42704")
    yield Probe("ts_lexize('\"no_dict\"','word')", "invalid", "postgresql.42704", "42704")
    for expr in ("ts_headline('english','foo','bar')", "ts_headline(NULL,NULL,NULL)",
                 "pg_catalog.ts_headline('english','foo','bar')"):
        yield Probe(expr, "invalid", "postgresql.42725", "42725")


def check(pg, probe, sql):
    shape = native(pg, f"""BEGIN;
        CREATE TEMP VIEW checked_result AS {sql.rstrip(';')};
        SELECT attname, format_type(atttypid, atttypmod)
        FROM pg_attribute WHERE attrelid = 'pg_temp.checked_result'::regclass AND attnum > 0;
        ROLLBACK;""", probe.sqlstate)
    proc = invoke(["--assurance", "contract"], stdin=sql)
    report = json.loads(proc.stdout)
    actual = (report["status"], report.get("diagnostic", {}).get("code"), proc.returncode)
    expected = (probe.status, probe.diagnostic, EXIT_CODES[probe.status])
    if actual != expected:
        raise AssertionError((sql, actual, expected))
    if probe.status == "valid":
        name, pg_type = shape.split("|")
        ty = {"boolean": "bool", "integer": "int32",
              "timestamp without time zone": "timestamp"}.get(pg_type, pg_type)
        cols = [(c["name"], c["type"]) for c in report["outputColumns"]]
        if (report["profile"] != PROFILES["contract"] or report["typePrecision"] != "exact"
                or cols != [(name, ty)]):
            raise AssertionError((sql, shape, report))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, help="PostgreSQL 16.15 binary directory")
    args = parser.parse_args()
    before = digest(EXE)
    counts = Counter()
    with connection(args) as pg:
        if native(pg, "SHOW server_version_num") != "160015":
            raise AssertionError("Expected PostgreSQL 16.15")
        # A user-supplied schema leaves the dictionary namespace open.
        with TemporaryDirectory() as directory:
            schema = Path(directory) / "catalog.json"
            schema.write_text('{"tables":[]}')
            sql = "SELECT ts_lexize('custom_dict','Word')"
            actual = native(pg, "BEGIN; CREATE TEXT SEARCH DICTIONARY custom_dict (TEMPLATE = simple); "
                            + sql + "; ROLLBACK")
            def contract():
                proc = invoke(["--assurance", "contract", "--schema", str(schema)], stdin=sql)
                report = json.loads(proc.stdout)
                if proc.returncode != EXIT_CODES[report["status"]] or proc.stderr:
                    raise AssertionError(proc)
                return report

            report = contract()
            obligation = report["staticContract"]
            columns = [dict(name="ts_lexize", type="text[]", nullable=True)]
            if (actual != "{word}" or report["status"] != "valid" or
                    obligation["resolution"] != "conditional" or not obligation["conditions"] or
                    obligation["requiredCatalog"] != "textSearchState" or
                    obligation["searchInputs"] != [dict(kind="dictionary", name="custom_dict")] or
                    report["outputColumns"] != columns):
                raise AssertionError((actual, report))
            # Replay the proposed catalog, then remove the dictionary. The
            # rollback above has also removed it from the native catalog.
            state = obligation["binding"]
            schema.write_text(json.dumps(dict(tables=[], textSearchState=state)))
            bound = contract()
            if bound["status"] != "valid" or bound["outputColumns"] != columns:
                raise AssertionError(bound)
            native(pg, sql, "42704")
            schema.write_text(json.dumps(dict(tables=[], textSearchState=dict(state, dictionaries=[]))))
            absent = contract()
            if absent["status"] != "invalid" or absent["diagnostic"]["code"] != "select.missing_search_input":
                raise AssertionError(absent)
        for probe in (*ranges(), *search_and_concat()):
            source = f"SELECT {probe.expr} AS v"
            for sql in (source, canonical(source)):
                check(pg, probe, sql)
            counts[probe.status] += 1
    if digest(EXE) != before:
        raise AssertionError("sqlean changed during the run")
    print(json.dumps({"binarySha256": before, "probes": counts,
                      "formsChecked": 2 * counts.total()}, sort_keys=True))


if __name__ == "__main__":
    main()
