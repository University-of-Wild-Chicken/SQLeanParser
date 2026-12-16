#!/usr/bin/env python3
"""Check SQL/JSON path literals and call sites against PG16.15 PREPARE, without execution."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

from check_assurance_cli import EXE
from check_extended_types_cli import prepare_inputs
from check_postgresql_cli import connection, run, sql_literal
from check_postgresql_raw_actions_cli import contract
from check_prepared_materialization_cli import canon
from extract_statement_corpus import DIRECTORY, statement_spans


def source_paths():
    """On this exact fixture SELECTs use the second literal for the path.
    The WITH statement's first two literals build the data for its five paths.
    """
    data = (DIRECTORY / "sources/postgres/src/test/regress/sql/jsonb_jsonpath.sql").read_bytes()
    assert sha256(data).hexdigest() == "0a6748067f170eeb81d94e49fc36bbbfaa7c1f48c9c75cf3967cbcd759895bd3"
    source = data.decode()
    paths = []
    for start, stop in statement_spans(source):
        sql = source[start:stop]
        if sql.lower().startswith("set "):
            continue
        values = re.findall("'((?:[^']|'')*)'", sql)
        paths.extend(values[2:] if sql.lower().startswith("with ") else [values[1]])
    assert len(paths) == 439 and len(set(paths)) == 242
    return sorted({text.replace("''", "'") for text in paths})


def inputs():
    for path in (
        "$", "$.a", 'strict $."a b".*', r'$."a\"b"', r'$."path\\name"',
        '$."é"', "$.strict.lax.true.false.null.to.exists.last.flag.IS.with",
        '$"a b"', "lax $[*].x", "$.**", "$.**{2147483647}", "$.**{0 to last}.a",
        "$.**{last}", "$.a[0,1 to last - 1, last]", "$[0 to 2][last][*]",
        "$[last - 2 * 3 + 4 % 2]", "-(1.25 + 3) / +2", "$.x == null",
        "exists($.a)", "!exists($.a)", "!($.x == true)", "($.x == false) is unknown",
        "($ == 1).type()", "$[*]?(@.a != 0 && (@.b == false || exists(@.c)))",
        "$[*]?(!(@ > 0) && @ <> $v)", "$[*]?(@.x starts with $prefix)",
        "$[*]?((@.a != 2) is unknown && !exists(@.b))", "$[last to 1]?(@ > @.a[0])",
        'strict $.x starts with "foo"', '$ like_regex "^a.*$" flag "ims"',
        '$ like_regex "[(" flag "q"', '$.datetime("YYYY-MM-DD")',
        "$.type().size().double().abs().floor().ceiling().keyvalue().datetime()",
        '"' + "q" * 2046 + '"', "$" + ".x" * 127,
    ):
        yield path, "00000", True
    for path in (
        "strict", "@", "last", "$.x?", "$[0,]", "$[]", "$[* to 1]",
        "$.**{}", "$.**{-1}", "$.**{0 to 1.2}", "$.**{0to2}", "$.**{last to}",
        "$.**{1,2}", "$.***", "$.0", "$.size(1)", "$.keyvalue($)", "$.bad()",
        "$.datetime(1)", '$.datetime("a","b")', '$."type"()', '$."open',
        "$.a == TRUE", "$.a == NULL", "$.x == last", "$.x == @", "$?(@)",
        "$?(!(@ == 1) is unknown)", "$?(@ == 1).a[@]", "$[last]?(@ == last)",
        "!!exists($)", "!$ == 1", "!($)", "exists($ == 1)", "exists($) is unknown",
        "$ == 1 is unknown", "($ == 1) is true", "$ == 1 == 2", "$ == 1 && $",
        "$ starts with $.prefix", "$ starts with 2", "$ like_regex $pattern",
        "$ + 1e", "$ + 1.0x", "$.**{1e2}", "01", "1.type()", "$/*open",
    ):
        yield path, "42601", False
    for path, state in (
        ("", "22P02"), ('$.**{2147483648}', "22003"), ('$.**{0 to 2147483648}', "22003"),
        ('1e999999', "22003"), (r'$."\u0000"', "22P05"),
        ('$ like_regex "["', "2201B"), ('$ like_regex "a" flag "x"', "0A000"),
        ('$ like_regex "a" flag "z"', "42601"),
    ):
        yield path, state, False
    for path in ("1e2", "$ /* comment */ .a", r'$."\u0041"', '$ like_regex "[ab]+"',
                 "9" * 65, "(" * 49 + "$" + ")" * 49,
                 '"' + "q" * 2047 + '"', "$" + ".x" * 128):
        yield path, "00000", False


def call_sites(path):
    yield f"SELECT '{{}}'::jsonb @? {path}"
    yield f"SELECT '{{}}'::jsonb @@ {path}"
    for suffix in ("", "_tz"):
        query = "jsonb_path_query" + suffix
        yield f"SELECT {query}('{{}}', {path}) AS item"
        yield f"SELECT * FROM {query}('{{}}', {path})"
        yield f"SELECT {query}(path => {path}, target => '{{}}', silent => false)"
        yield f"SELECT * FROM {query}('{{}}', {path}, vars => '{{}}', silent => true)"
        for name in ("query_first", "query_array", "match", "exists"):
            fn = f"jsonb_path_{name}{suffix}"
            yield f"SELECT {fn}('{{}}', {path})"
            yield f"SELECT {fn}(path => {path}, target => '{{}}', silent => false)"
            yield f"SELECT {fn}('{{}}', {path}, '{{}}'::jsonb, true)"


def cases():
    paths = source_paths()
    for index in range(0, len(paths), 8):
        terms = [sql_literal(p) + "::jsonpath" for p in paths[index:index + 8]]
        yield "SELECT " + ", ".join(terms), "00000", True
    for path, state, covered in inputs():
        for typename in ("jsonpath", "pg_catalog.jsonpath"):
            yield f"SELECT {sql_literal(path)}::{typename}", state, covered
    for path, state in (("$.a[*]?(@ > $x)", "00000"), ("$.a[*]?(@)", "42601")):
        for sql in call_sites(sql_literal(path)):
            yield sql, state, state == "00000"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    original = list(cases())
    canonical = [(canon(args.binary, sql), state, covered) for sql, state, covered in original]
    checks = original + canonical
    with connection(args) as pg:
        version = run([*pg, "-XqAt", "-c", "SHOW server_version_num"]).stdout.strip()
        assert version == "160015", version
        prepare_inputs(pg, [(sql, state) for sql, state, _ in checks])
    for sql, state, covered in checks:
        report = contract(args.binary, sql)
        if covered:
            assert state == "00000" and report["status"] == "valid", (sql, state, report)
        else:
            assert report["status"] == "unsupported", (sql, state, report)
            codes = {"literal_input", "jsonpath_input"}
            if " @? " in sql or " @@ " in sql:
                codes.add("pg_scalar_operands")
            assert report["code"] in codes, (sql, state, report)
    print(f"PASS: 242 vendored path literals, {len(original)} source and {len(canonical)} canonical "
          f"checks, {dict(Counter(state for _, state, _ in checks))}")


if __name__ == "__main__":
    main()
