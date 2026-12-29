#!/usr/bin/env python3
"""Check decoded text-search literals through PostgreSQL 16.15 Parse and Describe."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_initial_extension_opclass_cli import arguments
from literal_input_pairs import replay

PRIOR = "92f36fa02b991f092fbcf2c6f5fb1bf575e1cab3d378ea68ff0c33aa9c900da9"
OIDS = {"tsquery": 3615, "tsvector": 3614}


def lexemes():
    return ["", " ", "\t", "cat", "blue sky", "''", "'two words'", "'a''b'", "'a'next",
            "'unclosed", "'a\\'b'", "last\\", "a\\ b", "\\:", "a:b", ":one", "foo'bar",
            "nœud", "いろ", "π", "🔎", "'中文 café'", "'a&b' | !c", "x\\<a", "x\\&y",
            "x\\\\", "x\\ ", "a:1A", "a:1,2D", "foo:AB*", "a" * 2046, "a" * 2047,
            "é" * 1023, "é" * 1023 + "a", "'a" + "b" * 2045 + "'", "a" * 2047 + "\\"]


def queries():
    yield from lexemes()
    for a in ("x", "'cat dog'", "\\!", "(!x|y)", "!!bird", ""):
        for op in ("&", "|", "<->", "<0>", "<101>", "<16384>", "<16385>", "< 2>", "<-1>",
                   "<+2>", "<>", "<9999999999999999999999>", "!!", " ", "&&", "|||"):
            for b in ("(abc | !z)", "a:*", ""):
                yield a + op + b
    for a in ("dog", "'a b'", "猫", "dog\\:tag"):
        for suffix in (":", ":a", ":AA*", ":abcd*D", ":B*C", ":e", "::", ":1", ":a b", ":*", ":a|z", ":a<->z"):
            yield a + suffix
    for prefix in ("", "a|", "a|b&", "a|b&c<->", "(a|b&c<->", "a|b&c<->("):
        for count in range(28, 34):
            yield prefix + "!" * count + "x" + (")" if "(" in prefix else "")
    yield from ["bad &", "()", "(a", "a)", "!()", "(a|b)&(c<->d)", "a <16385", "a <0000003> b"]


def vectors():
    yield from lexemes()
    for a in ("word", "'two words'", "漢字", "\\:", "'x'next"):
        for pos in ("", "0", "01", "000", "1", "2*", "1A", "3dA", "1dD", "2bD", "1A1",
                    "1,2,3", "1,0", "003,001d", "16383", "16384", "2147483647", "2*a", "3,,7",
                    ",", "1,", "-1", "+1", " 1", "2:3", "1.0"):
            yield a + ":" + pos
            yield a + ":" + pos + " next:1B"
    yield from [":", "'x' :abc", "x:1\ty:2", "dog dog:5", "dog:1A dog:1B", "x:" + "1," * 300 + "3"]


def cases():
    for name, generate in (("tsquery", queries), ("tsvector", vectors)):
        for i, raw in enumerate(dict.fromkeys(generate())):
            literal = "'" + raw.replace("'", "''") + "'"
            prefix = "pg_catalog." if i % 2 else ""
            yield name, OIDS[name], f"SELECT {literal}::{prefix}{name} AS v"
    for raw in ("ok", "bad &", "'a b':*", "a <99999> b"):
        literal = "'" + raw.replace("'", "''") + "'"
        yield "tsquery", OIDS["tsquery"], f"SELECT plainto_tsquery('english','foo bar') || {literal} AS v"


# Indices into the pinned ordered source list. Only these 30 statements
# previously had a descriptor. Every other source deferred literal_input.
SOURCES = "d3a04ff4f9f06127a9a4a24eaa341f385cff77278c7fb096a4dd9ec51f5b7f75"
NATIVE = "7767c309c012052f7fc3fd115d7e3048543e85380a55a69f4e8f9b23a74fd6a2"
BEFORE = "b6a2e7cf403d2992b81e3ca6133fab93ae4368b4a7a4bccf33f8f26cba2d6b49"
DECIDED = {3, 36, 39, 42, 45, 48, 51, 77, 180, 183, 186, 189, 192, 195, 221, 228,
           231, 234, 237, 240, 243, 269, 312, 315, 412, 415, 416, 418, 419, 717}


def earlier(i, query, report):
    if i in DECIDED:
        return report
    message = ("The selected contextual type requires additional input rules" if "plainto_tsquery(" in query
               else "This spelling requires additional PostgreSQL type input rules")
    return dict(assurance="declarative", evidence="none", profile="sqlean-basic-select-v0.37",
                status="unsupported", diagnostic=dict(code="literal_input", message=message))


def run(args, path):
    return replay(args, path, driver=__file__, prior=PRIOR, items=list(cases()),
                  expected=(SOURCES, NATIVE, BEFORE), earlier=earlier,
                  transitions={"unchanged": 30, "unsupported/valid": 275, "unsupported/invalid": 416},
                  group=lambda name, sql: "plainto_tsquery(" in sql)


if __name__ == "__main__":
    opts = arguments()
    with TemporaryDirectory() as folder:
        report = run(opts, Path(folder) / "schema.json")
    if opts.report_json:
        opts.report_json.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(report["pairs"], "text-search queries,", report["assuranceChecks"], "direct checks,",
          report["transitionsPerProfile"])
