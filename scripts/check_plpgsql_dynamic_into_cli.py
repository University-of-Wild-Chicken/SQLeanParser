#!/usr/bin/env python3
"""Check first-use EXECUTE INTO and ordered exception arms on PostgreSQL 16.15."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import typed
from check_postgresql_cli import sql_literal
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, observe


@dataclass(frozen=True)
class Program:
    result: str
    action: str
    handlers: str
    strict: bool = True
    expression: str = "q"
    operands: str = "n, m"
    reversed: bool = False

    def sql(self):
        using = " USING " + self.operands if self.operands else ""
        into = " INTO " + ("STRICT " if self.strict else "") + "x"
        clauses = using + into if self.reversed else into + using
        return f"""CREATE FUNCTION probe(q text, n integer, m integer) RETURNS {self.result}
LANGUAGE plpgsql AS $code$
DECLARE
    x integer := 41;
    s text;
BEGIN
    EXECUTE {self.expression}{clauses};
    {self.action}
EXCEPTION
    {self.handlers}
END
$code$"""


@dataclass(frozen=True)
class Input:
    text: str | None
    rows: int | None
    phase: str = "complete"
    code: str = "00000"
    n: int | None = 7
    m: int | None = 3

    @property
    def args(self):
        return [self.text, self.n, self.m]

    def call(self):
        return "SELECT public.probe(" + ",".join("NULL" if v is None else sql_literal(v) for v in self.args) + ")"


def queries():
    yield Input("SELECT $1", 1)
    yield Input("SELECT $2", 1, m=None)
    yield Input("SELECT NULL::int", 1)
    yield Input("SELECT -$2", 1)
    yield Input("SELECT $1 + $2", 1, n=None)
    yield Input("SELECT $1 - $2 AS diff", 1)
    yield Input("SELECT $2 * $1", 1, n=-7)
    yield Input("SELECT $1 / $2", 1, n=-7)
    yield Input("SELECT $1 % $2", 1, n=-7)
    yield Input("SELECT $1 / $2", 1, n=None, m=0)
    yield Input("SELECT $1 WHERE $1 > $2", 1)
    yield Input("SELECT $1 WHERE $1 > $2", 0, n=None)
    yield Input("SELECT $1 WHERE $2 IS NULL", 0)
    yield Input("SELECT $1 WHERE $2 IS NOT NULL", 1)
    yield Input("SELECT 2 WHERE FALSE", 0)
    yield Input("SELECT 2 LIMIT 0", 0)
    yield Input("SELECT 2 OFFSET 1", 0)
    yield Input("VALUES (NULL::int),($2),($1)", 3)
    yield Input("VALUES (7),(7)", 2)
    yield Input("VALUES ($1), ($2) ORDER BY 1 DESC", 2)
    yield Input("VALUES ($1), ($2), (-4) ORDER BY 1 LIMIT 1 OFFSET 1", 1)
    yield Input("VALUES ($1), ($2), (NULL::integer) ORDER BY 1 NULLS FIRST LIMIT 1", 1)
    yield Input("VALUES ($1), ($2), (NULL::integer) ORDER BY 1 DESC NULLS LAST LIMIT 2", 2)
    yield Input("VALUES (1),(2) LIMIT 0", 0)
    yield Input("VALUES (1),(2) OFFSET 3", 0)
    yield Input("VALUES (1),(2); SELECT $1 + 1;", 1)
    yield Input("SELECT $1 WHERE false; SELECT $2; VALUES (2),(1) ORDER BY 1", 2)
    yield Input("SELECT $1; SELECT 1 WHERE false", 0)
    yield Input("SELECT $1 / $2", None, "evaluation", "22012", m=0)
    yield Input("SELECT $1 % $2", None, "evaluation", "22012", m=0)
    yield Input("SELECT -$1", None, "evaluation", "22003", n=-(2**31))
    yield Input("SELECT $1 / $2", None, "evaluation", "22003", n=-(2**31), m=-1)
    yield Input("SELECT $1 + $2", None, "evaluation", "22003", n=2**31 - 1)
    yield Input("SELECT $1 * $2", None, "evaluation", "22003", n=2**30)
    yield Input("SELECT $1 - $2", None, "evaluation", "22003", n=-(2**31))
    yield Input("SELECT $3", None, "parameter", "42P02")
    yield Input("SELECT $1 WHERE $3 = 2", None, "parameter", "42P02")
    yield Input("SELECT $3 WHERE false", None, "parameter", "42P02")
    yield Input("VALUES (1),($3)", None, "parameter", "42P02")
    yield Input("SELECT $3; SELECT 2", None, "parameter", "42P02")
    yield Input("SELECT 1/0; SELECT $3", None, "evaluation", "22012")
    yield Input("SELECT $3; SELECT 1/0", None, "parameter", "42P02")
    yield Input("SELECT 1/0; SELECT (", None, "parse", "42601")
    yield Input("SELECT $3; SELECT (", None, "parse", "42601")
    yield Input("/* unfinished", None, "parse", "42601")
    yield Input(" /* comment */ ; ;", None, "parse", "42601")
    yield Input("", None, "parse", "42601")
    yield Input(None, None, "command", "22004")


def programs():
    for strict in [True, False]:
        yield Program("text", "RETURN 'ok';", """WHEN no_data_found OR too_many_rows THEN RETURN 'rows';
        WHEN SQLSTATE '22000' THEN RETURN SQLSTATE;
        WHEN others THEN GET STACKED DIAGNOSTICS s = RETURNED_SQLSTATE; RETURN s;""", strict)
        yield Program("integer", "RETURN x;", """WHEN no_data_found THEN RETURN 0;
        WHEN too_many_rows THEN RETURN -1;
        WHEN division_by_zero THEN RETURN x;
        WHEN others THEN RAISE;""", strict, "$1", "$2, $3", True)
    yield Program("integer", "GET DIAGNOSTICS x = ROW_COUNT; RETURN x;",
                  "WHEN plpgsql_error THEN RETURN x; WHEN syntax_error THEN RETURN -3;", False)
    yield Program("integer", "RETURN x;", """WHEN plpgsql_error THEN RETURN x;
        WHEN no_data_found THEN RETURN 0;
        WHEN numeric_value_out_of_range THEN RAISE EXCEPTION 'outside';""")
    yield Program("boolean", "RETURN FOUND;", "WHEN others THEN RETURN FOUND;", False)
    yield Program("text", "RETURN 'ok';", "WHEN syntax_error THEN NULL; WHEN others THEN RAISE;")


def cases():
    for program in programs():
        for sample in queries():
            if program.action == "RETURN x;" and not program.strict and sample.text == "VALUES (NULL::int),($2),($1)":
                continue  # An unordered first cell can depend on scan order.
            yield program, sample
    for fmt, sample in [
        ("'SELECT ' || q", Input("$1 + $2", 1)),
        ("'SELECT ' || q", Input(None, None, "command", "22004")),
        ("format('SELECT %s',q)", Input("$1 + $2", 1)),
        ("format('SELECT %I',q)", Input(None, None, "format", "22004")),
        ("format('SELECT %s%s',q)", Input("1", None, "format", "22023")),
        ("format('SELECT %0$s',q)", Input("1", None, "format", "22023")),
        ("format('SELECT %*s',q,n)", Input("bad", None, "format", "22P02")),
        ("format('SELECT %*s',q,n)", Input("2147483648", None, "format", "22003")),
        ("format('SELECT %*s',q,n)", Input("5", 1)),
        ("format('SELECT %s',q)", Input("(", None, "parse", "42601")),
    ]:
        for action in ["RETURN SQLSTATE;", "RAISE;"]:
            yield Program("text", "RETURN 'ok';", "WHEN others THEN " + action, True, fmt), sample
    for args, sample in [
        ("", Input("SELECT $1", None, "parameter", "42P02")),
        ("x", Input("SELECT $1 + 1", 1)),
        ("NULL::integer", Input("SELECT $1", 1)),
        ("m, n", Input("SELECT $1 - $2", 1)),
        ("1, -2", Input("SELECT $2", 1)),
    ]:
        yield Program("integer", "RETURN x;", "WHEN others THEN RETURN -1;", True, "$1", args), sample


def native(db, forms, sample):
    a, b = [observe(db, text, sample.call()) for text in forms]
    require(a == b, (forms, sample, a, b))
    return a


def report(program, sample, outcome):
    code, phase = sample.code, sample.phase
    if program.strict and sample.rows is not None and sample.rows != 1:
        phase = "cardinality"
        code = "P0002" if sample.rows == 0 else "P0003"
    # Each arm has its own observable result. Check its position separately
    # even when two choices would have returned the same value.
    index = None
    if code != "00000":
        s = program.handlers
        if s.startswith("WHEN others"):
            index = 0
        elif s.startswith("WHEN no_data_found OR"):
            index = 0 if code.startswith("P0") else 1 if code.startswith("22") else 2
        elif s.startswith("WHEN no_data_found THEN"):
            index = {"P0002": 0, "P0003": 1, "22012": 2}.get(code, 3)
        elif s.startswith("WHEN plpgsql_error"):
            if code.startswith("P0"):
                index = 0
            elif "WHEN syntax_error" in s and code == "42601":
                index = 1
            elif "WHEN numeric_value_out_of_range" in s and code == "22003":
                index = 2
        elif s.startswith("WHEN syntax_error") and "WHEN others" in s:
            index = 0 if code == "42601" else 1
    fields = dict(rowCount=sample.rows, phase=phase, commandState=code, handler=index, strict=program.strict)
    if outcome["sqlstate"] == "00000":
        (value,), = outcome["rows"]
        fields["returnedText"] = value
    else:
        fields["sqlstate"] = outcome["sqlstate"]
    return fields


def compare(args, file, forms, program, sample, result):
    ctx = {"tables": [], "routineInvocationArguments": sample.args}
    file.write_text(json.dumps(ctx))
    ok = result["sqlstate"] == "00000"
    expected = report(program, sample, result)
    for sql in forms:
        for tier, valid, invalid in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
            body = assurance(args.binary, sql, tier, file)
            if args.baseline:
                require(body["status"] == "unsupported" and "dynamicInto" not in body, (sql, sample, body))
                continue
            registration = body.pop("creationAssurance")
            require(registration["status"] == "unsupported" and body["stage"] == "plpgsql-body", (sql, body))
            require(body["status"] == (valid if ok else invalid) and body.get("dynamicInto") == expected and
                    body["externalConditions"] and body["dynamicCommandBinding"] == "invocation",
                    (sql, sample, expected, body))
            if not ok:
                require(body["diagnostic"]["code"] == "postgresql." + result["sqlstate"], (sql, sample, body))
            if tier == "contract":
                script = typed(args.binary, sql, file)["static"]
                require(script["bodyAssurance"] == body, (sql, sample, script, body))


def blocks():
    # Check that the action observes the correct target or that ASSERT fails.
    for sample, expect, fails in [
        (Input("SELECT $1 + 1", 1), "x = 8", False),
        (Input("VALUES (2),(3) ORDER BY 1 DESC LIMIT 1", 1), "x = 3", False),
        (Input("SELECT NULL::int", 1), "x IS NULL", False),
        (Input("SELECT $1 WHERE false", 0), "x IS NULL", False),
        (Input("VALUES (1),(2) ORDER BY 1 DESC", 2), "x = 2", False),
        (Input("SELECT 1/0", None, "evaluation", "22012"), "x = 41", False),
        (Input("SELECT $2", None, "parameter", "42P02"), "x = 41", False),
        (Input("SELECT (", None, "parse", "42601"), "x = 41", False),
        (Input(None, None, "command", "22004"), "x = 41", False),
        (Input("SELECT 1", 1), "x = 2", True),
        (Input("SELECT NULL::int", 1), "x = 2", True),
    ]:
        for strict in [True, False]:
            for arm, idx in [("WHEN others THEN ASSERT x = 41;", 0),
                             ("WHEN no_data_found OR too_many_rows THEN NULL; WHEN others THEN RAISE;", 1)]:
                q = sql_literal(sample.text) if sample.text is not None else "NULL"
                sql = f"""DO $block$
DECLARE
    x integer := 41;
    q text := {q};
BEGIN
    EXECUTE q INTO {"STRICT " if strict else ""}x USING 7;
    ASSERT {expect};
EXCEPTION
    {arm}
END
$block$"""
                code, phase = sample.code, sample.phase
                if strict and sample.rows is not None and sample.rows != 1:
                    code = "P0002" if not sample.rows else "P0003"
                    phase = "cardinality"
                elif fails:
                    code, phase = "P0004", "assertion"
                index = None if code in ("00000", "P0004") else 0 if phase == "cardinality" else idx
                yield sql, dict(strict=strict, rowCount=sample.rows, phase=phase, commandState=code, handler=index)

    for command, check, assigned in [
        ("SELECT 7", "x = 7", True),
        ("SELECT 7", "x = 41", False),
        ("SELECT 7 WHERE false", "x IS NULL", True),
        ("SELECT 7 WHERE false", "x = 41", False),
    ]:
        for arm in ("assert_failure", "SQLSTATE 'P0004'", "plpgsql_error"):
            sql = f"""DO $block$
DECLARE
    x integer := 41;
    q text := {sql_literal(command)};
BEGIN
    EXECUTE q INTO x;
    ASSERT x = 8;
EXCEPTION
    WHEN others THEN RAISE;
    WHEN {arm} THEN ASSERT {check};
END
$block$"""
            yield sql, dict(strict=False, rowCount=int(command == "SELECT 7"), phase="assertion",
                            commandState="P0004", handler=1, sqlstate=None if assigned else "P0004")


def check_blocks(args, db, file):
    counts = Counter()
    file.write_text(json.dumps(dict(tables=[])))
    for src, expected in blocks():
        a = typed(args.binary, src)
        b = typed(args.binary, a["canonical"])
        require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], src)
        forms = (src, a["canonical"])
        actual, canonical = [observe(db, "SET LOCAL plpgsql.check_asserts = on", sql) for sql in forms]
        require(actual == canonical, (src, actual, canonical))
        code = actual["sqlstate"]
        if "sqlstate" in expected:
            require(code == (expected.pop("sqlstate") or "00000"), (src, code))
        counts[code] += 1
        ok = code == "00000"
        if not ok:
            expected["sqlstate"] = code
        for sql in forms:
            for tier, valid, invalid in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
                doc = assurance(args.binary, sql, tier, file)
                if args.baseline:
                    require(doc["status"] == "unsupported" and "dynamicInto" not in doc, (sql, doc))
                    continue
                require(doc["status"] == (valid if ok else invalid) and doc.get("dynamicInto") == expected and
                        doc["externalConditions"] and doc["dynamicCommandBinding"] == "locals", (sql, doc, expected))
                if not ok:
                    require(doc["diagnostic"]["code"] == "postgresql." + code, (sql, doc))
                if tier == "contract":
                    script = typed(args.binary, sql, file)["static"]
                    require(script["status"] == doc["status"] and script.get("dynamicInto") == expected, (sql, script))
    require(counts == {"00000": 34, "22012": 2, "42P02": 2, "42601": 2, "22004": 2, "P0004": 14},
            ("inline outcomes", counts))
    print("Dynamic INTO blocks", sum(counts.values()), dict(counts))


def guards():
    # Resolved controls and the previous guard digest are replayed in check_plpgsql_dynamic_for_cli.
    p = Program("integer", "RETURN x;", "WHEN others THEN RETURN 0;", False)
    for text in ["SELECT unknown_fn($1)", "SELECT n + 1", "VALUES (1), (2)", "SELECT 1, 1/0",
                 "SELECT $1/0 WHERE false", "SELECT 2::float8", "SELECT * FROM source_table",
                 "SELECT $1/0 LIMIT 0", "SELECT 1::numeric", "SELECT $1::varchar", " " * 4097]:
        yield p, dict(tables=[], routineInvocationArguments=[text, 1, 2])
    ctx = dict(tables=[], routineInvocationArguments=["SELECT 1", 1, 2])
    for key, value in [("routineInvocationArguments", ["SELECT 1", True, 2]),
                       ("routineInvocationArguments", ["SELECT 1", 2**31, 2]),
                       ("routineInvocationArguments", ["SELECT 1", 2]),
                       ("routineInvocationArguments", ["SELECT 1", 1, 2, 3]),
                       ("routineInvocationNulls", [True, False, False]),
                       ("plpgsqlCommandText", "SELECT 1")]:
        yield p, {**ctx, key: value}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--baseline", action="store_true")
    p.add_argument("--local-bin", type=Path, required=True)
    args = p.parse_args()
    counts, commands, spellings = Counter(), Counter(), {}
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        file = Path(tmp) / "invocation.json"
        check_blocks(args, db, file)
        for program, sample in cases():
            if program not in spellings:
                src = program.sql()
                a = typed(args.binary, src)
                b = typed(args.binary, a["canonical"])
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], src)
                spellings[program] = (src, a["canonical"])
            forms = spellings[program]
            result = native(db, forms, sample)
            compare(args, file, forms, program, sample, result)
            counts[result["sqlstate"]] += 1
            commands[report(program, sample, result)["phase"]] += 1
        for program, schema in guards():
            file.write_text(json.dumps(schema))
            for tier in ("contract", "checked"):
                doc = assurance(args.binary, program.sql(), tier, file)
                require(doc["status"] == "unsupported" and "dynamicInto" not in doc, (program, schema, doc))
    require(len(spellings) == 25 and len(list(guards())) == 17, "protected dynamic corpus changed")
    require(counts == {"00000": 299, "22003": 21, "42P02": 30, "42601": 16, "22004": 7, "22012": 9,
                       "P0001": 5, "P0002": 8, "P0003": 5, "2F005": 5, "22023": 2, "22P02": 1},
            ("invocation outcomes", counts))
    require(commands == {"complete": 181, "cardinality": 52, "evaluation": 64, "parameter": 49,
                         "parse": 42, "command": 10, "format": 10}, ("protected command phases", commands))
    print("Dynamic INTO", len(spellings), sum(counts.values()), dict(counts), dict(commands), len(list(guards())))


if __name__ == "__main__":
    main()
