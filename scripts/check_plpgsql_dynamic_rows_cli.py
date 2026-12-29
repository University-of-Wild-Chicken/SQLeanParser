#!/usr/bin/env python3
"""Replay PostgreSQL 16.15 protected set receivers, diagnostics and exception exits."""
import argparse
import ast
from hashlib import sha256
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, ROOT
from check_plpgsql_command_binding_cli import PAIR_SHA, SOURCES
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import typed
from check_postgresql_cli import sql_literal
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, observe


@dataclass(frozen=True)
class Batch:
    text: str | None
    buffered: int
    error: str = "00000"
    n: int | None = 7
    m: int | None = 3
    ordered: bool = True

    @property
    def args(self):
        return [self.text, self.n, self.m]

    def call(self):
        args = ",".join("NULL" if v is None else sql_literal(v) for v in self.args)
        return f"SELECT * FROM public.probe({args})"


def commands():
    yield Batch("SELECT $1", 1)
    yield Batch("SELECT $1; SELECT $2", 2)
    yield Batch("SELECT 3 WHERE false", 0)
    yield Batch("SELECT $2; SELECT NULL::int; SELECT $1+$2", 3, n=None)
    yield Batch("SELECT 3; SELECT 1 WHERE false", 1)
    yield Batch("SELECT 1 WHERE false; SELECT 3 LIMIT 0", 0)
    yield Batch("SELECT -$1 AS x; SELECT 2 OFFSET 1", 1)
    yield Batch("SELECT $1-$2; SELECT $2 * $1; SELECT $1 % $2", 3, n=-7)
    yield Batch("SELECT $1 / $2 WHERE $1 IS NULL", 1, n=None, m=0)
    yield Batch("SELECT $1 WHERE $1 > $2; SELECT $2 WHERE $1 IS NOT NULL", 2)
    yield Batch("SELECT $1 WHERE $1 > $2; SELECT $2 WHERE $1 IS NOT NULL", 0, n=None)
    yield Batch("VALUES (NULL::int),($1),($2),($1) ORDER BY 1 NULLS FIRST", 4)
    yield Batch("VALUES ($1),($2),(-4),(NULL::int) ORDER BY 1 DESC NULLS LAST LIMIT 2 OFFSET 1", 2)
    yield Batch("VALUES (1),(1) LIMIT 1; SELECT 2", 2)
    yield Batch("VALUES (2),(3) LIMIT 0; SELECT 1", 1)
    yield Batch("VALUES ($1),(NULL::int),($1),($2)", 4, ordered=False)
    yield Batch("VALUES ($2),($1); VALUES ($2),(NULL::int)", 4, ordered=False)
    yield Batch("SELECT $2; VALUES ($1),($2) ORDER BY 1 DESC; SELECT 7", 4)
    yield Batch("SELECT 4; SELECT $1 / $2", 1, "22012", m=0)
    yield Batch("SELECT $1 % $2; SELECT $3", 0, "22012", m=0)
    yield Batch("SELECT 4; SELECT -$1", 1, "22003", n=-(2**31))
    yield Batch("SELECT 4; SELECT $1 + $2", 1, "22003", n=2**31-1)
    yield Batch("SELECT $1 / $2", 0, "22003", n=-(2**31), m=-1)
    yield Batch("SELECT $3", 0, "42P02")
    yield Batch("SELECT 1; SELECT 2; SELECT $3; SELECT 1/0", 2, "42P02")
    yield Batch("SELECT 3; VALUES (1),($3)", 1, "42P02")
    yield Batch("SELECT $3 WHERE FALSE", 0, "42P02")
    yield Batch("SELECT 4; SELECT $1 WHERE $3 = 0", 1, "42P02")
    yield Batch("SELECT true", 0, "42804")
    yield Batch("SELECT 1; SELECT NULL", 1, "42804")
    yield Batch("VALUES (4),(2); SELECT true WHERE false", 2, "42804", ordered=False)
    yield Batch("SELECT $1; SELECT 'text'; SELECT $3", 1, "42804")
    yield Batch("SELECT", 0, "42804")
    yield Batch("SELECT 1; SELECT 1,2", 1, "42804")
    yield Batch("SELECT 1; SELECT 2; SELECT (", 0, "42601")
    yield Batch("SELECT 1/0; SELECT (", 0, "42601")
    yield Batch("SELECT $4; SELECT (", 0, "42601")
    yield Batch("", 0, "42601")
    yield Batch("; -- empty", 0, "42601")
    yield Batch(None, 0, "22004")


DIAGNOSTICS = "GET DIAGNOSTICS r = ROW_COUNT; RETURN NEXT r; IF FOUND THEN RETURN NEXT 70; ELSE RETURN NEXT 40; END IF;"
STACKED = """GET STACKED DIAGNOSTICS s = RETURNED_SQLSTATE;
IF s = '42P02' THEN RETURN NEXT -8; ELSE RETURN NEXT -9; END IF;"""
CATCH = "WHEN OTHERS THEN " + DIAGNOSTICS
ORDERED = """WHEN division_by_zero THEN RETURN NEXT -1;
WHEN SQLSTATE '22000' THEN RETURN NEXT -2;
WHEN datatype_mismatch OR syntax_error THEN RETURN NEXT -3;
WHEN others THEN RETURN NEXT -4;"""
FILTER = """WHEN SQLSTATE '22000' THEN RAISE;
WHEN undefined_parameter THEN RETURN NEXT 19;
WHEN others THEN RAISE EXCEPTION 'failed';"""


@dataclass(frozen=True)
class Program:
    tail: str
    arms: str
    head: str = ""
    expression: str = "q"
    operands: str = "n,m"

    def sql(self):
        using = " USING " + self.operands if self.operands else ""
        return f"""CREATE FUNCTION probe(q text, n int, m int) RETURNS SETOF integer
LANGUAGE plpgsql AS $code$
DECLARE
    r integer;
    s text;
BEGIN
    {self.head}
    RETURN QUERY EXECUTE {self.expression}{using};
    {self.tail}
EXCEPTION
    {self.arms}
END
$code$"""

    def handler(self, code):
        if code == "00000":
            return None
        if self.arms == ORDERED:
            if code == "22012":
                return 0
            if code.startswith("22"):
                return 1
            return 2 if code in {"42601", "42804"} else 3
        if self.arms == FILTER:
            if code.startswith("22"):
                return 0
            return 1 if code == "42P02" else 2
        if self.arms == "WHEN division_by_zero THEN RETURN NEXT -7;" and code != "22012":
            return None
        return 0


def cases():
    programs = [
        Program(DIAGNOSTICS, CATCH),
        Program(DIAGNOSTICS, CATCH, "RETURN QUERY EXECUTE 'SELECT 17; SELECT 18';"),
        Program("RETURN NEXT NULL;", ORDERED, "RETURN NEXT n;"),
        Program("RETURN NEXT 29;", FILTER),
        Program("", "WHEN division_by_zero THEN RETURN NEXT -7;"),
        Program("IF NOT FOUND THEN RETURN NEXT 37; END IF;", "WHEN others THEN " + STACKED, expression="$1",
                operands="$2,$3"),
        Program("RETURN NEXT -4; RETURN;", "WHEN others THEN RAISE;"),
        Program("RETURN NEXT m;", "WHEN others THEN IF SQLSTATE = '22012' THEN RETURN NEXT 43; ELSE RETURN NEXT 45; END IF;"),
    ]
    for program in programs:
        for batch in commands():
            yield program, batch
    for expr, batch in [
        ("'SELECT ' || q", Batch("$1 + $2", 1)),
        ("'SELECT ' || q", Batch(None, 0, "22004")),
        ("format('SELECT %s',q)", Batch("$1 / 0", 0, "22012")),
        ("format('SELECT %I',q)", Batch(None, 0, "22004")),
        ("format('SELECT %s %s',q)", Batch("1", 0, "22023")),
        ("format('SELECT %s; SELECT %s',n,m)", Batch(None, 2)),
    ]:
        yield Program(DIAGNOSTICS, ORDERED, expression=expr), batch
    for operands, batch in [
        ("m,n", Batch("SELECT $1; SELECT $2", 2)),
        ("m,n", Batch("SELECT $1 / $2", 0, "22012", n=0)),
        ("NULL::int,n", Batch("SELECT $1 + $2", 1)),
        ("-4, n", Batch("VALUES ($2),($1) ORDER BY 1", 2)),
        ("", Batch("SELECT $1", 0, "42P02")),
        ("", Batch("SELECT 1", 1)),
    ]:
        yield Program(DIAGNOSTICS, CATCH, operands=operands), batch


def guards():
    # Resolved controls and the previous guard digest are replayed in check_plpgsql_dynamic_for_cli.
    program = Program(DIAGNOSTICS, CATCH)
    for text in ["SELECT $1 FROM missing", "SELECT $1/0 WHERE FALSE", "VALUES (2),(1) LIMIT 1",
                 "VALUES (2),(1) OFFSET 1", "SELECT $1::varchar", "SELECT current_date",
                 "SELECT unknown_fn($1)", "SELECT (1/0) + NULL::integer", "SELECT k FROM unknown"]:
        yield program, dict(tables=[], routineInvocationArguments=[text, 2, 3])
    for args in [[], [True, 2, 3], ["SELECT $1", 7], ["SELECT $1", 2**31, 1], ["SELECT $1", 1, 2, 3]]:
        yield program, dict(tables=[], routineInvocationArguments=args)
    yield program, dict(tables=[])
    yield program, dict(tables=[], routineInvocationArguments=["SELECT $1", 1, 2], routineInvocationNulls=[True]*3)


def expected(program, batch, native):
    before = 2 if program.head.startswith("RETURN QUERY") else 1 if program.head else 0
    count = batch.buffered if batch.error == "00000" else 2 if before == 2 else 0
    result = dict(protectedState=batch.error, handler=program.handler(batch.error), buffered=before+batch.buffered,
                  rowCount=count, found=count > 0)
    if native["sqlstate"] == "00000":
        if batch.error == "00000":
            result["buffered"] = len(native["rows"])
        result["orderKnown"] = batch.ordered
        result["rows"] = [None if v is None else int(v) for (v,) in native["rows"]]
    else:
        result["sqlstate"] = native["sqlstate"]
    return result


def compare(args, path, forms, program, batch, native):
    path.write_text(json.dumps({"tables": [], "routineInvocationArguments": batch.args}))
    fields = expected(program, batch, native)
    ok = native["sqlstate"] == "00000"
    for text in forms:
        for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
            doc = assurance(args.binary, text, tier, path)
            if args.baseline:
                require(doc["status"] == "unsupported" and "dynamicRows" not in doc, (text, batch, doc))
                continue
            require(doc.pop("creationAssurance")["status"] == "unsupported" and doc["stage"] == "plpgsql-body",
                    (text, batch, doc))
            require(doc["status"] == (good if ok else bad) and doc["externalConditions"] and
                    doc["dynamicCommandBinding"] == "invocation", (text, batch, native, doc))
            actual = dict(doc["dynamicRows"])
            if ok and not batch.ordered:
                require(Counter(actual.pop("rows")) == Counter(fields["rows"]), (text, batch, fields, doc))
                actual["rows"] = fields["rows"]
            require(actual == fields, (text, batch, fields, actual))
            if not ok:
                require(doc["diagnostic"]["code"] == "postgresql." + native["sqlstate"], (text, batch, doc))
            if tier == "contract":
                require(typed(args.binary, text, path)["static"]["bodyAssurance"] == doc, (text, batch, doc))


def helpers(binary):
    pairs = []
    seen = set()
    for file, name in SOURCES:
        tree = ast.parse((ROOT / "scripts" / file).read_text())
        marker = "CREATE FUNCTION pg_temp." + name + "("
        source, = {n.value.strip() for n in ast.walk(tree) if isinstance(n, ast.Constant) and
                   isinstance(n.value, str) and n.value.strip().startswith(marker)}
        item = typed(binary, source)
        rendered = item["canonical"].rstrip(";")
        pairs.append([source, rendered])
        if name not in {"inspect_foreign", "signed_capture", "values_capture"} and rendered not in seen:
            seen.add(rendered)
            require(item["ast"] == typed(binary, rendered)["ast"], marker)
            yield name, (source, rendered)
    require(sha256(json.dumps(pairs, separators=(",", ":")).encode()).hexdigest() == PAIR_SHA,
            "command observer declarations changed")


def observers(args, db, path):
    # The two input spellings are cross-checks on the same argument vector.
    # A SQL NULL command is available only via the typed invocation vector.
    samples = [
        ("SELECT $1", "42P02"), ("SELECT 1; VALUES (1),($2)", "42P02"),
        ("SELECT $2; SELECT 1/0", "42P02"), ("SELECT 1/0; SELECT $2", "22012"),
        ("SELECT (", "42601"), ("SELECT 1/0; SELECT (", "42601"),
        ("SELECT $1; SELECT (", "42601"), (None, "22004")
    ]
    counts = Counter()
    forms = list(helpers(args.binary))
    for name, pair in forms:
        for text, state in samples:
            call = "SELECT pg_temp." + name + "(" + ("NULL" if text is None else sql_literal(text)) + ")"
            a, b = [observe(db, sql, call) for sql in pair]
            require(a == b and a["sqlstate"] == "00000" and a["rows"] == [[state]], (name, text, a, b))
            index = int(name in {"try_foreign_ddl", "command"})
            expected = {"handler": index, "commandState": state, "returnedText": state}
            bindings = [("invocation", {"routineInvocationArguments": [text]})]
            if text is not None:
                bindings.append(("argument", {"plpgsqlCommandText": text}))
            for mode, ctx in bindings:
                path.write_text(json.dumps({"tables": [], **ctx}))
                for sql in pair:
                    for tier, good, proof in [("contract", "valid", "declarative-derivation"),
                                              ("checked", "checked", "checker-acceptance")]:
                        doc = assurance(args.binary, sql, tier, path)
                        if args.baseline:
                            require(doc["status"] == "unsupported" and "dynamicError" not in doc, (name, text, doc))
                            continue
                        require(doc.pop("creationAssurance")["status"] == "unsupported" and
                                doc["stage"] == "plpgsql-body" and doc["status"] == good and
                                doc.get("dynamicError") == expected and doc["dynamicCommandBinding"] == mode and
                                doc["evidence"] == proof and doc["externalConditions"], (name, text, expected, doc))
                        if tier == "contract":
                            require(typed(args.binary, sql, path)["static"]["bodyAssurance"] == doc, (name, text, doc))
            counts[state] += 1
    require(len(forms) == 15 and counts == {"42P02": 45, "22012": 15, "42601": 45, "22004": 15},
            ("command observer results", len(forms), counts))
    print("SQLSTATE observers", len(forms), sum(counts.values()), dict(counts))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    all_cases = list(cases())
    require(len(all_cases) == len(set(all_cases)), "duplicate call")
    counts, states, forms = Counter(), Counter(), {}
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.info.server_version == 160015, db.info.server_version)
        path = Path(tmp) / "context.json"
        observers(args, db, path)
        for program, batch in all_cases:
            if program not in forms:
                source = program.sql()
                a = typed(args.binary, source)
                b = typed(args.binary, a["canonical"])
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], source)
                forms[program] = (source, a["canonical"])
            pair = forms[program]
            first, second = [observe(db, text, batch.call()) for text in pair]
            require(first == second, (program, batch, first, second))
            compare(args, path, pair, program, batch, first)
            counts[first["sqlstate"]] += 1
            states[batch.error] += 1
        for program, env in guards():
            path.write_text(json.dumps(env))
            for tier in ("contract", "checked"):
                reply = assurance(args.binary, program.sql(), tier, path)
                require(reply["status"] == "unsupported" and "dynamicRows" not in reply, (program, env, reply))
    require((len(forms), len(all_cases), len(list(guards()))) == (17, 332, 16), "set receiver corpus drift")
    require(counts == {"00000": 273, "22012": 4, "22003": 9, "P0001": 11, "22004": 3,
                       "42P02": 10, "42804": 12, "42601": 10}, ("escaping errors", counts))
    require(states == {"00000": 150, "22012": 18, "22003": 24, "42P02": 41, "42804": 48,
                       "42601": 40, "22004": 10, "22023": 1}, ("protected states", states))
    print("Dynamic rows", len(forms), len(all_cases), dict(counts), dict(states), len(list(guards())))


if __name__ == "__main__":
    main()
