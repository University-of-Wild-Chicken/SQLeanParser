#!/usr/bin/env python3
"""Check protected dynamic cursors and int4 expression trees against PostgreSQL 16.15."""
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import check_plpgsql_dynamic_into_cli as into
import check_plpgsql_dynamic_rows_cli as sets
from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import typed
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, observe


READ = sets.DIAGNOSTICS + " RETURN NEXT v;"
CATCH = "WHEN others THEN " + READ
PROPAGATE = "WHEN others THEN RAISE;"
PRIOR = "RETURN QUERY EXECUTE 'SELECT 17; SELECT 18';"


@dataclass(frozen=True)
class Program:
    body: str
    arms: str
    head: str = ""
    expression: str = "q"
    operands: str = "n,m"

    def sql(self):
        using = " USING " + self.operands if self.operands else ""
        return f"""CREATE FUNCTION probe(q text, n int, m int) RETURNS SETOF integer
LANGUAGE plpgsql AS $code$
DECLARE
    v integer := 19;
    total integer := 0;
    r integer;
    s text;
BEGIN
    {self.head}
    FOR v IN EXECUTE {self.expression}{using} LOOP
        {self.body}
    END LOOP;
    {READ}
EXCEPTION
    {self.arms}
END
$code$"""


@dataclass(frozen=True)
class Cursor:
    sample: sets.Batch
    found: bool
    row_count: int
    handler: int | None


def trial(prog, text, any_rows, code="00000", n=7, m=3, *, partial=0, row_count=None):
    head = 2 if prog.head == PRIOR else int(bool(prog.head))
    count = 2 if prog.head == PRIOR else 0
    index, escaped = None, "00000"
    if code != "00000":
        if prog.arms == sets.FILTER:
            index = 0 if code.startswith("22") else 1 if code == "42P02" else 2
            escaped = code if index == 0 else "00000" if index == 1 else "P0001"
        else:
            index = 0
            if prog.arms == PROPAGATE:
                escaped = code
    sample = sets.Batch(text, head + partial, code, n=n, m=m)
    found = any_rows if code == "00000" else bool(count)
    return prog, Cursor(sample, found, count if row_count is None else row_count, index), escaped


def cases():
    # The earlier INTO suite supplies the same commands. A cursor must
    # reject empty or multiple statements after parsing and binding all
    # queries, before arithmetic evaluation of any member.
    for sample in into.queries():
        if sample.text == "VALUES (NULL::int),($2),($1)":
            continue  # The first row and last row are both significant.
        code = sample.code
        if sample.text in {"", " /* comment */ ; ;"} or (
                sample.text and ";" in sample.text and sample.phase == "complete"):
            code = "42P11"
        if sample.text == "SELECT 1/0; SELECT $3":
            code = "42P02"
        for prog in (
            Program("RETURN NEXT v;", PROPAGATE),
            Program(READ, CATCH, PRIOR),
            Program("IF v IS NULL THEN CONTINUE; END IF; total := total + v; RETURN NEXT total;",
                    sets.FILTER, "RETURN NEXT n;"),
        ):
            yield trial(prog, sample.text, bool(sample.rows), code, sample.n, sample.m)

    for body in (
        "RETURN NEXT v; EXIT WHEN v = 3; RETURN NEXT 12;",
        "IF v IS NULL THEN EXIT; END IF; RETURN NEXT v;",
        "CONTINUE WHEN v IS NULL; total := total + v; RETURN NEXT total;",
        "IF v = 3 THEN RETURN; END IF; RETURN NEXT v;",
        "IF NOT FOUND THEN RETURN NEXT 29; ELSE RETURN NEXT 30; END IF; RETURN NEXT v;",
        "RETURN NEXT v; IF v IS NULL THEN CONTINUE; END IF; RETURN NEXT v * m;",
    ):
        prog = Program(body, CATCH)
        for text, present in (
            ("VALUES ($1),($2),(NULL::int),($2) ORDER BY 1", True),
            ("VALUES (NULL::int),($1),($2) ORDER BY 1 DESC NULLS FIRST", True),
            ("VALUES (2),(2),(2)", True),
            ("SELECT NULL::int", True),
            ("SELECT $2 WHERE FALSE", False),
            ("VALUES (3),(7),(4) ORDER BY 1 DESC LIMIT 2 OFFSET 1", True),
        ):
            yield trial(prog, text, present)

    # An error inside the loop leaves the current target, earlier rows
    # and the old FOUND visible to the exception handler.
    for head in ("", PRIOR):
        for arms in (CATCH, PROPAGATE):
            for body, text, code, partial in (
                ("RETURN NEXT v; IF v = 3 THEN RAISE EXCEPTION 'stop'; END IF;",
                 "VALUES (4),(3),(2) ORDER BY 1", "P0001", 2),
                ("RETURN NEXT 10 / v;", "VALUES (0),(-1),(1) ORDER BY 1", "22012", 1),
                ("total := total + v; RETURN NEXT total;",
                 "VALUES (1),(2147483647) ORDER BY 1", "22003", 1),
                ("RETURN NEXT v * 2;", "VALUES (1),(2147483647) ORDER BY 1", "22003", 1),
            ):
                yield trial(Program(body, arms, head), text, True, code, partial=partial)

    body = "RETURN QUERY EXECUTE 'SELECT $1 WHERE $1 > 0' USING v; " + sets.DIAGNOSTICS
    for text, count in (("VALUES (0),(1) ORDER BY 1 DESC", 0), ("VALUES (0),(1) ORDER BY 1", 1)):
        yield trial(Program(body, CATCH, PRIOR), text, True, row_count=count)

    for expr, sql, code in (
        ("'SELECT ' || q", "$1 + $2", "00000"),
        ("format('SELECT %s',q)", "$2", "00000"),
        ("format('SELECT %s',q)", "$1 / 0", "22012"),
        ("format('SELECT %I',q)", None, "22004"),
        ("format('SELECT %s %s',q)", "3", "22023"),
        ("q", "SELECT 1/0; SELECT 4", "42P11"),
        ("q", "SELECT $3; SELECT 1/0", "42P02"),
        ("q", "SELECT 1/0; SELECT (", "42601"),
        ("q", "SELECT $1 + $2 * 2", "00000"),
    ):
        yield trial(Program("RETURN NEXT v;", CATCH, expression=expr, operands="m,n"), sql, True, code)
    yield trial(Program("RETURN NEXT v;", PROPAGATE, operands=""), "SELECT $1", False, "42P02")
    yield trial(Program("RETURN NEXT v;", PROPAGATE, operands=""), "SELECT 3", True)

    for sql, code, present in (
        ("SELECT n", "42703", False),
        ("SELECT n; SELECT 1", "42703", False),
        ("SELECT 1/0 LIMIT 0; SELECT 2", "42P11", False),
        ("SELECT 1/0 WHERE FALSE", "22012", False),
        ("SELECT 1/0 LIMIT 0", "22012", False),
        ("SELECT $1::text", "00000", True),
        ("SELECT $1::bigint", "00000", True),
        ("SELECT 1,2", "00000", True),
        ("SELECT $1, $3", "42P02", False),
    ):
        yield trial(Program("RETURN NEXT v;", PROPAGATE), sql, present, code)


def guards():
    for text in ("SELECT * FROM tab", "VALUES (2),(3)", "VALUES (1),(2) LIMIT 1",
                 "SELECT $1::varchar", "SELECT 1,1/0", "SELECT $1/0 WHERE FALSE",
                 "SELECT (1/0) + NULL::integer", "SELECT (1/0) + (2147483647+1)",
                 "SELECT x FROM unknown; SELECT $3", "SELECT $1/0 LIMIT 0", "SELECT current_date"):
        yield dict(tables=[], routineInvocationArguments=[text, 2, 3])
    for vector in ([], ["SELECT 1", 4], ["SELECT 1", 1, 2, 3], [True, 1, 1], ["SELECT 1", 2**31, 2]):
        yield dict(tables=[], routineInvocationArguments=vector)
    yield dict(tables=[], routineInvocationArguments=["SELECT 1", 2, 3], routineInvocationNulls=[True]*3)
    yield dict(tables=[])


def compare(args, file, forms, invocation, result):
    sample = invocation.sample
    file.write_text(json.dumps({"tables": [], "routineInvocationArguments": sample.args}))
    good = result["sqlstate"] == "00000"
    fields = dict(protectedState=sample.error, handler=invocation.handler,
                  buffered=sample.buffered, found=invocation.found, rowCount=invocation.row_count)
    if good:
        fields["rows"] = [None if v is None else int(v) for (v,) in result["rows"]]
        fields["orderKnown"] = True
        if sample.error == "00000":
            fields["buffered"] = len(fields["rows"])
    else:
        fields["sqlstate"] = result["sqlstate"]
    for text in forms:
        for tier, ok, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
            doc = assurance(args.binary, text, tier, file)
            require(doc.pop("creationAssurance")["status"] == "unsupported" and
                    doc["stage"] == "plpgsql-body", (text, sample, doc))
            if args.baseline:
                require(doc["status"] == "unsupported" and "dynamicFor" not in doc, (text, sample, doc))
                continue
            require(doc["status"] == (ok if good else bad) and doc["externalConditions"] and
                    doc.get("dynamicFor") == fields and doc["dynamicCommandBinding"] == "invocation",
                    (text, sample, fields, doc))
            if not good:
                require(doc["diagnostic"]["code"] == "postgresql." + result["sqlstate"], (text, sample, doc))
            if tier == "contract":
                report = typed(args.binary, text, file)["static"]
                require(report["status"] == "unsupported" and report["bodyAssurance"] == doc, (report, doc))


def expressions():
    # The first input is the former dynamicRows guard, with its original arguments.
    yield into.Input("SELECT $1 + $2 * $1", 1, n=2)
    yield into.Input("SELECT ($1 + $2) * $1", 1, n=2)
    yield into.Input("SELECT $1 - ($2 - 1)", 1)
    yield into.Input("SELECT -($1 % $2)", 1, n=-7)
    yield into.Input("SELECT -($1 % $2)", 1, n=None)
    yield into.Input("SELECT -($1 % $2)", 1, m=None)
    yield into.Input("SELECT $1 / ($2 - 2)", 1, n=-7)
    yield into.Input("SELECT -($1 + $2) WHERE $2 IS NULL", 0)
    yield into.Input("SELECT -(($1 + $2) * ($1 - $2))", 1)
    yield into.Input("SELECT -($1 / $2)", None, "evaluation", "22012", m=0)
    yield into.Input("SELECT $1 + $2 / 0", None, "evaluation", "22012")
    yield into.Input("SELECT ($1 + 1) - $2", None, "evaluation", "22003", n=2**31 - 1)
    yield into.Input("SELECT $1 / ($2 - $2)", None, "evaluation", "22012")
    yield into.Input("SELECT -($1 + 0)", None, "evaluation", "22003", n=-(2**31))
    yield into.Input("SELECT (1/0) + $3", None, "parameter", "42P02")
    yield into.Input("SELECT -($3 + $1)", None, "parameter", "42P02")
    yield into.Input("SELECT (1/0) + $3 WHERE FALSE", None, "parameter", "42P02")


def projections():
    # Columns evaluated by the SQL command before assignment, with the
    # distinct SETOF descriptor failure where assignment is not permitted.
    # This includes the exact former guards in both receiver checks.
    for sql in ("SELECT n", "SELECT found WHERE FALSE"):
        yield into.Input(sql, None, "binding", "42703", n=1, m=2), "42703"
    for sql in ("SELECT 1/0 WHERE false", "SELECT 1/0 LIMIT 0", "SELECT 1/0 OFFSET 1"):
        yield into.Input(sql, None, "planning", "22012", n=1, m=2), "22012"
    yield into.Input("SELECT 1/0 WHERE FALSE", None, "planning", "22012", n=2), "22012"
    yield into.Input("SELECT (2147483647+1) WHERE false", None, "planning", "22003"), "22003"
    yield into.Input("SELECT 1/0 LIMIT 0; SELECT $3", None, "planning", "22012"), "22012"
    for sql in ("SELECT 1, 2", "SELECT $1, $2", "SELECT 2::bigint", "SELECT $1::text"):
        yield into.Input(sql, 1, n=1, m=2), "42804"
    yield into.Input("SELECT $1::text", 1, n=2), "42804"
    yield into.Input("SELECT $1::text", 1, n=-(2**31)), "42804"
    yield into.Input("SELECT $1::bigint", 1, n=None), "42804"
    yield into.Input("SELECT $1::text WHERE FALSE", 0), "42804"
    yield into.Input("SELECT $1::integer", 1), "00000"
    yield into.Input("SELECT $1, $3", None, "parameter", "42P02"), "42P02"


def verify_controls(replayed):
    # Restore each old guard in its original position and compare both
    # arrays with their pre-extension digests. Every restored call must be
    # present among the differential cases in its original environment.
    for mod, changes, pin in (
        (into, {1: "SELECT n", 3: "SELECT 1, 2", 4: "SELECT 1/0 WHERE false", 5: "SELECT 2::bigint",
                7: "SELECT 1/0 LIMIT 0", 9: "SELECT $1::text"},
         "af02911510bae64fa3fc3164e68ed8c6597517abf5516aaf1e013f9ceb3ac4d7"),
        (sets, {1: "SELECT 1/0 WHERE FALSE", 4: "SELECT $1::text", 7: "SELECT $1 + $2 * $1"},
         "b4140c02dadf91b641958d26bcdcf154a6a171da9de1b60caaec474242cd8d43"),
    ):
        previous = [[prog.sql(), ctx] for prog, ctx in mod.guards()]
        for i, command in changes.items():
            decl, ctx = previous[i]
            values = ctx["routineInvocationArguments"]
            require((decl, *values) not in replayed, ("control in case set", i))
            values[0] = command
            require((decl, *values) in replayed, ("missing previous guard", i))
        digest = sha256(json.dumps(previous, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        require(digest == pin, ("previous guard drift", mod.__name__, digest))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--baseline", action="store_true")
    p.add_argument("--local-bin", type=Path, required=True)
    args = p.parse_args()
    forms, seen, loop, protected, trees = {}, set(), Counter(), Counter(), Counter()
    replayed = set()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(db.info.server_version == 160015, db.info.server_version)
        file = Path(tmp) / "command.json"

        def replay(program, sample):
            if program not in forms:
                text = program.sql()
                a = typed(args.binary, text)
                b = typed(args.binary, a["canonical"])
                require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"], text)
                forms[program] = (text, a["canonical"])
            pair = forms[program]
            key = (pair[1], *sample.args)
            require(key not in seen, ("duplicate invocation", key))
            seen.add(key)
            replayed.add((pair[0], *sample.args))
            a, b = [observe(db, sql, sample.call()) for sql in pair]
            require(a == b, (pair, sample, a, b))
            return pair, a

        for prog, request, code in cases():
            pair, result = replay(prog, request.sample)
            require(result["sqlstate"] == code, (prog, request, code, result))
            compare(args, file, pair, request, result)
            loop[result["sqlstate"]] += 1
            protected[request.sample.error] += 1
        for context in guards():
            file.write_text(json.dumps(context))
            for sql in forms[Program("RETURN NEXT v;", PROPAGATE)]:
                for tier in ("contract", "checked"):
                    reply = assurance(args.binary, sql, tier, file)
                    require(reply["status"] == "unsupported" and "dynamicFor" not in reply, (sql, context, reply))
        declarations = len(forms)
        scalar = into.Program("integer", "RETURN x;", "WHEN others THEN RETURN 0;", False)
        for sample, receiver in [*projections(), *((s, s.code) for s in expressions())]:
            for program in (sets.Program(sets.DIAGNOSTICS, sets.CATCH),
                            sets.Program("RETURN NEXT 29;", sets.FILTER)):
                if sample.text == "SELECT 1, 2":
                    continue  # The earlier SETOF checker already rejected this descriptor.
                batch = sets.Batch(sample.text, (sample.rows or 0) if receiver == "00000" else 0,
                                   receiver, n=sample.n, m=sample.m)
                pair, result = replay(program, batch)
                sets.compare(args, file, pair, program, batch, result)
                trees[result["sqlstate"]] += 1
            for program in [scalar, *list(into.programs())[:2]]:
                pair, result = replay(program, sample)
                into.compare(args, file, pair, program, sample, result)
                trees[result["sqlstate"]] += 1
    verify_controls(replayed)
    require((declarations, len(forms), len(seen), len(list(guards()))) == (32, 37, 388, 18),
            "dynamic invocation population changed")
    require(loop == {"00000": 161, "42P11": 6, "P0001": 10, "22012": 8, "22003": 14, "42P02": 9,
                     "42601": 3, "22004": 2, "42703": 2}, ("loop outcomes", loop))
    require(protected == {"00000": 117, "42P11": 17, "22012": 13, "22003": 23, "42P02": 24,
                          "42601": 10, "22004": 4, "P0001": 4, "22023": 1, "42703": 2},
            ("loop states", protected))
    require(trees == {"00000": 144, "P0001": 9, "42703": 2, "22012": 8, "22003": 6, "42P02": 4},
            ("expression outcomes", trees))
    print("Dynamic FOR", declarations, sum(loop.values()), dict(loop), dict(protected), len(list(guards())))
    print("Nested expressions", len(forms)-declarations, sum(trees.values()), dict(trees))


if __name__ == "__main__":
    main()
