#!/usr/bin/env python3
"""Check PL/pgSQL cursor motion counts against PostgreSQL 16.15, including lexical scope."""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg

from check_definition_prerequisites_cli import code
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_fresh_registration_cli import ENV, direct
from check_postgresql_grammar_cli import COMMIT, ROOT, inventory, require, strict_json, validate_report

PROBE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-23-object-removal/new-pl-probe.json"
PROBE_SHA = "13738e6336045f7e486b544d2ca0413b18e27b25db0b52b7b0a0e9896802d92b"
MOTION = "MOVE abs(-1) FROM c;"
PIN = "d26a3d0da4042219e606f04c07ae54e580355b7358add15e9c6f810086b6a2a0"


def fingerprint(obj):
    return sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


@dataclass(frozen=True)
class Case:
    name: str
    sql: str
    # The old parser could type these counts with an explicit FORWARD.
    needs_forward_on_baseline: bool = False
    state: str = "00000"
    value: int | None = 20

    def explicit(self):
        if not self.needs_forward_on_baseline:
            return self.sql
        keyword = "FETCH" if self.state == "0A000" else "MOVE"
        return self.sql.replace(keyword + " ", keyword + " FORWARD ", 1)


def cases():
    data = PROBE.read_bytes()
    require(sha256(data).hexdigest() == PROBE_SHA, "historical PL/pgSQL probe changed")
    original = strict_json(data)["cases"]
    for row in original:
        yield Case(row["name"], row["sql"], row["name"] in ("call", "case", "cast"),
                   row["native"]["create"])
    sql = original[0]["sql"]

    def statement(text):
        return sql.replace(MOTION, text)

    for name, expr in [
        ("qualified-call", "pg_catalog.abs(-1)"),
        ("quoted-call", '"abs"(-1)'),
        ("coalesce", "coalesce(null,1)"),
        ("greatest", "greatest(0,1)"),
        ("nullif", "NULLIF(1,2)"),
        ("nested-in", "CASE WHEN (1 IN (1,2)) THEN 1 ELSE 0 END"),
        ("nested-from", "case when (2 IS DISTINCT FROM 1) then 1 else 0 end"),
        ("cast-call", "CAST(1 AS int)"),
        ("array", "array_length(ARRAY[1],1)"),
        ("unicode", "char_length('雪')"),
        ("comment", "abs /* FROM */ (-1)"),
        ("decimal", "floor(1.0)"),
        ("string-words", "CASE WHEN 'IN' = 'FROM' THEN 0 ELSE 1 END"),
    ]:
        yield Case(name, sql.replace("abs(-1)", expr), True)
    for ident in ('"in"', '"from"'):
        cursor = sql.replace(" c ", " " + ident + " ").replace(" c;", " " + ident + ";")
        yield Case("cursor-" + ident.strip('"'), cursor, True)
    yield Case("quoted-from", statement('DECLARE "from" int := 1; BEGIN '
                                        'MOVE coalesce("from",1) FROM c; END;'), True)
    yield Case("quoted-upper", statement('DECLARE "ABS" int; BEGIN ' + MOTION + ' END;'), True)
    yield Case("zero", sql.replace("abs(-1)", "abs(0)"), True, value=10)
    yield Case("two", sql.replace("abs(-1)", "abs(-2)"), True, value=None)
    for name, text in [
        ("after-local", "DECLARE abs int; BEGIN NULL; END; " + MOTION),
        ("after-loop", "FOR abs IN 1..1 LOOP NULL; END LOOP; " + MOTION),
        ("handler-block", "BEGIN " + MOTION + " EXCEPTION WHEN OTHERS THEN RETURN 1; END;"),
        ("label", "<<block>> BEGIN " + MOTION + " END block;"),
        ("case-arm", "CASE WHEN true THEN " + MOTION + " END CASE;"),
    ]:
        yield Case(name, statement(text), True)

    labelled = sql.replace("DECLARE", "<<src>> DECLARE").replace("END $$", "END src $$")
    labelled = labelled.replace("FETCH c ", "FETCH src.c ")
    yield Case("qualified", labelled.replace(" FROM c;", " FROM src.c;"), True)
    yield Case("qualified-bare", labelled.replace(MOTION, "MOVE src.c;"))

    for name, text in [
        ("bare", "MOVE c;"),
        ("next", "MOVE NEXT IN c;"),
        ("from", "MOVE FROM c;"),
        ("in", "MOVE IN c;"),
        ("subquery", "MOVE (SELECT 1 FROM (VALUES (1)) AS t(n)) FROM c;"),
        ("subscript", "MOVE (ARRAY[1])[1] FROM c;"),
        ("arith", "MOVE 1 + 0 FROM c;"),
        ("explicit-local", "DECLARE abs int; BEGIN MOVE FORWARD abs(-1) FROM c; END;"),
        ("explicit-var", "DECLARE a int := 1; BEGIN MOVE FORWARD a FROM c; END;"),
        ("absolute", "MOVE ABSOLUTE abs(-1) FROM c;"),
        ("relative", "MOVE RELATIVE abs(-1) FROM c;"),
    ]:
        yield Case(name, statement(text))

    # A leading datum is a cursor reference, so PostgreSQL rejects
    # these non-refcursor variables before trying to parse a SQL count.
    for name, text in [
        ("nested-local", "DECLARE abs int; BEGIN " + MOTION + " END;"),
        ("handler-local", "BEGIN NULL; EXCEPTION WHEN OTHERS THEN MOVE SQLSTATE::int FROM c; END;"),
        ("cursor-loop", "FOR abs IN c LOOP " + MOTION + " END LOOP;"),
        ("loop-local", "FOR abs IN 1..1 LOOP " + MOTION + " END LOOP;"),
        ("ordinary", "MOVE n FROM c;"),
        ("variable", "MOVE n + 1 IN c;"),
        ("found", "MOVE found::int FROM c;"),
        ("quoted-local", 'DECLARE "abs" int; BEGIN MOVE "abs"(-1) FROM c; END;'),
    ]:
        yield Case(name, statement(text), state="42804")
    for name, text in [
        ("argument", sql.replace("p()", "p(abs int)")),
        ("qualified-argument", sql.replace("p()", "p(x int)").replace("abs(-1)", "p.x")),
        ("numbered", sql.replace("p()", "p(v int)").replace("abs(-1)", "$1+1")),
        ("output", sql.replace("p()", "p(OUT abs int)")),
        ("result", sql.replace("p() RETURNS int", "p() RETURNS TABLE(abs int)")
            .replace("RETURN n;", "RETURN QUERY SELECT n;")),
        ("labelled-local", labelled.replace("DECLARE", "DECLARE abs int;")
            .replace("abs(-1)", "src.abs(-1)")),
    ]:
        yield Case(name, text, state="42804")

    # At depth zero IN and FROM delimit counts, even in a CASE expression.
    for key, predicate in [("in", "1 IN (1,2)"), ("from", "1 IS DISTINCT FROM 2")]:
        expr = f"CASE WHEN {predicate} THEN 1 ELSE 0 END"
        yield Case("invalid-" + key, sql.replace("abs(-1)", expr), state="42601")

    # A scalar named like the schema does not hide
    # its qualified function, but a record with that name does.
    for typ, status in [("int", "00000"), ("record", "42804")]:
        scope = f"DECLARE pg_catalog {typ}; BEGIN MOVE pg_catalog.abs(-1) FROM c; END;"
        yield Case("dotted-" + typ, statement(scope), typ == "int", state=status)

    # FETCH can't return multiple rows even for an expression equal to 1.
    for name, expr in [
        ("fetch-call", "abs(-1)"), ("fetch-cast", "'1'::int"),
        ("fetch-case", "CASE WHEN true THEN 1 ELSE 0 END"),
        ("fetch-explicit", "FORWARD abs(-1)"), ("fetch-all", "ALL"),
    ]:
        yield Case(name, statement("FETCH " + expr + " FROM c INTO n;"),
                   expr not in ("FORWARD abs(-1)", "ALL"), "0A000")


def parse(binary, path, sql):
    args = [binary, "--postgres-typed", "--schema", path] if path else [binary, "--postgres-grammar"]
    proc = subprocess.run(args, input=sql, text=True, capture_output=True, timeout=30,
                          env=dict(os.environ, LEAN_NUM_THREADS="1"))
    require(not proc.stderr and proc.returncode in (0, 3), (sql, proc.stderr, proc.returncode))
    result = strict_json(proc.stdout)
    if not path:
        require(proc.returncode == 0, result)
        return result
    require(result["profile"] == "postgresql-16.15-typed-script" and
            result["parseMode"] == "default", result)
    if proc.returncode:
        require(result["status"] == "typed-unavailable", result)
        return None
    require(result["status"] == "typed", result)
    item, = result["statements"]
    require("block" in item["ast"]["routine"]["definition"]["body"]["plpgsql"], item["ast"])
    return item


def check_static(args, path, case, item):
    static = item["static"]
    body = static["bodyAssurance"]
    require(static["stage"] == "plpgsql-creation" and body["stage"] == "plpgsql-body", static)
    if case.state == "0A000":
        require(body["status"] == "invalid" and code(body) == "plpgsql_cursor_multifetch" and
                static["status"] == "invalid" and code(static) == "postgresql.0A000", (case.name, static))
    else:
        require(body["status"] == "valid" and code(body) is None, (case.name, body))
        supported = case.name != "case-arm"
        if args.baseline:
            supported = case.name in {"literal", "bare", "next", "from", "in", "absolute", "relative"}
        if supported:
            require(static["status"] == "valid" and static["externalConditions"] and
                    static["routineCompilation"] == dict(name="p", args=[], schema="public",
                                                         result=23, set=False, kind="f"), (case.name, static))
        else:
            require(static["status"] == "unsupported" and code(static) == "plpgsql.creation_catalog",
                    (case.name, static))
    # Exercise the public checked and contract entry points as well.
    direct(args, path, case.sql, static)
    return dict(creation=static["status"], creationCode=code(static),
                body=body["status"], bodyCode=code(body))


def inspect(args, path, case, domain):
    grammar = parse(args.binary, None, case.sql)
    validate_report(grammar, case.sql, family="CreateFunctionStmt", domain=domain)
    item = parse(args.binary, path, case.sql)
    expected = case.state in ("00000", "0A000")
    new_count = case.needs_forward_on_baseline
    require((item is not None) == (expected and not (new_count and args.baseline)), case.name)
    reference = parse(args.binary, path, case.explicit()) if new_count else item
    require((reference is not None) == expected, case.name)
    form, tree = (reference["canonical"], fingerprint(reference["ast"])) if reference else (None, None)
    row = dict(name=case.name, sql=case.sql, grammar=grammar["status"],
               typed="typed" if item else "typed-unavailable")
    if item:
        require(item["canonical"] == form and item["ast"] == reference["ast"] and
                item["static"] == reference["static"], case.name)
        again = parse(args.binary, path, form)
        require(again is not None and again["canonical"] == form and again["ast"] == item["ast"] and
                again["static"] == item["static"], (case.name, form))
        row.update(canonical=form, astSha256=tree, exactRoundTrip=True,
                   **check_static(args, path, case, item))
    # The digest checks original SQL and the explicit form's rendered
    # SQL and tree, even if the baseline cannot parse the original count.
    return row, (case.name, case.sql, form, tree)


def observe(db, case, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql, prepare=True)
        except psycopg.Error as exc:
            require(exc.sqlstate == case.state, (case.name, exc.sqlstate, exc.diag.message_primary))
            return dict(create=exc.sqlstate)
        require(case.state == "00000", ("unexpected registration", case.name))
        value, = db.execute("SELECT p()").fetchone()
        require(value == case.value, (case.name, value))
        return dict(create="00000", invoke="00000", value=value)


def compare(args, path):
    parser = sha256(args.binary.read_bytes()).hexdigest()
    path.write_text(json.dumps(ENV))
    domain = inventory()
    inputs = list(cases())
    require(len(inputs) == len({c.name for c in inputs}) == len({c.sql for c in inputs}), "duplicate case")
    rows, pairs = zip(*(inspect(args, path, c, domain) for c in inputs), strict=True)
    require(sha256(args.binary.read_bytes()).hexdigest() == parser, "parser changed")
    require(fingerprint(pairs) == PIN, ("review sources, trees and canonical forms", fingerprint(pairs)))
    with local_cluster(args.local_bin.resolve()) as db, db.transaction(force_rollback=True):
        db.execute("CREATE ROLE regular NOLOGIN")
        db.execute("GRANT CREATE ON SCHEMA public TO regular")
        db.execute("SET LOCAL ROLE regular")
        db.execute("SET LOCAL search_path = public")
        require(db.execute("SELECT current_user, current_setting('is_superuser'), "
                           "current_setting('check_function_bodies')").fetchone() ==
                ("regular", "off", "on"), "unexpected role or function checks")
        for case, row in zip(inputs, rows, strict=True):
            row["native"] = observe(db, case, case.sql)
            if "canonical" in row:
                row["rendered"] = observe(db, case, row["canonical"])
                require(row["native"] == row["rendered"], row)
            require(db.execute("SELECT count(*) FROM pg_proc WHERE proowner = current_user::regrole")
                    .fetchone() == (0,), "probe survived rollback")
        server = db.info.server_version
    accepted = [row for row in rows if row["native"]["create"] == "00000"]
    counts = dict(accepted=dict(Counter(r["typed"] for r in accepted)),
                  registrations=dict(Counter(r.get("creation", "unavailable") for r in accepted)),
                  negativeControls=dict(Counter(c.state for c in inputs if c.state != "00000")))
    print("PL/pgSQL cursor counts", len(rows), counts, flush=True)
    return dict(postgres=server, postgresCommit=COMMIT, parserSha256=parser, baseline=args.baseline,
                ordinaryRole="regular", checkFunctionBodies=True, snapshot=ENV,
                counts=counts, cases=rows, pin=PIN)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, required=True)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    p.add_argument("--report-json", type=Path)
    args = p.parse_args()
    args.binary = args.binary.resolve()
    with TemporaryDirectory() as work:
        report = compare(args, Path(work) / "schema.json")
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
