#!/usr/bin/env python3
"""Compare PL/pgSQL MOVE count expressions on PostgreSQL 16.15 and SQLean."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / "scripts/check_initial_database_transitions_cli.py").is_file())
sys.path.insert(0, str(ROOT / "scripts"))
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, inventory, require, strict_json, validate_report


# A declared datum in first position is treated as a cursor name, unlike
# an unbound SQL function name. The negative control keeps that distinction.
CASES = [
    ("call", "abs(-1) FROM c"),
    ("case", "CASE WHEN true THEN 1 ELSE 0 END IN c"),
    ("cast", "'1'::int FROM c"),
    ("literal", "1 FROM c"),
    ("forward", "FORWARD abs(-1) FROM c"),
    ("parenthesized", "(abs(-1)) FROM c"),
    ("shadow", "abs(-1) FROM c"),
]


def source(name, motion):
    declaration = "abs int := 1; " if name == "shadow" else ""
    return ("CREATE FUNCTION p() RETURNS int LANGUAGE plpgsql AS $$ "
            "DECLARE c CURSOR FOR VALUES (10), (20); n int; "
            + declaration + "BEGIN OPEN c; MOVE " + motion
            + "; FETCH c INTO n; CLOSE c; RETURN n; END $$;")


def digest(text):
    return sha256(text.encode()).hexdigest()


def fingerprint(data):
    return digest(json.dumps(data, sort_keys=True, separators=(",", ":")))


def parse(binary, mode, text):
    r = subprocess.run([binary, mode], input=text, text=True, capture_output=True,
                       env=dict(os.environ, LEAN_NUM_THREADS="1"), timeout=30)
    require(r.returncode in (0, 3) and not r.stderr, (mode, text, r.returncode, r.stderr))
    return r.returncode, strict_json(r.stdout)


def inspect(binary, domain, name, motion):
    sql = source(name, motion)
    code, grammar = parse(binary, "--postgres-grammar", sql)
    require(code == 0, (name, grammar))
    validate_report(grammar, sql, family="CreateFunctionStmt", domain=domain)
    code, response = parse(binary, "--postgres-typed", sql)
    require(response["profile"] == "postgresql-16.15-typed-script"
            and response["parseMode"] == "default", response)
    row = dict(name=name, motion=motion, sql=sql, sqlSha256=digest(sql),
               grammar=grammar["status"], grammarSha256=fingerprint(grammar),
               typed=response["status"], exit=code)
    if code:
        require(response["status"] == "typed-unavailable", response)
        row["diagnostic"] = response["diagnostic"]
        return row

    require(response["status"] == "typed", response)
    statement, = response["statements"]
    canonical, ast = statement["canonical"], statement["ast"]
    require("block" in ast["routine"]["definition"]["body"]["plpgsql"], ast)
    # Limit native replay to reviewed SQL. The clause specifying FORWARD is
    # the only difference between the rendered counts and their bare forms.
    body = ('BEGIN DECLARE "c" CURSOR FOR VALUES (10), (20); "n" INTEGER; '
            'BEGIN OPEN "c"; MOVE FORWARD {} FROM "c"; FETCH NEXT FROM "c" INTO "n"; '
            'CLOSE "c"; RETURN "n"; END; END')
    allowed = {'CREATE FUNCTION "p"() RETURNS INTEGER LANGUAGE plpgsql AS '
               + "'" + body.format(expr) + "';" for expr in ['1', '"abs"((-1))']}
    require(canonical in allowed, ("unreviewed rendering", name, canonical))
    code, again = parse(binary, "--postgres-typed", canonical)
    require(code == 0 and again["status"] == "typed", again)
    item, = again["statements"]
    require(item["ast"] == ast and item["canonical"] == canonical, (name, canonical))
    row.update(canonical=canonical, astSha256=fingerprint(ast), exactRoundTrip=True)
    return row


def observe(db, sql):
    from psycopg import Error

    absent = "SELECT to_regprocedure('p()') IS NULL"
    require(db.execute(absent).fetchone() == (True,), "probe already exists")
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except Error as exc:
            result = dict(create=exc.sqlstate, error=exc.diag.message_primary)
        else:
            value, = db.execute("SELECT p()").fetchone()
            result = dict(create="00000", invoke="00000", value=value)
    require(db.execute(absent).fetchone() == (True,), "probe survived rollback")
    return result


def compare(binary, local_bin):
    parser = sha256(binary.read_bytes()).hexdigest()
    domain = inventory()
    rows = [inspect(binary, domain, *case) for case in CASES]
    require(sha256(binary.read_bytes()).hexdigest() == parser, "parser changed")
    with local_cluster(local_bin) as db, db.transaction(force_rollback=True):
        db.execute("CREATE ROLE regular NOLOGIN")
        db.execute("CREATE SCHEMA ptest AUTHORIZATION regular")
        db.execute("SET LOCAL ROLE regular")
        db.execute("SET LOCAL search_path = ptest, pg_catalog")
        require(db.execute("SELECT current_user, current_setting('is_superuser'), "
                           "current_setting('check_function_bodies')").fetchone() ==
                ("regular", "off", "on"), "unexpected role or function checks")
        for row in rows:
            result = observe(db, row["sql"])
            row["native"] = result
            if row["name"] == "shadow":
                require(result["create"] == "42804", result)
            else:
                require(result == dict(create="00000", invoke="00000", value=20), result)
            if "canonical" in row:
                row["rendered"] = observe(db, row["canonical"])
                require(row["rendered"] == result, row)
        accepted = [row for row in rows if row["native"]["create"] == "00000"]
        return dict(postgres=db.info.server_version, postgresCommit=COMMIT, parserSha256=parser,
                    ordinaryRole="regular", checkFunctionBodies=True, cases=rows,
                    accepted=dict(Counter(row["typed"] for row in accepted)),
                    negativeControls=len(rows) - len(accepted))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, required=True)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--report-json", type=Path, required=True)
    args = p.parse_args()
    report = compare(args.binary.resolve(), args.local_bin.resolve())
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["parserSha256"], report["accepted"], report["negativeControls"], "negative control")


if __name__ == "__main__":
    main()
