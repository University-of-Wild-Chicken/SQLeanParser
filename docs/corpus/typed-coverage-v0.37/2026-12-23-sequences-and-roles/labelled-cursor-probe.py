#!/usr/bin/env python3
"""Compare unquoted label-qualified cursor names with PostgreSQL 16.15."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / "scripts/check_initial_database_transitions_cli.py").is_file())
sys.path.insert(0, str(ROOT / "scripts"))
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, inventory, require, strict_json, validate_report

ENV = dict(tables=[], tableNamespace=dict(creationSchema="public", namespaces=["public", "pg_temp"],
           searchPath=["public"], createSchemas=["public", "pg_temp"], relations=[], types=[]),
           routineRegistry=dict(searchPath=["public"], definitions=[]))
PIN = "279ac5778b4472f83bfb709d993ba71b1f120504dfee70ee35d024186ca95722"


def cases():
    for name, decl, opened, fetched, closed in [
        ("qualified", "select", "select", "src.select", "select"),
        ("quoted", "select", "select", 'src."select"', "select"),
        ("unqualified", "select", "select", "select", "select"),
        ("ordinary", "c", "c", "src.c", "c"),
        ("open", "select", "src.select", "select", "select"),
        ("close", "select", "select", "select", "src.select"),
        ("fetch", "fetch", "fetch", "src.fetch", "fetch"),
        ("limit", "limit", "limit", "src.limit", "limit"),
        ("from", '"from"', '"from"', "src.from", '"from"'),
        ("quoted-from", '"from"', '"from"', 'src."from"', '"from"'),
        ("wrong-label", "select", "select", 'other."select"', "select"),
    ]:
        yield name,(f'<<src>> DECLARE {decl} CURSOR FOR VALUES (10); n int; BEGIN OPEN {opened}; '
                    f'FETCH {fetched} INTO n; CLOSE {closed}; RETURN n; END src')
    for name,ref in [('loop','src.select'),('quoted-loop','src."select"')]:
        yield name,(f'<<src>> DECLARE select CURSOR FOR VALUES (10); BEGIN FOR r IN {ref} LOOP '
                    'RETURN r.column1; END LOOP; RETURN 0; END src')


def digest(obj):
    return sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def parse(binary, sql, *args):
    proc = subprocess.run([binary, *args], input=sql, text=True, capture_output=True,
                          env=dict(os.environ, LEAN_NUM_THREADS="1"), timeout=30)
    require(proc.returncode in (0, 3) and not proc.stderr, (sql, proc.returncode, proc.stderr))
    return proc.returncode, strict_json(proc.stdout)


def typed(binary, path, sql):
    status, out = parse(binary, sql, "--postgres-typed", "--schema", path)
    require(out["profile"] == "postgresql-16.15-typed-script" and out["parseMode"] == "default", out)
    row = dict(typed=out["status"], exit=status)
    if status:
        require(out["status"] == "typed-unavailable", out)
        return dict(row, diagnostic=out["diagnostic"])
    require(out["status"] == "typed", out)
    item, = out["statements"]
    require("block" in item["ast"]["routine"]["definition"]["body"]["plpgsql"], item["ast"])
    static = item["static"]
    body = static["bodyAssurance"]
    return dict(row, canonical=item["canonical"], astSha256=digest(item["ast"]),
                creation=static["status"], creationCode=static.get("diagnostic", {}).get("code"),
                body=body["status"], bodyCode=body.get("diagnostic", {}).get("code"))


def inspect(binary, path, domain, name, body):
    sql = "CREATE FUNCTION p() RETURNS int LANGUAGE plpgsql AS $$ " + body + " $$;"
    status, grammar = parse(binary, sql, "--postgres-grammar")
    require(status == 0, grammar)
    validate_report(grammar, sql, family="CreateFunctionStmt", domain=domain)
    row = dict(name=name, sql=sql, grammar=grammar["status"], **typed(binary, path, sql))
    if "canonical" in row:
        again = typed(binary, path, row["canonical"])
        for key in ["canonical", "astSha256", "body", "bodyCode"]:
            require(again[key] == row[key], (key, row))
        row.update(exactRoundTrip=True, renderedCreation=again["creation"],
                   renderedCreationCode=again["creationCode"])
    return row


def native(db, sql):
    from psycopg import Error
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql, prepare=True)
        except Error as exc:
            return dict(create=exc.sqlstate, message=exc.diag.message_primary)
        return dict(create="00000", value=db.execute("SELECT p()").fetchone()[0])


def compare(binary, local_bin):
    parser = sha256(binary.read_bytes()).hexdigest()
    domain = inventory()
    with TemporaryDirectory() as work:
        path = Path(work) / "snapshot.json"
        path.write_text(json.dumps(ENV))
        rows = [inspect(binary, path, domain, *c) for c in cases()]
    require(sha256(binary.read_bytes()).hexdigest() == parser, "binary changed")
    pairs = [(r["sql"], r.get("canonical")) for r in rows]
    require(digest(pairs) == PIN, ("review source and rendered SQL", digest(pairs)))
    with local_cluster(local_bin) as db, db.transaction(force_rollback=True):
        db.execute("CREATE ROLE regular NOLOGIN")
        db.execute("GRANT CREATE ON SCHEMA public TO regular")
        db.execute("SET LOCAL ROLE regular")
        db.execute("SET LOCAL search_path = public")
        require(db.execute("SELECT current_user, current_setting('is_superuser'), "
                           "current_setting('check_function_bodies')").fetchone() ==
                ("regular", "off", "on"), "unexpected role or function checks")
        for row in rows:
            result = row["native"] = native(db, row["sql"])
            if row["name"] in ("from", "wrong-label"):
                require(result["create"] == "42601", row)
            else:
                require(result == dict(create="00000", value=10), row)
            if "canonical" in row:
                check = row["rendered"] = native(db, row["canonical"])
                require((check["create"], check.get("value")) ==
                        (result["create"], result.get("value")), row)
            require(db.execute("SELECT count(*) FROM pg_proc WHERE proowner = current_user::regrole")
                    .fetchone() == (0,), "probe survived rollback")
        accepted = [r for r in rows if r["native"]["create"] == "00000"]
        return dict(postgres=db.info.server_version, postgresCommit=COMMIT, parserSha256=parser,
                    ordinaryRole="regular", checkFunctionBodies=True, snapshot=ENV, cases=rows,
                    accepted=dict(Counter(r["typed"] for r in accepted)),
                    negativeControls=len(rows) - len(accepted))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, required=True)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--report-json", type=Path, required=True)
    args = p.parse_args()
    report = compare(args.binary.resolve(), args.local_bin.resolve())
    args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["parserSha256"], report["accepted"], report["negativeControls"], "negative controls")
